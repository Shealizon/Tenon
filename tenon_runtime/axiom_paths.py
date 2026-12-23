"""On-demand shortest paths through private kernel declarations. Never grant acceptance here."""

from functools import lru_cache
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from threading import Lock

from tenon import kernel_gate

from . import monitor_library as library
from . import preset_audit as sandbox
from .monitor_report import _manifest
from .state import RunError

# Load all requested modules once, without executing their initializers or loading extensions.
_PROBE = r"""
import Lean
open Lean

-- Mirror collectAxioms' kernel edges, retaining the kind of each direct use.
private def adjacent (c : ConstantInfo) : Array (Name × String) := Id.run do
  if let .quotInfo _ := c then return #[]
  let mut edges := c.type.getUsedConstants.map (·, "type")
  if let some value := c.value? (allowOpaque := true) then
    let part := if c.isTheorem then "proof" else "body"
    edges := edges ++ value.getUsedConstants.map (·, part)
  if let .inductInfo i := c then
    edges := edges ++ i.ctors.toArray.map (·, "constructor")
  return edges

private def traceAxioms (env : Environment) (start : String) (wanted : Array String) : IO Json := do
  let kernel := env.toKernelEnv
  let mut parents : Std.HashMap Name (Name × String) := {}
  let mut queue := #[start.toName]
  let mut index := 0
  let mut paths := #[]
  while index < queue.size && paths.size < wanted.size do
    let n := queue[index]!
    index := index + 1
    let some c := kernel.find? n | throw (IO.userError "missing declaration")
    if c.isAxiom then
      unless wanted.contains n.toString do throw (IO.userError "unexpected axiom")
      let mut steps := #[]
      let mut name := n
      repeat
        let some i := env.getModuleIdxFor? name | throw (IO.userError "missing module")
        let (parent, edge) := (parents[name]?).getD (name, "root")
        steps := steps.push (Json.mkObj [
          ("decl", toJson name.toString),
          ("module", toJson env.header.moduleNames[i.toNat]!.toString),
          ("via", toJson edge)])
        if name == start.toName then break
        name := parent
      paths := paths.push (toJson steps.reverse)
    for (dep, edge) in adjacent c do
      if dep != start.toName && !parents.contains dep then
        parents := parents.insert dep (n, edge)
        queue := queue.push dep
  if paths.size != wanted.size then throw (IO.userError "incomplete axiom paths")
  return toJson paths

def main (args : List String) : IO Unit := do
  initSearchPath args.head!
  let input ← IO.ofExcept (Json.parse (← IO.FS.readFile "goals.json"))
  let targets : Array (String × String × Array String) ← IO.ofExcept (fromJson? input)
  let modules := targets.map (·.1.toName) |>.toList.eraseDups.toArray
  let env ← importModules (modules.map fun m => {module := m}) {}
  for (mod, name, wanted) in targets do
    let some idx := env.getModuleIdxFor? name.toName | throw (IO.userError "missing declaration")
    unless env.header.moduleNames[idx.toNat]!.toString == mod do
      throw (IO.userError "declaration module changed")
    IO.println (← traceAxioms env name wanted).compress
"""

_lock = Lock()
_MISMATCH = "无法确认 Lean 模块与核验记录一致，未生成路径。"


def _dependencies(root):
    paths = []
    manifest = library._bytes(root / "lake-manifest.json")
    for p in json.loads(manifest or b"{}").get("packages", []):
        if (
            p["type"] != "git"
            or not re.fullmatch(r"[\w-]+", p["name"])
            or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])
        ):
            raise RunError("依赖未锁定，无法追踪公理路径")
        path = root / ".lake/packages" / p["name"] / ".lake/build/lib/lean"
        if path.is_dir():
            if path.resolve() != path:
                raise RunError(_MISMATCH)
            paths.append(path)
    return paths


def _module(file):
    path = Path(file)
    name = ".".join(path.with_suffix("").parts)
    if path.suffix != ".lean" or not kernel_gate.NAME.fullmatch(name):
        raise RunError(_MISMATCH)
    return name


def _check_modules(root, modules):
    """Only use local path steps that still match the source and artifact digests of the audit."""
    base = root / ".lake/build/lib/lean"
    names = {}
    for row in json.loads(library._bytes(root / ".tenon/nodes.json")):
        if row.get("lean_file") and row.get("lean_decl_name"):
            mod = _module(row["lean_file"])
            if mod in modules:
                names[row["lean_decl_name"]] = mod
    for mod in modules:
        stem = base.joinpath(*mod.split("."))
        if stem.resolve() != stem:
            raise RunError(_MISMATCH)
    keys = kernel_gate._body_keys(root, modules, kernel_gate.probe_source())
    cached = kernel_gate._cached_bodies(root / ".tenon/audit-cache.json", names, keys)
    return {names[name] for name in cached} == modules


def _rebuild(stage, tool, deps, root, modules, targets):
    # Some older or small projects have no incremental artifact binding. Re-elaborate only
    # the needed sources in isolation. Never run a project Lake script or silently write a build.
    if len(modules) > 64:
        raise RunError("缺少与核验一致的编译缓存，未重新构建大型工程。")
    files = {m: library._bytes(root / f).decode() for m, f in modules.items()}
    order = sandbox._ordered(files, [mod for mod, _, _ in targets])
    if len(order) > 8:
        raise RunError("缺少编译缓存，请先复核工程")
    for name in order:
        sandbox._compile(stage, tool, deps, name, files[name])
    return stage / "checked"


@lru_cache(maxsize=12)
def _read(root, evidence, targets):
    # Evidence covers the source revision and verified body hashes. A cache hit still passes the
    # caller's project, current-owner, manifest, ledger and delivery checks.
    spec = library._bytes(root / "lean-toolchain").decode().strip()
    tool = sandbox._toolchain(spec)
    deps = [tool / "lib/lean", *_dependencies(root)]
    files = {_module(f): f for f in _manifest(root) if f.endswith(".lean") and f != "lakefile.lean"}
    local = root / ".lake/build/lib/lean"
    cached = library._stamp(root / ".tenon/audit-cache.json") and _check_modules(
        root, {m for m, _, _ in targets}
    )
    with TemporaryDirectory() as tmp:
        stage = Path(tmp).resolve()
        if not cached:
            local = _rebuild(stage, tool, deps, root, files, targets)
        (stage / "goals.json").write_text(json.dumps([(m, [n, axs]) for m, n, axs in targets]))
        probe = stage / "TenonAxiomPaths.lean"
        probe.write_text(_PROBE, encoding="utf-8")
        output = sandbox._isolated(stage, tool, [*deps, local], ["--run", probe.name, str(tool)])
    lines = output.splitlines()
    if len(lines) != len(targets):
        raise RunError(_MISMATCH)
    paths, touched = {}, set()
    for (_, name, axs), line in zip(targets, lines):
        rows = json.loads(line)
        if sorted(path[-1]["decl"] for path in rows) != list(axs):
            raise RunError(_MISMATCH)
        for path in rows:
            if path[0]["decl"] != name:
                raise RunError(_MISMATCH)
            for step in path:
                module = step["module"]
                prefix = module.split(".", 1)[0]
                if module in files:
                    touched.add(module)
                    step["source"] = "project"
                elif prefix in ("Init", "Lean", "Std"):
                    step["source"] = "lean"
                else:
                    step["source"] = "mathlib" if prefix == "Mathlib" else "dependency"
                if not library._visible(step["decl"]) or not library._visible(module):
                    raise RunError(_MISMATCH)
            paths[name, path[-1]["decl"]] = path
    if cached and not _check_modules(root, touched):
        raise RunError(_MISMATCH)
    return paths


def shortest(root, revision, entries, decl, axiom):
    """Bound cold loads, and coalesce same-revision requests in the server process."""
    if len(entries) > 8:
        entries = [e for e in entries if e["decl"] == decl]
    try:
        evidence = revision, tuple(e["content_hash"] for e in entries)
        targets = tuple((_module(e["file"]), e["decl"], tuple(sorted(e["axioms"]))) for e in entries)
        with _lock:
            path = _read(root, evidence, targets)[decl, axiom]
        return [dict(step) for step in path]
    except (KeyError, TypeError, OSError, ValueError, IndexError, AttributeError) as exc:
        raise RunError(_MISMATCH) from exc
