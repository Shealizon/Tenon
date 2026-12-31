"""On-demand shortest paths through private kernel declarations. Never grant acceptance here."""

from concurrent.futures import Future
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
from tempfile import TemporaryDirectory
from threading import Event, Lock
from time import monotonic

from tenon import kernel_gate
from tenon.portable import private, private_dir, write_private

from . import monitor_library as library
from . import preset_audit as sandbox
from .declarations import module_imports
from .monitor_report import _manifest
from .state import RunError, encode, now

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

_rebuilding = Lock()
_guard = Lock()
_active = {}
_MAX_CHECKPOINT = 64 << 20
_MISMATCH = "无法确认 Lean 模块与核验记录一致，未生成路径。"


def progress(scope):
    with _guard:
        # An audit can be reopened without knowing the goal that started the rebuild.
        if scope[2] is None:
            scope = next(
                (
                    key
                    for key, task in _active.items()
                    if task.manual and key[:2] == scope[:2] and key[3] == scope[3]
                ),
                None,
            )
        task = _active.get(scope)
        if task:
            step = dict(task.info, seconds=int(monotonic() - task.start), manual=task.manual)
            if task.manual:
                step.update(
                    goal=scope[2], axiom=task.axiom, check=task.check, cancelling=task.cancelled.is_set()
                )
            return step


def cancel(scope, check):
    """Only the specific optional trace may be interrupted, never project verification."""
    with _guard:
        task = _active.get(scope)
        if not task or not task.manual or task.check != check or task.result.done():
            return False
        task.cancelled.set()
        return True


class _Trace:
    """One in-flight request per goal. A single probe returns all its axiom paths."""

    def __init__(self, key, manual, copy_home, axiom, record=None):
        self.key = key
        self.record = record
        self.copy_home = copy_home
        self.manual = manual
        self.axiom = axiom
        self.check = secrets.token_hex(16) if manual else None
        self.cancelled = Event()
        self.start = monotonic()
        self.result = Future()
        self.info = dict(phase="prepare")
        self.snapshot = None
        self.unavailable = None

    def check_cancelled(self):
        if self.cancelled.is_set():
            raise sandbox._Unavailable("已取消本地复核", reason="cancelled")

    def mark(self, phase, **fields):
        self.check_cancelled()
        self.info = dict(phase=phase, **fields)


def _environment(deps):
    # A locked manifest alone cannot detect a local replacement of a dependency.
    # Skip the scan on a cold read-only miss. Never follow links into other trees.
    digest = hashlib.sha256()

    def visit(directory):
        with os.scandir(directory) as entries:
            for entry in sorted(entries, key=lambda e: e.name):
                if entry.is_symlink():
                    raise ValueError
                if entry.is_dir(follow_symlinks=False):
                    visit(entry.path)
                elif entry.name.endswith((*sandbox._MODULE_OUTPUTS, ".dylib", ".so")):
                    stamp = library._identity(entry.stat(follow_symlinks=False))
                    digest.update(repr((entry.path, stamp)).encode())

    try:
        for path in deps:
            visit(path)
        return digest.digest()
    except (OSError, ValueError, RecursionError):
        return None


@lru_cache(maxsize=1)
def _checkpoint(key):
    # One bounded, process-private prefix. No cache files from the workspace,
    # no partial outputs and no mutations of an accepted project.
    return {}


def _remember(saved, stage, name):
    stem = (stage / "checked").joinpath(*name.split("."))
    remaining = _MAX_CHECKPOINT - saved.get(None, 0)
    outputs = {}
    for suffix in sandbox._MODULE_OUTPUTS:
        path = stem.with_suffix(suffix)
        if suffix != ".olean" and not path.exists():
            continue
        stamp = library._stamp(path, remaining)
        if not stamp or not stamp[2]:
            return False
        outputs[suffix] = library._read_bytes(path, stamp)
        remaining -= len(outputs[suffix])
    saved[name] = outputs
    saved[None] = _MAX_CHECKPOINT - remaining
    return True


def _dependencies(root, *, copy_home=None, spec=None, snapshot=None):
    paths = []
    manifest = library._bytes(root / "lake-manifest.json")
    lock = json.loads(manifest or b"{}")
    packages = lock.get("packages", [])
    lake = root / ".lake"
    if lake.is_symlink():
        raise RunError(_MISMATCH)
    for p in packages:
        if (
            p["type"] != "git"
            or not re.fullmatch(r"[\w-]+", p["name"])
            or not re.fullmatch(r"[0-9a-f]{40}", p["rev"])
        ):
            raise sandbox._Unavailable("依赖未锁定，无法追踪公理路径")
        path = root / ".lake/packages" / p["name"] / ".lake/build/lib/lean"
        if path.is_dir():
            if path.resolve() != path:
                raise RunError(_MISMATCH)
            paths.append(path)
    if not copy_home or not any(p["name"] == "mathlib" for p in packages):
        return paths
    # Transfers carry the original source snapshot and lock, not build products.
    # An existing local tree (even a partial one) must never be mixed with another.
    if lake.exists():
        if not library._stamp(lake / "packages/mathlib/.lake/build/lib/lean/Mathlib.olean", limit=None):
            raise sandbox._Unavailable("工程内的 Mathlib 编译缓存不完整，请检查原工程依赖")
        return paths
    if library._digest(manifest) != snapshot.get("lake-manifest.json") or library._digest(
        library._bytes(root / "lean-toolchain")
    ) != snapshot.get("lean-toolchain"):
        raise RunError(_MISMATCH)
    if (
        lock.get("lakeDir", ".lake") != ".lake"
        or lock.get("packagesDir", ".lake/packages") != ".lake/packages"
        or len({p["name"] for p in packages}) != len(packages)
    ):
        raise sandbox._Unavailable("项目依赖目录或锁文件不符合预设要求")
    try:
        paths = sandbox._dependencies(copy_home, spec, {"main/lake-manifest.json": manifest.decode()}, "main")
    except sandbox._Unavailable as exc:
        raise sandbox._Unavailable(str(exc), reason="mathlib") from exc
    # The preset resolver checked every package pin. Verify the local checkouts
    # as well, including dependencies with no independent build output (e.g. Cli).
    mathlib = next((path for path in paths if path.parents[3].name == "mathlib"), None)
    artifact = mathlib and library._stamp(mathlib / "Mathlib.olean", limit=None)
    if not artifact or not artifact[2]:
        raise sandbox._Unavailable("本机 Mathlib 编译缓存不完整", reason="mathlib")
    for p in packages:
        head = mathlib.parents[4] / p["name"] / ".git/HEAD"
        if library._bytes(head).strip() != p["rev"].encode():
            raise sandbox._Unavailable("本机 Mathlib 依赖版本与项目不符", reason="mathlib")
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


def _closure(root, snapshot, files, targets):
    # Preset imports have no node in the consumer's ledger. Only follow imports
    # in the already verified project snapshot, never a mutable source catalog.
    sources = {}
    todo = [mod for mod, _, _ in targets]
    while todo:
        name = todo.pop()
        if name in sources:
            continue
        file = files[name]
        raw = library._bytes(root / file)
        if library._digest(raw) != snapshot[file]:
            raise RunError(_MISMATCH)
        sources[name] = raw.decode()
        todo.extend(module_imports(sources[name]) & files.keys())
    return sources


def _rebuild(stage, tool, deps, sources, targets, *, rebuild=False, task=None, checkpoint=None):
    # Re-elaborate only the reachable pinned sources in isolation. Never run
    # a project Lake script, trust unbound oleans or write to the workspace.
    if len(sources) > 8 and not rebuild:
        raise sandbox._Unavailable("缺少本机编译缓存", reason="cache")
    if not _rebuilding.acquire(blocking=False):
        raise sandbox._Unavailable("已有模块正在本地复核，请稍后重试", reason="busy")
    try:
        order = sandbox._ordered(sources, [mod for mod, _, _ in targets])
        retain = bool(rebuild and checkpoint)
        saved = _checkpoint(checkpoint) if retain else {}
        resumed = 0
        for index, name in enumerate(order, 1):
            if name in saved:
                stem = (stage / "checked").joinpath(*name.split("."))
                stem.parent.mkdir(parents=True, exist_ok=True)
                for suffix, raw in saved[name].items():
                    stem.with_suffix(suffix).write_bytes(raw)
                resumed += 1
                continue
            if task:
                task.mark("compile", module=name, index=index, total=len(order), resumed=resumed)
            sandbox._compile(
                stage,
                tool,
                deps,
                name,
                sources[name],
                check=task.check_cancelled if task and task.manual else None,
            )
            if retain:
                retain = _remember(saved, stage, name)
        if task:
            task.mark("probe", resumed=resumed, total=len(order))
    except sandbox._Unavailable:
        raise
    except RunError as exc:
        raise sandbox._Unavailable(str(exc), reason="compile") from exc
    finally:
        _rebuilding.release()
    return stage / "checked"


@lru_cache(maxsize=12)
def _paths(key):
    return {}


class PathRecord:
    """A bounded local view of a checked proof, never an input to acceptance."""

    limit = 128 << 10

    def __init__(self, home, run, goal, fingerprint, item):
        slot = kernel_gate.fingerprint([run, goal])
        self.path = home / "cache" / "axiom-paths" / (slot + ".json")
        receipt = ("git_commit", "content_hash", "node", "decl", "file", "axioms", "created_at", "call_id")
        self.evidence = kernel_gate.fingerprint([slot, fingerprint, [item.get(k) for k in receipt]])
        self.info = {}
        self.pending = None

    def lookup(self, inputs, targets, files, sources):
        try:
            stamp = library._stamp(self.path, self.limit)
            if not stamp or not private(self.path.parent) or not private(self.path):
                raise ValueError
            data = json.loads(library._read_bytes(self.path, stamp))
            if (
                data.pop("checksum") != kernel_gate.fingerprint(data)
                or type(data["seconds"]) is not int
                or not isinstance(data["time"], str)
                or not re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{3}\+00:00", data["time"])
            ):
                raise ValueError
            for key in inputs:
                if inputs[key] != data["inputs"][key]:
                    self.info.update(cache_reason=key, last_seconds=data["seconds"])
                    return
            paths = _parse_paths(data["output"], targets, files, sources)
            self.info.update(traced_at=data["time"], reused=True)
            return paths
        except (
            OSError,
            RunError,
            KeyError,
            AttributeError,
            IndexError,
            TypeError,
            ValueError,
            RecursionError,
        ):
            self.info.update(cache_reason="damaged")

    def prepare(self, inputs, output, elapsed):
        self.info = dict(traced_at=now(), reused=False)
        data = dict(inputs=inputs, output=output, seconds=round(elapsed), time=self.info["traced_at"])
        self.pending = encode(dict(data, checksum=kernel_gate.fingerprint(data))).encode()

    def publish(self):
        # The caller first rechecks ownership, delivery and ledger after the probe.
        if not self.pending or len(self.pending) > self.limit:
            return
        folder = self.path.parent
        try:
            if folder.resolve() != folder:
                return
            private_dir(folder, parents=True)
            if not private(folder) or folder.resolve() != folder:
                return
            write_private(self.path, self.pending)
            records = [p for p in folder.glob("*.json") if library._HEX.fullmatch(p.stem)]
            if len(records) > 256:
                for old in sorted(records, key=lambda p: p.lstat().st_mtime_ns)[:-256]:
                    old.unlink(missing_ok=True)
        except (OSError, RuntimeError):
            pass  # Saving a derived view is optional, including in read-only workspaces.


def _read(root, targets, tool, spec, rebuild, task):
    # Evidence covers the source revision and verified body hashes. A cache hit still passes the
    # caller's project, current-owner, manifest, ledger and delivery checks.
    snapshot = _manifest(root)
    packages = _dependencies(root, copy_home=task.copy_home, spec=spec, snapshot=snapshot)
    deps = [tool / "lib/lean", *packages]
    files = {_module(f): f for f in snapshot if f.endswith(".lean") and f != "lakefile.lean"}
    local = root / ".lake/build/lib/lean"
    sources = _closure(root, snapshot, files, targets)
    if (
        task.copy_home
        and not packages
        and any(
            name.split(".", 1)[0] == "Mathlib" and name not in files
            for source in sources.values()
            for name in module_imports(source)
        )
    ):
        raise sandbox._Unavailable("项目未锁定 Mathlib 依赖，请检查原工程的 lake-manifest.json")
    audit = library._stamp(root / ".tenon/audit-cache.json")
    cached = audit and _check_modules(root, set(sources))
    # Both the completed path and the private retry prefix are bound to the
    # selected source closure, actual dependency artifacts and Lean binary.
    memo = _paths(task.key)
    record = task.record
    saved = record and os.path.lexists(record.path)
    inspect = memo or cached or saved or rebuild is not None
    environment = _environment(deps) if inspect else None
    if inspect and task.copy_home and packages and not (root / ".lake").exists() and not environment:
        raise sandbox._Unavailable("无法确认本机 Mathlib 编译缓存完整", reason="mathlib")
    checkpoint = environment and (task.key, environment, kernel_gate.fingerprint(sources))
    task.snapshot = checkpoint and (checkpoint, bool(cached))
    if record and checkpoint:
        inputs = dict(
            proof=kernel_gate.fingerprint([record.evidence, str(root), checkpoint[-1]]),
            environment=kernel_gate.fingerprint([str(tool), spec, task.key[-1], environment.hex()]),
            probe=library._digest(_PROBE.encode()),
            compiled=bool(cached),
        )
        if saved:
            paths = record.lookup(inputs, targets, files, sources)
            if paths:
                return paths
    if task.unavailable:
        # Reading a verified path never confers permission to compile or probe.
        raise task.unavailable
    if task.snapshot and memo.get("snapshot") == task.snapshot:
        if "paths" in memo and not record:
            return memo["paths"]
        if rebuild is None and "failure" in memo:
            message, reason, previous = memo["failure"]
            error = sandbox._Unavailable(message, reason=reason)
            error.progress = previous
            raise error
    if not cached and rebuild is None:
        mismatch = bool(audit) and all(
            local.joinpath(*name.split(".")).with_suffix(ext).is_file()
            for name in sources
            for ext in (".olean", ".trace")
        )
        message = "编译缓存与核验记录不匹配" if mismatch else "缺少编译缓存"
        error = sandbox._Unavailable(message, reason="cache")
        error.cache_mismatch = mismatch
        if record:
            record.info["module_count"] = len(sources)
        raise error
    with TemporaryDirectory() as tmp:
        stage = Path(tmp).resolve()
        try:
            sandbox._check_version(stage, tool, spec, check=task.check_cancelled if task.manual else None)
        except sandbox._Unavailable:
            raise
        except RunError as exc:
            raise sandbox._Unavailable(str(exc), reason="prepare") from exc
        if cached:
            task.mark("probe")
        else:
            local = _rebuild(
                stage, tool, deps, sources, targets, rebuild=rebuild, task=task, checkpoint=checkpoint
            )
        (stage / "goals.json").write_text(json.dumps([(m, [n, axs]) for m, n, axs in targets]))
        probe = stage / "TenonAxiomPaths.lean"
        probe.write_text(_PROBE, encoding="utf-8")
        try:
            output = sandbox._isolated(
                stage,
                tool,
                [*deps, local],
                ["--run", probe.name, str(tool)],
                check=task.check_cancelled if task.manual else None,
            )
        except sandbox._Unavailable:
            raise
        except RunError as exc:
            raise sandbox._Unavailable(str(exc), reason="probe") from exc
    paths = _parse_paths(output, targets, files, sources)
    if cached and not _check_modules(root, set(sources)):
        raise RunError(_MISMATCH)
    task.check_cancelled()
    if checkpoint:
        if _environment(deps) != environment or library._identity((tool / "bin/lean").stat()) != task.key[-1]:
            raise RunError(_MISMATCH)
        memo.clear()
        if record:
            record.prepare(inputs, output, monotonic() - task.start)
        else:
            memo.update(snapshot=task.snapshot, paths=paths)
    return paths


def _parse_paths(output, targets, files, sources):
    lines = output.splitlines()
    if len(lines) != len(targets):
        raise RunError(_MISMATCH)
    paths = {}
    for (mod, name, axs), line in zip(targets, lines):
        rows = json.loads(line)
        if sorted(path[-1]["decl"] for path in rows) != list(axs):
            raise RunError(_MISMATCH)
        for path in rows:
            if path[0]["decl"] != name or path[0]["module"] != mod:
                raise RunError(_MISMATCH)
            for index, step in enumerate(path):
                edges = ("proof", "type", "body", "constructor") if index else ("root",)
                if set(step) != {"module", "decl", "via"} or step["via"] not in edges:
                    raise RunError(_MISMATCH)
                module = step["module"]
                prefix = module.split(".", 1)[0]
                if module in files:
                    if module not in sources:
                        raise RunError(_MISMATCH)
                    step["source"] = "project"
                elif prefix in ("Init", "Lean", "Std"):
                    step["source"] = "lean"
                else:
                    step["source"] = "mathlib" if prefix == "Mathlib" else "dependency"
                if not library._visible(step["decl"]) or not library._visible(module):
                    raise RunError(_MISMATCH)
            paths[name, path[-1]["decl"]] = path
    return paths


def shortest(root, revision, entries, decl, axiom, *, rebuild=False, scope=None, copy_home=None, record=None):
    """Limit server isolation to this specific read, never general preset execution."""
    from .linux_trace import PATH_REQUEST
    token = PATH_REQUEST.set(True)
    try:
        return _shortest(
            root, revision, entries, decl, axiom, rebuild=rebuild, scope=scope,
            copy_home=copy_home, record=record,
        )
    finally:
        PATH_REQUEST.reset(token)


def _shortest(root, revision, entries, decl, axiom, *, rebuild, scope, copy_home, record):
    """Read just this goal's closure. Reopening a row joins its current check."""
    try:
        spec = library._bytes(root / "lean-toolchain").decode().strip()
        unavailable = None
        try:
            tool = sandbox._toolchain(spec)
        except sandbox._Unavailable as exc:
            if exc.reason != "sandbox" or not record or not os.path.lexists(record.path):
                raise
            # Check the exact toolchain identity and all live dependency stamps
            # before trusting a persisted path, even on a records-only host.
            unavailable = exc
            tool = sandbox._toolchain(spec, records_only=True)
        binary = library._identity((tool / "bin/lean").stat())

        (entry,) = (e for e in entries if e["decl"] == decl)
        targets = ((_module(entry["file"]), decl, tuple(sorted(entry["axioms"]))),)
        key = (
            root,
            revision,
            entry["content_hash"],
            targets,
            tool,
            spec,
            copy_home,
            record and record.evidence,
            bool(unavailable),
            binary,
        )
        scope = scope or key
        with _guard:
            pending = _active.get(scope)
            if pending and pending.key != key:
                raise RunError(_MISMATCH)
            if not pending:
                task = _active[scope] = _Trace(key, bool(rebuild), copy_home, axiom, record)
                task.unavailable = unavailable
        if pending:
            paths = pending.result.result()
            if record:
                record.info.update(pending.record.info)
        else:
            try:
                if not rebuild and len(entries) > 1:
                    rebuild = None
                paths = _read(root, targets, tool, spec, rebuild, task)
                with _guard:
                    task.check_cancelled()
                    task.result.set_result(paths)
            except BaseException as exc:
                if isinstance(exc, sandbox._Unavailable) and not hasattr(exc, "progress"):
                    exc.progress = progress(scope)
                    for field in ("check", "cancelling", "goal", "axiom"):
                        exc.progress.pop(field, None)
                    if task.manual and task.snapshot and exc.reason in ("compile", "probe"):
                        # Keep a closed row's diagnostic, never a traceback or
                        # an authorization to start a second rebuild.
                        memo = _paths(key)
                        memo.clear()
                        memo.update(snapshot=task.snapshot, failure=(str(exc), exc.reason, exc.progress))
                task.result.set_exception(exc)
                raise
            finally:
                with _guard:
                    del _active[scope]
        return [dict(step) for step in paths[decl, axiom]]
    except (KeyError, TypeError, OSError, ValueError, IndexError, AttributeError) as exc:
        raise RunError(_MISMATCH) from exc
