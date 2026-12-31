"""Read-only Lean source imports and isolated, version-specific kernel checks.

Untrusted snapshots remain separate from environments that Lake may execute. We
never run a repository's Lake configuration, plugins or cached executables.
"""

import base64
from contextlib import nullcontext
import io
import json
import os
from pathlib import Path
import re
import secrets
import stat
import subprocess
import sys
import tempfile
import time
from urllib.request import Request, build_opener, HTTPRedirectHandler
import zipfile
import zlib

from tenon import kernel_gate
from tenon.portable import kill_tree, open_local
from . import presets as shelf
from .background import lease, preview, publish, spawn
from .declarations import MODULE, module_imports, _masked
from .documents import _bounded
from .monitor_library import _safe_name, _visible
from .proof import LAKE_FILES, elan_toolchain
from .protocol import DEFAULT_TOOLCHAIN, MATHLIB_REVISION, mathlib_environment
from .state import RunError, encode, now

_MAX = 16 << 20
_TIMEOUT = 180
_MODULE_OUTPUTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
_LIMIT = 3000
_IGNORED = {".git", ".lake", ".tenon", "__MACOSX"}
_TOOLCHAIN = re.compile(r"leanprover/lean4:v4\.[0-9]+\.[0-9]+")
_GLOBAL = {"basic", "mathlib"}
_GITHUB = re.compile(r"https://github\.com/([\w-]+/[\w.-]+?)(?:\.git)?(?:/tree/([\w.-]+))?/?", re.ASCII)


def _wanted(name):
    return name in LAKE_FILES or name.endswith(".lean") and Path(name).name != "lakefile.lean"


def _snapshot(entries):
    files, seen, total = {}, set(), 0
    for name, size, read in entries:
        if not _wanted(name):
            continue
        if not _safe_name(name) or name.casefold() in seen or len(name) > 350:
            raise RunError("请检查工程中的重复文件或非法路径")
        seen.add(name.casefold())
        total += size
        if size > 4 << 20 or total > _MAX or len(files) >= _LIMIT:
            raise RunError("工程源码过大，请选择子工程（总计 16 MiB、单文件 4 MiB）")
        data = read()
        if len(data) != size:
            raise RunError("源码已变化，请重试")
        try:
            text = data.decode()
        except UnicodeError:
            raise RunError("请使用 UTF-8 源码") from None
        if not _visible(text) or re.search(r"https?://[^\s/]+@", text):
            raise RunError("源码含本机路径或敏感信息，请清理后再导入")
        files["main/" + name] = text
    if not any(p.endswith(".lean") and Path(p).name != "lakefile.lean" for p in files):
        raise RunError("未找到 Lean 源码")
    return files


def _local(root):
    if not root.is_absolute() or not root.is_dir() or root.is_symlink():
        raise RunError("请选择本机 Lean 工程目录")
    root = root.resolve(strict=True)
    if not any((root / config).is_file() for config in ("lakefile.toml", "lakefile.lean")):
        raise RunError("请选择包含 lakefile.toml 或 lakefile.lean 的工程")

    def fail(exc):
        raise RunError("目录不可读，请检查权限")

    for here, folders, files in os.walk(root, onerror=fail):
        folders[:] = sorted(d for d in folders if d not in _IGNORED)
        if any((Path(here) / d).is_symlink() for d in folders):
            raise RunError("工程含链接目录，请先移除链接")
        for name in sorted(files):
            path = Path(here) / name
            rel = path.relative_to(root).as_posix()
            if not _wanted(rel):
                continue
            info = path.lstat()
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or path.resolve(strict=True) != path:
                raise RunError("仅允许普通源码文件")

            def read():
                with os.fdopen(open_local(path, os.O_RDONLY), "rb") as f:
                    if not os.path.samestat(info, os.fstat(f.fileno())):
                        raise RunError("工程已变化，请重试")
                    return f.read(info.st_size + 1)

            yield rel, info.st_size, read


def _archive(payload):
    try:
        with zipfile.ZipFile(io.BytesIO(payload)) as archive:
            if len(archive.infolist()) > 20000:
                raise RunError("压缩包条目过多，请选择子工程")
            entries = []
            for f in archive.infolist():
                parts = f.filename.rstrip("/").split("/")
                if (
                    any(p in ("", ".", "..") for p in parts)
                    or "\\" in f.filename
                    or ":" in f.filename
                    or stat.S_ISLNK(f.external_attr >> 16)
                ):
                    raise RunError("压缩包包含不安全的路径或链接")
                if f.is_dir() or _IGNORED.intersection(parts):
                    continue
                entries.append(f)
            # A repository zip has a single wrapper directory.
            prefix = os.path.commonpath([f.filename for f in entries]) + "/" if len(entries) > 1 else ""
            if prefix == "/":
                prefix = ""
            return _snapshot(
                (f.filename.removeprefix(prefix), f.file_size, lambda: archive.read(f)) for f in entries
            )
    except (zipfile.BadZipFile, RuntimeError, NotImplementedError, EOFError, ValueError, zlib.error) as exc:
        if isinstance(exc, RunError):
            raise
        raise RunError("无法读取 ZIP，请检查文件或移除加密") from None


class _FixedOrigin(HTTPRedirectHandler):
    def redirect_request(self, *args):
        raise RunError("仓库地址发生跳转，请提供当前公开地址")


def _download(url, limit):
    headers = {"User-Agent": "Tenon"}
    if url.startswith("https://api.github.com/"):
        headers["Accept"] = "application/vnd.github.sha"
    request = Request(url, headers=headers)
    try:
        with build_opener(_FixedOrigin).open(request, timeout=12) as response:
            return _bounded(response, maximum=limit)
    except OSError:
        raise RunError("无法读取公开仓库，请检查地址或改用 ZIP") from None


def _import(home, data):
    source = data.get("source")
    origin = {}
    if source == "directory":
        if not isinstance(data.get("path"), str) or not data["path"].strip():
            raise RunError("请选择工程目录")
        folder = Path(data["path"].strip()).expanduser()
        files = _snapshot(_local(folder))
        default = folder.name
    elif source == "github":
        match = _GITHUB.fullmatch(data.get("url", ""))
        if not match or match[1].split("/")[1] in (".", "..") or match[2] in (".", ".."):
            raise RunError("请输入 GitHub 公开仓库地址，可指定 /tree/分支或提交")
        repo, ref = match.groups()
        commit = (
            _download(f"https://api.github.com/repos/{repo}/commits/{ref or 'HEAD'}", 512).decode().strip()
        )
        if not re.fullmatch("[a-f0-9]{40}", commit):
            raise RunError("无法确认该仓库的提交版本")
        files = _archive(_download(f"https://codeload.github.com/{repo}/zip/{commit}", _MAX))
        origin = dict(repo=repo, commit=commit)
        if ref:
            origin["ref"] = ref
        default = repo.split("/")[1]
    elif source == "file":
        filename = data.get("filename", "")
        if (
            not isinstance(filename, str)
            or "/" in filename
            or not filename.lower().endswith((".lean", ".zip"))
        ):
            raise RunError("请选择 ZIP 或 .lean 文件")
        raw = base64.b64decode(data.get("content", ""), validate=True)
        if len(raw) > _MAX:
            raise RunError("单次导入最多 16 MiB")
        if filename.lower().endswith(".zip"):
            files = _archive(raw)
        else:
            files = _snapshot([(filename, len(raw), lambda: raw)])
            files["main/lean-toolchain"] = DEFAULT_TOOLCHAIN
            if any(m.split(".")[0] == "Mathlib" for m in module_imports(files["main/" + filename])):
                # Bare files use the built-in pinned revision, never a floating dependency.
                origin["mathlib"] = MATHLIB_REVISION
        default = Path(filename).stem
    else:
        raise RunError("请选择导入方式")
    name = shelf._text(data.get("name") or default, 80, "预设名")
    if not _visible(name):
        raise RunError("请检查预设名称")
    blocks = shelf._index(files, {})
    public = {}
    for b in blocks:
        if not b["private"] and b["name"] not in public:
            b.update(public=True)
            public[b["name"]] = {"path": b["file"], "kind": b["kind"]}
    summary = (origin["repo"] + " @ " + origin["commit"][:10]) if "repo" in origin else "导入源码"
    with shelf._db(home) as db:
        db.execute("BEGIN IMMEDIATE")
        previous = shelf._base(db, data)
        if previous:
            if not previous.get("external"):
                raise RunError("仅可更新导入的源码预设")
            if files == previous["files"] and origin == previous.get("origin", {}):
                raise RunError("源码没有变化")
            name = previous["name"]
        item = shelf._make_version(
            previous,
            previous["id"] if previous else secrets.token_hex(12),
            name,
            "main",
            files,
            public,
            blocks,
            summary,
            external=True,
            origin=origin,
            source_hash=kernel_gate.fingerprint(files),
        )
        return shelf._commit(db, item)


# Run using only Lean and pinned dependencies on the search path. Source modules
# are read as data after compilation and replayed independently in the kernel.
_PROBE = r"""
import Lean.Replay
import Lean

open Lean

-- Read the most private part, as in LeanChecker.replayFromImports.
unsafe def readLocal (path : System.FilePath) : IO ModuleData := do
  let mut files := #[path]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName path
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw (IO.userError "missing module")
  else return parts[parts.size-1].1

-- Walk actual kernel bodies. Never rely on exported extension metadata from the input.
partial def axioms (env : Kernel.Environment) (n : Name) :
    StateT (NameMap NameSet) IO NameSet := do
  if let some s := (← get).find? n then return s
  let some ci := env.find? n | throw (IO.userError s!"unresolved {n}")
  modify (·.insert n {})
  let mut found : NameSet := {}
  if ci.isAxiom then found := found.insert n
  for ref in ci.getUsedConstantsAsSet do
    found := found.union (← axioms env ref)
  modify (·.insert n found)
  return found

unsafe def main (args : List String) : IO Unit := do
  initSearchPath args.head!
  let args := args.tail
  let mods := args.map String.toName
  let mut ext : NameSet := {}
  let mut localData := #[]
  for n in mods do
    let md ← readLocal (modToFilePath "checked" n "olean")
    for i in md.imports do
      if !mods.contains i.module then ext := ext.insert i.module
    localData := localData.push md
  let env ← importModules (ext.toArray.map fun m => {module := m}) {}
  let mut checked := env.toKernelEnv
  let mut names : NameSet := {}
  for md in localData do
    let mut declarations := {}
    for ci in md.constants do
      declarations := declarations.insert ci.name ci
      names := names.insert ci.name
    checked ← checked.replay declarations
  let mut cache := {}
  for mod in mods, md in localData do
    for ci in md.constants do
      let skipped := ci.isUnsafe || ci.isPartial
      let (axs, next) ← if skipped then pure (({} : NameSet), cache) else
                          (axioms checked ci.name).run cache
      cache := next
      let refs := ci.getUsedConstantsAsSet
      IO.println (Json.mkObj [
        ("module", toJson mod.toString), ("name", toJson ci.name.toString),
        ("skip", toJson skipped), ("localSorry", toJson (refs.contains ``sorryAx)),
        ("axioms", toJson (axs.toArray.map toString)),
        ("refs", toJson ((refs.toArray.filter names.contains).map toString))]).compress
    IO.println (Json.mkObj [("checked", toJson mod.toString)]).compress
"""


class _Unavailable(RunError):
    """No suitable isolation or compatible toolchain. Never fall back to local execution."""

    def __init__(self, message, *, reason="environment", version=None):
        super().__init__(message)
        self.reason = reason
        self.version = version


def path_backend():
    """Describe live tracing separately from stored receipts. No process launch."""
    if sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").is_file():
        return "sandbox-exec"
    if sys.platform == "linux":
        from .linux_trace import available
        if available():
            return "bubblewrap"
    return None


def _toolchain(spec, *, records_only=False):
    if not _TOOLCHAIN.fullmatch(spec):
        raise _Unavailable("工具链未锁定，支持 leanprover/lean4 正式版本", reason="unpinned")
    if sys.platform == "linux" and not records_only:
        from .linux_trace import PATH_REQUEST
        if not PATH_REQUEST.get():
            raise _Unavailable("当前系统不支持预设隔离执行", reason="sandbox")
    if not records_only and not path_backend():
        raise _Unavailable("当前系统不支持隔离执行 Lean", reason="sandbox")
    tool = elan_toolchain(spec).resolve()
    lean = tool / "bin/lean"
    version = spec.split(":v")[1]
    if not lean.is_file() or not os.access(lean, os.X_OK) or lean.resolve() != lean:
        raise _Unavailable(f"当前环境需要 Lean {version}", reason="toolchain", version=version)
    return tool


def _check_version(stage, tool, spec, *, check=None):
    version = spec.split(":v")[1]
    if not _isolated(stage, tool, [], ["--version"], check=check).startswith(f"Lean (version {version},"):
        raise _Unavailable(f"Lean 版本不符，需 {version}", reason="version", version=version)


def _dependencies(home, spec, files, entry, *, system=False):
    def pins(record):
        return {
            (p["name"], p["url"].removesuffix(".git"), p["rev"])
            for p in record["packages"]
            if p["type"] == "git" and not p.get("subDir")
        }

    lock = files.get(entry + "/lake-manifest.json")
    if not system:
        config = "\n".join(files.get(entry + "/" + path, "") for path in ("lakefile.lean", "lakefile.toml"))
        dep = json.loads(lock) if lock else None
        if not lock or not dep["packages"]:
            if re.search(r"(?m)^\s*(?:\[\[\s*require|require\s)", config):
                raise _Unavailable("缺少依赖锁文件 lake-manifest.json")
            return []
    try:
        root = mathlib_environment(home, spec, revision=MATHLIB_REVISION)
    except RunError:
        raise _Unavailable("本机没有对应的 Mathlib 预设") from None
    cache = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    if not system and (len(pins(dep)) != len(dep["packages"]) or pins(dep) != pins(cache)):
        raise _Unavailable("依赖与系统预设不一致，未执行工程")
    paths = []
    for name, _, _ in pins(cache):
        lib = root / ".lake/packages" / name / ".lake/build/lib/lean"
        if lib.is_dir():
            if lib.resolve() != lib:
                raise _Unavailable("预设依赖包含未识别的链接")
            paths.append(lib)
    return sorted(paths)


def _policy(paths, lean, output):
    def clause(kind, p):
        s = str(p)
        if not s.isprintable() or '"' in s or "\\" in s:
            raise _Unavailable("无法为本机路径建立隔离环境")
        return f'({kind} "{s}")'

    roots = [*paths, "/usr/lib", "/System/Library"]
    reads = " ".join(clause("subpath", p) for p in roots)
    meta = " ".join(clause("literal", p) for p in sorted({p for r in paths for p in r.parents}))
    rules = f"""(version 1)
(deny default)
(allow process-exec {clause("literal", lean)})
(allow file-read* file-map-executable {reads}
 (literal "/") (literal "/dev/null") (literal "/dev/urandom"))
(allow sysctl-read)
(allow file-read-metadata {meta})
"""
    if output:
        rules += f"(allow file-write* {clause('subpath', output)})"
    return rules


def _isolated(stage, tool, deps, args, output=None, *, check=None):
    if sys.platform == "linux":
        from .linux_trace import launch
        try:
            with launch(stage, tool, deps, args, output, check, _Unavailable) as (cmd, fds, poll):
                return _capture(cmd, stage, {"LANG": "C"}, poll, fds)
        except OSError as exc:
            raise _Unavailable("无法启动隔离执行环境", reason="sandbox") from exc
    if sys.platform != "darwin":
        raise _Unavailable("无法隔离执行 Lean", reason="sandbox")
    lean = tool / "bin/lean"
    policy = _policy([tool, stage, *deps], lean, output)
    env = dict(
        PATH=str(tool / "bin"),
        LEAN_PATH=os.pathsep.join(map(str, deps)),
        HOME=str(stage),
        TMPDIR=str(stage),
        LANG="en_US.UTF-8",
    )
    if check:
        check()
    cmd = ["/usr/bin/sandbox-exec", "-p", policy, str(lean), "-j2", *args]
    return _capture(cmd, stage, env, check, ())


def _capture(cmd, stage, env, check, fds):
    import selectors
    from tenon.host_resources import reserve

    with reserve("lean", cancelled=check), subprocess.Popen(
        cmd,
        cwd=stage,
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        start_new_session=True,
        pass_fds=fds,
    ) as proc:
        stream = bytearray()
        try:
            deadline = time.monotonic() + _TIMEOUT
            with selectors.DefaultSelector() as poll:
                poll.register(proc.stdout, selectors.EVENT_READ)
                while (remaining := deadline - time.monotonic()) > 0:
                    if check:
                        check()
                    if not poll.select(min(remaining, 0.25) if check else remaining):
                        continue
                    chunk = os.read(proc.stdout.fileno(), 65536)
                    if not chunk:
                        break
                    stream.extend(chunk)
                    if len(stream) > _MAX:
                        raise RunError("核验输出过大，请指定较小范围")
                else:
                    raise RunError("隔离核验超时")
            code = proc.wait(timeout=3)
        except subprocess.TimeoutExpired:
            raise RunError("隔离核验超时") from None
        finally:
            if proc.poll() is None:
                kill_tree(proc)
    text = stream.decode("utf-8", errors="replace")
    if code:
        if fds and text.startswith(("bwrap:", "prlimit:")):
            raise _Unavailable("隔离策略未通过，已停止提取", reason="sandbox")
        lines = [s for s in text.splitlines() if ("error" in s or "exception" in s) and _visible(s)]
        raise RunError(lines[0][:280] if lines else "Lean 未能完成隔离检查")
    return text


def _compile(stage, tool, deps, module, source, *, check=None):
    rel = Path(*module.split("."))
    path = (stage / rel).with_suffix(".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding="utf-8")
    obj = (stage / "checked" / rel).with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    # Only a single fresh output directory is writable by this module.
    with tempfile.TemporaryDirectory(dir=stage) as tmp:
        output = Path(tmp)
        log = _isolated(
            stage,
            tool,
            [stage / "checked", *deps],
            ["-o", str(output / "M.olean"), path.relative_to(stage).as_posix()],
            output,
            check=check,
        )
        for suffix in _MODULE_OUTPUTS:
            file = output / ("M" + suffix)
            if not file.exists() and suffix != ".olean":
                continue
            info = file.lstat()
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or info.st_size > 128 << 20:
                raise RunError("未能生成有效的模块文件")
            file.rename(obj.with_suffix(suffix))
        return log


def _kernel(stage, tool, deps, modules):
    script = stage / "TenonReadOnlyAudit.lean"
    script.write_text(_PROBE, encoding="utf-8")
    out = _isolated(stage, tool, deps, ["--run", script.name, str(tool), *modules])
    rows, confirmed = {}, []
    for line in out.splitlines():
        row = json.loads(line)
        if "checked" in row:
            confirmed.append(row["checked"])
        else:
            if row["module"] not in modules or row["name"] in rows:
                raise RunError("模块核验结果不一致")
            rows[row["name"]] = row
    if modules != confirmed:
        raise RunError("Lean 未完整重检所选模块")
    return rows


def _units(item):
    modules, paths = {}, {}
    for path, source in item["files"].items():
        if not path.endswith(".lean") or Path(path).name in LAKE_FILES:
            continue
        rel = path.split("/", 1)[1]
        name = ".".join(Path(rel).with_suffix("").parts)
        if (
            not MODULE.fullmatch(name)
            or "." in Path(rel).stem
            or name in modules
            or name in {"TenonReadOnlyAudit", "Init", "Lean", "Std", "Mathlib"}
            or name.startswith(("Lean.", "Init.", "Std.", "Mathlib.", "checked."))
        ):
            raise _Unavailable("模块名称冲突或不受支持，未执行工程")
        modules[name], paths[name] = source, path
    if not modules:
        raise _Unavailable("预设没有可核验的模块")
    return modules, paths


def _ordered(modules, roots):
    from graphlib import TopologicalSorter, CycleError

    graph = TopologicalSorter()
    seen = set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        deps = sorted(module_imports(modules[name]) & modules.keys())
        graph.add(name, *deps)
        todo.extend(deps)
    try:
        return list(graph.static_order())
    except CycleError:
        raise RunError("模块之间存在循环依赖") from None


def _outside_default(item, modules):
    # Hints only. Lake configuration never selects or excludes modules for an audit.
    text = item["files"].get(item["entry"] + "/lakefile.toml", "")
    match = re.search(r"(?m)^\s*defaultTargets\s*=\s*(\[[^\]]*])", text)
    if not match or "srcDir" in text or "roots" in text:
        return []
    roots = set()
    for target in re.findall(r'"([^"]+)"', match[1]):
        if target in modules:
            roots.add(target)
        if f'"{target}.+"' in text or f'"{target}.*"' in text:
            roots.update(m for m in modules if m.startswith(target + "."))
    try:
        return sorted(modules.keys() - set(_ordered(modules, roots))) if roots else []
    except RunError:
        # A broken default target cannot disqualify a separate selected module.
        return []


def _result(report, item, checked, rows, selected):
    statuses = {}
    found = set()
    # Only axioms supplied by the trusted environment are standard. A prelude
    # module can define its own axiom with the same spelling.
    trusted = kernel_gate.STANDARD - rows.keys()
    for name, r in rows.items():
        axs = sorted(set(r["axioms"]) - trusted)
        state = (
            "unchecked"
            if r["skip"]
            else "sorry"
            if r["localSorry"]
            else "dependent"
            if "sorryAx" in axs
            else "axiom"
            if axs
            else "ok"
        )
        raw = re.sub(r"^_private\..*?\.\d+\.", "", name)
        found.add((r["module"], raw))
        statuses[name] = dict(name=raw, module=r["module"], state=state, axioms=axs, refs=r["refs"])
    indexed = {(b["module"], b["name"]) for b in item["blocks"] if b["module"] in checked}
    for mod, name in sorted(indexed - found):
        statuses[mod, name] = dict(name=name, module=mod, state="unchecked", axioms=[], refs=[])
    if selected:
        matches = [
            k for k, v in statuses.items() if (v["module"], v["name"]) == selected and isinstance(k, str)
        ]
        if len(matches) != 1:
            raise RunError("未能在内核中定位指定声明")
        selected = matches[0]
        # Limit the verdict to the actual dependency closure, not sibling declarations.
        keys = {selected}
        todo = [selected]
        while todo:
            new = set(statuses[todo.pop()]["refs"]) - keys
            keys.update(new)
            todo.extend(new)
        statuses = {k: v for k, v in statuses.items() if k in keys}
    report.update(checked=len(checked), constants=len(statuses))
    for row in statuses.values():
        if row["state"] != "ok" or (row["module"], row["name"]) in indexed or selected:
            report["rows"].append(row)
    report["passed"] = sum(s["state"] == "ok" for s in statuses.values())
    report["counts"] = dict(shelf.Counter(s["state"] for s in statuses.values()))
    report["state"] = (
        "partial" if report["errors"] or report["passed"] != len(statuses) or not statuses else "passed"
    )


def _resolve_target(item, modules, target):
    """Accept a unique short reference, module#declaration or module#."""
    prefix, sep, name = target.rpartition("#")
    matches = [
        (b["module"], b["name"])
        for b in item["blocks"]
        if b["name"] == name and (not sep or b["module"] == prefix)
    ]
    if not sep and name in modules:
        matches.append((name, ""))
    if sep and not name and prefix in modules:
        matches.append((prefix, ""))
    if not matches:
        raise RunError("请选择预设中的声明或模块")
    if len(matches) != 1:
        raise RunError("名称有歧义，请使用「模块#声明」或「模块#」")
    return matches[0]


def _run(home, item, mode, target, update):
    entry, files = item["entry"], item["files"]
    spec = files.get(entry + "/lean-toolchain", "").strip()
    report = dict(
        mode=mode,
        target=target,
        toolchain=spec[:64],
        rows=[],
        errors=[],
        omitted=[],
        outside=[],
        state="pending",
        checked=0,
        constants=0,
        passed=0,
        counts={},
        digest=kernel_gate.fingerprint(files),
    )
    system = item["id"] in _GLOBAL
    try:
        modules, paths = _units(item)
        selected, roots = "", list(modules)
        if mode == "target":
            module, name = _resolve_target(item, modules, target)
            roots, selected = [module], (module, name) if name else None
        order = _ordered(modules, roots)
        report.update(
            modules=len(modules),
            scope=len(order),
            omitted=sorted(modules.keys() - set(order)),
            outside=_outside_default(item, modules),
        )
        tool = _toolchain(spec)
        revision = item.get("origin", {}).get("mathlib")
        if revision and revision != MATHLIB_REVISION:
            raise _Unavailable("对应的 Mathlib 版本已变化，请更新源码")
        deps = _dependencies(home, spec, files, entry, system=item["id"] == "mathlib" or bool(revision))
        if deps:
            report["mathlib"] = MATHLIB_REVISION
        with tempfile.TemporaryDirectory(prefix="tenon-check-") as folder:
            stage = Path(folder).resolve()
            _check_version(stage, tool, spec)
            compiled, failed = [], set()
            for n, mod in enumerate(order):
                update("compile", index=n + 1, total=len(order), module=mod)
                src = modules[mod]
                try:
                    if module_imports(src) & failed:
                        raise RunError("依赖模块编译失败")
                    log = _compile(stage, tool, deps, mod, src)
                    compiled.append(mod)
                    if not selected and "declaration uses `sorry`" in log:
                        report["errors"].append(dict(file=paths[mod], message="编译器报告未完成证明"))
                except RunError as exc:
                    failed.add(mod)
                    report["errors"].append(dict(file=paths[mod], message=str(exc)))
            report.update(compiled=len(compiled))
            if system or mode == "quick":
                report["state"] = "partial" if report["errors"] else "ready" if system else "compiled"
            elif compiled:
                update("kernel", total=len(compiled))
                rows = _kernel(stage, tool, deps, compiled)
                _result(report, item, set(compiled), rows, selected)
            else:
                report["state"] = "failed"
    except _Unavailable as exc:
        report.update(state="static", message=str(exc))
        omitted = set(report["omitted"])
        for block in item["blocks"]:
            if block["module"] in omitted:
                continue
            if block["keyword"] in ("axiom", "constant") or re.search(
                r"(?<![\w.])(?:sorry|admit|sorryAx)\b", _masked(block["code"])
            ):
                report["errors"].append(
                    dict(file=block["file"], message=block["name"] + " 可能含占位证明或公理")
                )
    except RunError as exc:
        report.update(state="failed", message=str(exc))
    return report


def _item(home, data):
    key = data["id"]
    if key in _GLOBAL:
        version = DEFAULT_TOOLCHAIN.split(":v")[1]
        if data.get("version") != version:
            raise RunError("系统预设已变化，请刷新")
        source = "import Mathlib\n" if key == "mathlib" else "import Init\n"
        return dict(
            id=key,
            version=version,
            blocks=[],
            entry="main",
            files={"main/Check.lean": source, "main/lean-toolchain": DEFAULT_TOOLCHAIN},
        )
    with shelf._db(home) as db:
        return shelf._load(db, key, shelf._version(data["version"]))


def _digest(item):
    # Invalidate older reports that did not bind private declarations to modules.
    return kernel_gate.fingerprint([2, MATHLIB_REVISION, item["files"]])


def _worker(data):
    fd = data["fd"]
    home = Path(data["home"])
    mode, target = data["mode"], data["target"]
    key, version = data["id"], data["version"]

    def update(phase, **details):
        publish(
            fd,
            dict(
                id=key,
                version=version,
                receipt=data["receipt"],
                mode=mode,
                target=target,
                phase=phase,
                **details,
            ),
        )

    started = time.monotonic()
    try:
        os.set_inheritable(fd, False)
        try:
            item = _item(home, data)
            if _digest(item) != data["digest"]:
                raise RunError("预设已变化")
            result = _run(home, item, mode, target.strip(), update)
        except (
            RunError,
            OSError,
            ValueError,
            TypeError,
            IndexError,
            KeyError,
            RecursionError,
            AttributeError,
        ):
            result = dict(
                state="failed", mode=mode, target=target, message="无法读取编译产物或依赖，请检查工具链及模块"
            )
        result.update(created=now(), duration=round(time.monotonic() - started, 2))
        with shelf._db(home) as db:
            db.execute(
                "UPDATE audits SET report=? WHERE receipt=? AND id=? AND version=? AND digest=? AND report=?",
                (encode(result), data["receipt"], key, version, data["digest"], data["reservation"]),
            )
    finally:
        os.close(fd)


def _status(db, key, version, digest, receipt):
    # Keep one full report on the wire. History metadata is scoped to this
    # immutable source snapshot, including its Lean and Mathlib pins.
    if receipt is not None and (type(receipt) is not int or not 0 < receipt < 2**63):
        raise RunError("核验记录无效")
    params = (key, version, digest)
    history = [
        dict(row)
        for row in db.execute(
            "SELECT receipt,json_extract(report,'$.mode') AS mode,"
            "json_extract(report,'$.target') AS target,json_extract(report,'$.state') AS state,"
            "json_extract(report,'$.created') AS created FROM audits "
            "WHERE id=? AND version=? AND digest=? ORDER BY receipt DESC",
            params,
        )
    ]
    if not history and receipt is None:
        return dict(state="idle")
    if receipt is None:
        receipt = history[0]["receipt"]
    row = db.execute(
        "SELECT report FROM audits WHERE id=? AND version=? AND digest=? AND receipt=?",
        (*params, receipt),
    ).fetchone()
    if not row:
        raise RunError("核验记录不属于此预设版本")
    return dict(json.loads(row["report"]), receipt=receipt, history=history)


def dispatch(home, data):
    if data["action"] == "import":
        return _import(home, data)
    status = data["action"] == "audit_status"
    key, version = data["id"], data["version"]
    mode, target = data.get("mode", "full"), data.get("target", "")
    if key in _GLOBAL:
        mode, target = "system", ""
    elif mode not in ("quick", "full", "target") or not isinstance(target, str) or len(target) > 512:
        raise RunError("请选择核验范围")
    target = target.strip() if mode == "target" else ""
    if mode == "target" and not target:
        raise RunError("请指定核验目标")

    path = home / "presets" / ".audit.lock"
    with shelf._db(home) as db, nullcontext() if status else lease(path) as fd:
        if fd is None:
            # Polling a large live snapshot must not read and hash all its files.
            live = preview(path)
            if live.get("id") == key and live.get("version") == version:
                if (status and data.get("receipt") in (None, live.get("receipt"))) or (
                    not status and (live["mode"], live["target"]) == (mode, target)
                ):
                    return dict(live, state="running")
            if not status:
                raise RunError("已有预设在核验，请稍后再试")
        else:
            os.ftruncate(fd, 0)
        digest = _digest(_item(home, data))
        if status:
            return _status(db, key, version, digest, data.get("receipt"))

        # Reserve a new row per attempt. An interruption must stay visible as
        # the latest attempt without ever erasing prior evidence.
        stale = dict(
            state="failed",
            mode=mode,
            target=target,
            message="核验中断，请重新核验",
            created=now(),
            attempt=secrets.token_hex(12),
        )
        reservation = encode(stale)
        receipt = db.execute(
            "INSERT INTO audits(id,version,digest,report) VALUES(?,?,?,?)",
            (key, version, digest, reservation),
        ).lastrowid
        db.commit()
        request = dict(id=key, version=version, receipt=receipt, mode=mode, target=target, phase="prepare")
        publish(fd, request)
        spawn(
            _worker,
            dict(request, fd=fd, home=str(home), digest=digest, reservation=reservation),
            pass_fds=(fd,),
        )
        return dict(request, state="running")
