"""Run Tenon in a fresh project through its CLI.

Only use trusted local sources, Lake packages and case templates. This
adapter limits candidate input and isolates files. It is not a sandbox.
"""

from collections import OrderedDict
from contextlib import ExitStack, contextmanager, nullcontext, suppress
from copy import deepcopy
from contextvars import ContextVar
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
from threading import Lock

from tenon.portable import (
    handoff,
    kill_tree,
    lease_fd,
    mount_directory,
    private_dir,
    private_output,
    relative_path,
)
from tenon.kernel_gate import memory_pressure as _memory_pressure, resource_failure
from tenon.models import Node, Workspace
from tenon.plan import Plan, WorkspaceEvidence, unique_keys
from tenon.store import Store, digest, file_digest, validate
from . import builds
from .packages import build_background, export_packages, git
from .declarations import (
    MODULE,
    ProofError,
    StaleCandidate,
    _DECL,
    _masked,
    _signature_parts,
    basic_arithmetic_target,
    block_file,
    caller_source,
    check_signature,
    dynamic_target,
    extend_target,
    generated_caller,
    lake_libraries,
    module_imports,
    module_name,
    module_nodes,
    names_for,
    negative_target,
    outputs,
    packed_headers_match,
    preview,
    reject_commands,
    rename_imports,
    render,
    reservations,
    signature_refs,
    source_header,
    support_modules,
    with_imports,
    with_notation_scopes,
)


# This file belongs to the runner. Mathematical state stays in the plan and
# workspace evidence. A user project is never opened for editing in place.
META = ".proof-project.json"
PENDING = ".proof-pending.json"
LOGS = ("operations.jsonl", "verifications.jsonl")
LAKE_FILES = {"lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json"}


def elan_toolchain(spec):
    """Resolve the active Elan installation without invoking a downloading shim."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan").expanduser()
    return home / "toolchains" / spec.replace("/", "--").replace(":", "---")


class NoWorkspace(ProofError):
    """A bare plan needs an initial Lake workspace."""


class UnavailableReuse(ProofError):
    """A saved import has lost its current evidence."""

    def __init__(self, missing):
        self.missing = missing
        super().__init__("只能复用已合入本工作区的声明")


class RouteBusy(ProofError):
    """Removing a branch would strand the specified live assignments."""

    def __init__(self, goals, item):
        self.goals = sorted(goals)
        self.item = item
        super().__init__("暂不能移除有在途任务的目标 " + "、".join(self.goals))


def negative_check(target, helpers):
    """Regenerate the frozen negation, adding only declared helper modules."""
    check = negative_target(target)
    imports = set()
    for helper in helpers:
        if not helper or helper.get("refutes") or helper.get("workspace") != target["workspace"]:
            raise ProofError("否定检验仅可使用本工作区已登记的辅助声明")
        imports.add(module_name(helper["file"]))
    check["header"] = with_imports(check["header"], imports)
    return check


class VerificationLimit(ProofError):
    """A process deadline or exhaustion of host resources gives no mathematical verdict."""

    def __init__(self, message, *, memory=False):
        super().__init__(message)
        self.memory = memory


class _Acceptance:
    """Time a full or partial delivery audit. Progress never confers acceptance."""

    def __init__(self, folder, total, timeout, fixed, emit, partial):
        self.folder, self.total = folder, total
        self.base, self.fixed, self.emit = timeout, fixed, emit
        self.partial = partial
        self.attempt = 0
        self.memory_retry = False

    def start(self):
        private_dir(self.folder)
        if self.folder.is_symlink() or not self.folder.is_dir():
            raise ProofError("核验暂存路径异常")
        (self.folder / "progress.json").unlink(missing_ok=True)
        self.attempt += 1
        self.started = self.changed = time.monotonic()
        self.limit = self.fixed or self.base * self.attempt
        self.last = {}
        self.sent = -1
        self.report(dict(phase="build", done=0, total=self.total))

    def report(self, data):
        now = time.monotonic()
        if data == self.last:
            return
        phase = data["phase"]
        if not self.fixed and phase != "build" and self.total > 1:
            # Count processes after grouping, not declarations. Keep a bounded
            # absolute deadline even if the worker continues to report progress.
            launches = data.get("isolated", 0) + data.get("batches", 0) + data.get("fallback", 0)
            seconds = min(120, max(1, (data.get("per_check_ms") or 5000) / 1000))
            estimate = launches * seconds / max(1, data.get("workers", 1))
            self.limit = max(self.limit, min(86400, int((estimate * 1.5 + 300) * self.attempt)))
        previous = self.last
        self.last, self.changed = data, now
        # Keep the trace small for large imports. The exact count remains in
        # progress.json, including between journal updates.
        if (
            phase != previous.get("phase")
            or data.get("fallback") != previous.get("fallback")
            or data["done"] == self.total
            or now - self.sent >= 10
        ):
            self.sent = now
            self.emit(**data, attempt=self.attempt, partial=self.partial, limit_s=self.limit)

    def sample(self):
        try:
            raw = json.loads((self.folder / "progress.json").read_bytes())
            if (
                raw["phase"] in ("build", "audit", "downstream", "consistency")
                and raw.get("fallback_reason", "")
                in ("", "heartbeat", "lean", "evidence", "unmapped", "changed")
                and raw["total"] == self.total
                and self.last["done"] <= raw["done"] <= self.total
                and all(
                    type(v) in (int, float, bool) and 0 <= v < 1e12
                    for k, v in raw.items()
                    if k not in ("phase", "fallback_reason")
                )
            ):
                self.report(raw)
        except (OSError, ValueError, TypeError, KeyError, RecursionError):
            pass  # No progress credit for a missing or unreadable sample.

    def poll(self):
        self.sample()
        now = time.monotonic()
        idle = (self.fixed or self.base) - (now - self.changed)
        elapsed = now - self.started
        if idle <= 0 or elapsed >= self.limit:
            reason = "核验长时间未推进" if idle <= 0 else "核验已达时限"
            raise VerificationLimit(
                f"{reason}（{int(elapsed)} 秒，已检查 {self.last['done']}/{self.total} 项）"
            )
        return min(idle, self.limit - elapsed)


class UnusedInputs(ProofError):
    """A successful kernel check did not support the planned composition."""

    def __init__(self, plan, goal):
        self.inputs = plan.uncovered[goal]
        super().__init__(plan.reasons[goal])


class DependencyError(ProofError):
    """Pinned project inputs are unavailable. Preserve pending proofs for resume."""


class CallerError(ProofError):
    """The kernel audit succeeded but an isolated downstream example failed."""

    def __init__(self, goals, diagnostic, source=None):
        self.goals = goals
        self.source = source
        super().__init__(diagnostic)


class _DownstreamLimit:
    """One memory guard for the supervisor, standalone verifier and private copies."""

    def __init__(self):
        self.workers = 3
        self.level = self.swapouts = self.last = self.checked_at = None
        self.stable = False
        self.capacity = {}

    def sample(self):
        now = time.monotonic()
        if self.last is not None and now - self.last < 5:
            return False
        details = {}
        level, swapouts = _memory_pressure(sample_swap=True, details=details)
        if level is None and self.capacity:
            # Do not reclaim slots just because a cgroup stopped reporting.
            details["auto_cap"] = min(2, self.capacity.get("auto_cap", 2))
        self.capacity = details
        self.checked_at = int(time.time() * 1000)
        self.stable = (
            level == self.level == 1
            and self.workers == 3
            and self.last is not None
            and now - self.last <= 10
            and swapouts == self.swapouts
        )
        if level != self.level or self.last is None or now - self.last > 120:
            self.since, self.swapouts = now, swapouts
        if level == 1:
            self.swapouts = swapouts
        self.level, self.last = level, now
        if level is None:
            self.workers = min(self.workers, 2) if self.capacity else 3
        elif level == 4 or (
            level == 2
            and now - self.since >= 30
            and swapouts is not None
            and self.swapouts is not None
            and swapouts > self.swapouts
        ):
            self.workers = 1
        elif level == 1 and now - self.since >= 60:
            self.workers = min(3, self.workers + 1)
            self.since = now
        return True


def inside(root, name):
    """Require project-relative names, including for new files."""
    if not isinstance(name, (str, Path)):
        raise ProofError("expected a project path")
    path = Path(name)
    if not relative_path(path) or not path.parts or ".." in path.parts:
        raise ProofError(f"expected a relative project path: {name!r}")
    target = root / path
    if target.resolve() != target:
        raise ProofError(f"project path crosses a symbolic link: {name!r}")
    return target


def read(path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (ValueError, OSError) as exc:
        raise ProofError(f"cannot read {path.name}: {exc}") from exc


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with private_output(path, text=True) as f:
        f.write(text)


@contextmanager
def _proof_lock(root):
    # A concurrent fork can hold a copy of the previous writer's fd until exec,
    # even with CLOEXEC. Retry acquisition briefly, never unlock a worker's lease.
    for delay in (0.001, 0.002, 0.004, 0.008, 0.016, 0):
        try:
            fd = lease_fd(inside(root, ".proof.lock"))
            break
        except BlockingIOError as exc:
            if not delay or os.name != "posix":
                raise ProofError("a proof command is still active") from exc
            time.sleep(delay)
    try:
        yield fd
    finally:
        os.close(fd)


def _pending(root):
    """Validate the undo record before relying on any paths in it."""
    path = inside(root, PENDING)
    if not path.exists():
        return None
    try:
        undo = json.loads(path.read_bytes(), object_pairs_hook=unique_keys)
        # Older runs predate checksums. Validate their full structure too.
        if isinstance(undo, dict) and "sha256" in undo:
            expected = undo.pop("sha256")
            if expected != digest(json.dumps(undo, sort_keys=True).encode()):
                raise ValueError("校验和不符")
        if (
            not isinstance(undo, dict)
            or set(undo) != {"files", "workspace", "fresh", "sizes"}
            or not isinstance(undo["files"], dict)
            or not isinstance(undo["workspace"], str)
            or type(undo["fresh"]) is not bool
            or not isinstance(undo["sizes"], dict)
            or set(undo["sizes"]) != (set() if undo["fresh"] else set(LOGS))
        ):
            raise ValueError("缺少完整的回滚记录")
        return undo
    except (ValueError, OSError) as exc:
        raise ProofError(f"无法读取工程事务，已保留现场（{exc}）") from exc


def _snapshot_gaps(folder):
    """Only fill holes in the most recently recorded workspace, never mix revisions."""
    store = Store(folder)
    log = inside(folder, ".tenon/operations.jsonl")
    if not log.is_file():
        return {}
    with log.open("rb") as f:
        # A large project can have years of history. Read just the last record.
        end, window = f.seek(0, os.SEEK_END), 8192
        while True:
            f.seek(max(end - window, 0))
            tail = f.read()
            if not tail.endswith(b"\n"):
                return {}
            split = tail.rfind(b"\n", 0, -1)
            if split >= 0 or window >= end:
                last = tail[split + 1 :]
                break
            window *= 2

    def blob(key):
        inside(store.state, Path("snapshots") / key)
        return store.read_blob(key)

    # A manifest and its blobs are independently content addressed. A damaged
    # latest record must never silently revert the workspace to an older one.
    key = json.loads(last, object_pairs_hook=unique_keys)["snapshot"]
    manifest = json.loads(blob(key), object_pairs_hook=unique_keys)
    inventory = {".tenon/workspace.json", ".tenon/nodes.json"}
    if not isinstance(manifest, dict) or not inventory.issubset(manifest):
        return {}
    missing = {}
    for name in manifest:
        relative = Path(name)
        if (
            not relative_path(relative)
            or relative.as_posix() != name
            or not (
                name in inventory
                or name in LAKE_FILES
                or relative.suffix == ".lean"
                and not any(p.startswith(".") for p in relative.parts)
            )
        ):
            return {}
        if not (folder / name).exists():
            missing[name] = inside(folder, name)
    if not missing or store.snapshot(False) != {k: v for k, v in manifest.items() if k not in missing}:
        return {}
    return {path: blob(manifest[name]) for name, path in missing.items()}


def recover_workspace_files(project: "ProofProject", *, apply=False):
    """The caller holds the run lock for repair. A dry run never acquires a writer."""

    def collect():
        if inside(project.root, PENDING).exists():
            raise ProofError("请先处理未完成的工程事务")
        result = []
        for name in project.workspaces:
            try:
                missing = _snapshot_gaps(project._workspace(name))
            except (OSError, ValueError, KeyError, TypeError, ProofError):
                continue  # No trusted snapshot. Leave diagnosis to the integrity check.
            for path, data in missing.items():
                if apply:
                    # Publish a private copy atomically without replacing an
                    # existing file or letting future edits corrupt the blob.
                    path.parent.mkdir(parents=True, exist_ok=True)
                    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
                        f.write(data)
                    try:
                        os.link(f.name, path)
                    finally:
                        Path(f.name).unlink(missing_ok=True)
                relative = path.relative_to(project.root).as_posix()
                message = "已通过工作区快照恢复" if apply else "文件缺失，可通过工作区快照恢复"
                result.append(dict(path=relative, message=message, fixed=apply))
        return result

    if not apply:
        return collect()
    with _proof_lock(project.root):
        return collect()


def lake_root(path):
    return any((path / filename).is_file() for filename in ("lakefile.toml", "lakefile.lean"))


def simple_imports(text):
    """Only a contiguous header with single ordinary local imports is trackable."""
    found = set()
    in_body = False
    for line in text.splitlines():
        if not line.strip() or line.lstrip().startswith("--"):
            continue
        if "import" in line:
            match = re.fullmatch(
                r"[ \t]*(?:public[ \t]+)?import[ \t]+(Init|Main(?:\.[\w']+)*)[ \t]*", line
            )
            if in_body or not match:
                raise ValueError("non-simple import")
            found.add(match[1])
        elif not in_body:
            # E.g. a module name on a continuation line must not silently
            # disappear from a one-module-per-line closure.
            if not re.match(
                r"\s*(?:(?:private|public|protected|noncomputable)\s+)*"
                r"(?:theorem|lemma|example|def|abbrev|namespace|open|variable|section)\b", line
            ):
                raise ValueError("unknown header")
            in_body = True
    if module_imports(text) != found:
        raise ValueError("ambiguous imports")
    return found


def _basic_workspace(root):
    """Only recognize Tenon's own package-free template, including saved presets."""
    from .protocol import BASIC_LAKEFILE

    config = root / "lakefile.toml"
    manifest = root / "lake-manifest.json"
    return (
        not any((root / f).exists() for f in ("lakefile.lean", "Mathlib.lean", "Mathlib"))
        and config.is_file()
        and not config.is_symlink()
        and config.read_text(encoding="utf-8") == BASIC_LAKEFILE
        and not manifest.is_symlink()
        and (not manifest.exists() or read(manifest).get("packages") == [])
    )


def local_paths(workspace):
    """Use Lake's resolved dependencies, or literal path requirements in a new project."""
    return _dependencies(
        {name: path.read_bytes() for name in LAKE_FILES if (path := inside(workspace, name)).is_file()}
    )


def _dependencies(files):
    if "lake-manifest.json" in files:
        try:
            manifest = json.loads(files["lake-manifest.json"])
        except ValueError as exc:
            raise ProofError("cannot read lake-manifest.json") from exc
        for package in manifest.get("packages", []):
            if package["type"] == "path":
                yield package["dir"]
        return
    if "lakefile.toml" in files:
        # Python 3.9 lacks tomllib. Only read simple [[require]] paths here;
        # computed or more involved dependency layouts need a Lake manifest.
        active = False
        for line in files["lakefile.toml"].decode("utf-8").splitlines():
            if line.lstrip().startswith("["):
                active = bool(re.match(r"\s*\[\[\s*require\s*\]\]", line))
            if active and re.match(r"\s*path\s*=", line):
                literal = re.fullmatch(r"""\s*path\s*=\s*(["'])([^'"\\]+)\1\s*(?:#.*)?""", line)
                if not literal:
                    raise ProofError("a nonliteral path needs a lake-manifest.json")
                yield literal[2]
        return
    lean = files.get("lakefile.lean", b"").decode("utf-8")
    for dependency in re.findall(r"(?m)^\s*require\s+[^\n]+?\s+from\s+([^\n]+)", lean):
        if dependency.startswith("git "):
            continue
        literal = re.fullmatch(r'"[^"\\]+"(?:\s*/\s*"[^"\\]+")*\s*(?:--.*)?', dependency)
        if not literal:
            raise ProofError("a computed Lake requirement needs a lake-manifest.json")
        yield Path(*re.findall(r'"([^"]+)"', dependency)).as_posix()


def workspace_names(root, data, case, requested):
    """A sibling project does not implicitly grant access to its Lean files."""
    names = set(requested or ()) | set(case.get("workspaces", [])) | set(case.get("packages", {}))
    names.update(t["workspace"] for t in case.get("targets", {}).values())
    for g in data["goals"].values():
        for ref in [g.get("proof", ""), *g.get("children", [])]:
            if "#" in ref:
                names.add(ref.partition("#")[0])
    if not names:
        options = [
            p.name
            for p in root.iterdir()
            if not p.name.startswith(".") and not p.is_symlink() and lake_root(p)
        ]
        if not options:
            raise NoWorkspace("no Lake workspace found")
        if len(options) > 1:
            raise ProofError("multiple Lake workspaces; select one with --workspace")
        names.add(options[0])
    todo = list(names)
    while todo:
        name = todo.pop()
        workspace = inside(root, name)
        if not lake_root(workspace) or Path(name).as_posix() != name:
            raise ProofError(f"expected a Lake workspace: {name}")
        for relative in local_paths(workspace):
            path = Path(relative)
            if not relative_path(path):
                raise ProofError("local Lake dependencies must use relative paths")
            dep = Path(os.path.normpath(Path(name) / path)).as_posix()
            if inside(root, dep) != (workspace / path).resolve():
                raise ProofError(f"invalid path dependency: {relative}")
            if dep not in names:
                names.add(dep)
                todo.append(dep)
    return sorted(names)


def copy_workspace(source, dest, continuing):
    """Copy Lean source and lock files only. Never import logs or local build artifacts."""
    dest.mkdir(parents=True)
    for base, dirs, files in os.walk(source):
        dirs[:] = [d for d in dirs if not d.startswith(".") and not lake_root(Path(base) / d)]
        for file in files:
            if file.startswith(".") or (file not in LAKE_FILES and not file.endswith(".lean")):
                continue
            path = (Path(base) / file).relative_to(source)
            target = dest / path
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(inside(source, path), target)
    if continuing and (source / ".tenon").is_dir():
        # A continuation may have bindings. Copy the inventory, then regenerate
        # evidence against this run's source. No previous session is replayed.
        state = dest / ".tenon"
        (state / "snapshots").mkdir(parents=True)
        for name in ("nodes.json", "workspace.json"):
            shutil.copyfile(inside(source, ".tenon/" + name), state / name)
        for name in ("operations.jsonl", "verifications.jsonl"):
            (state / name).touch()


def _package_dir(cache, name, *, mounted):
    if Path(name).name != name or name in ("", ".", ".."):
        raise ProofError(f"invalid dependency name: {name}")
    path = cache / name
    if mounted and (
        path.is_symlink()
        or os.name == "nt"
        and path.exists()
        and path.lstat().st_reparse_tag == stat.IO_REPARSE_TAG_MOUNT_POINT
    ):
        # Only reattach the direct, absolute link produced by attach_packages.
        # Do not relax inside() for arbitrary links in a new cache or checkout.
        link = os.readlink(path)
        if os.name == "nt":
            link = link.removeprefix("\\\\?\\")
            if link.startswith("UNC\\"):
                link = "\\\\" + link[4:]
        target = Path(link)
        if target.name != name or not target.is_absolute() or target.resolve() != target:
            raise ProofError(f"invalid dependency link: {name}")
        return target
    return inside(cache, name)


def attach_packages(workspace, cache, workspaces, *, mounted=False):
    lock = workspace / "lake-manifest.json"
    if not lock.exists():
        if cache:
            raise ProofError("a cache requires a pinned lake-manifest.json")
        return
    manifest = read(lock)
    if cache and manifest.get("packagesDir", ".lake/packages") != ".lake/packages":
        raise ProofError("unexpected packagesDir")
    for pkg in manifest.get("packages", []):
        if pkg["type"] == "path":
            if (workspace / pkg["dir"]).resolve() not in workspaces:
                raise ProofError(f"Lake dependency outside this round: {pkg['dir']}")
        elif cache and pkg["type"] == "git":
            name = pkg["name"]
            package = _package_dir(Path(cache).resolve(), name, mounted=mounted)
            # The detached verifier checks the revision and worktree together
            # in _inputs() before using the checkout and again before publishing.
            if not mounted:
                try:
                    if git(package, "rev-parse", "HEAD") != pkg.get("rev"):
                        raise ProofError(f"dependency revision mismatch: {name}")
                except ValueError as exc:
                    raise ProofError(str(exc)) from exc
            dest = workspace / ".lake/packages" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            mount_directory(package, dest)


def _same_seed_lock(a, b):
    """Preserve every JSON token and its order. Ignore only whitespace outside strings."""
    def unique(pairs):
        if len(dict(pairs)) != len(pairs):
            raise ValueError("ambiguous dependency manifest")
        return dict(pairs)

    def compact(raw):
        # Fail closed for malformed JSON and duplicate keys. Preserve escapes,
        # numbers, paths and array order exactly, including spaces in string values.
        json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid)
        return re.sub(rb'"(?:[^"\\]|\\.)*"|[ \t\r\n]+',
                      lambda m: m[0] if m[0].startswith(b'"') else b'', raw)

    def invalid(_):
        raise ValueError("invalid JSON constant")

    try:
        return compact(a) == compact(b)
    except (ValueError, RecursionError):
        return False


def git_packages(workspace):
    lock = workspace / "lake-manifest.json"
    manifest = read(lock) if lock.is_file() else {}
    cache = inside(workspace, manifest.get("packagesDir", ".lake/packages"))
    packages = {}
    for pkg in manifest.get("packages", []):
        if pkg["type"] != "git":
            continue
        name = pkg["name"]
        if not name or Path(name).name != name or name == ".." or not pkg.get("rev"):
            raise ProofError(f"无效的 Lake 依赖或未固定版本 {name}")
        packages[name] = pkg
    return cache, packages


def _package_inputs(workspace, checked):
    """Pin each linked checkout as well as the lockfile, once per distinct path."""
    cache, packages = git_packages(workspace)
    for name, pkg in packages.items():
        path = _package_dir(cache, name, mounted=True)
        if path not in checked:
            repo = path / ".git"
            if not repo.is_dir() or repo.is_symlink():
                raise ProofError(f"依赖目录必须是独立检出 {path}")
            try:
                # One read-only Git query for both HEAD and source changes.
                # Lake generates files even in packages without a .gitignore.
                lines = git(
                    path,
                    "status",
                    "--porcelain=v2",
                    "--branch",
                    "--no-ahead-behind",
                    "--untracked-files=normal",
                    "--",
                    ".",
                    ":(exclude,glob)**/.lake/**",
                ).splitlines()
            except ValueError as exc:
                raise ProofError(str(exc)) from exc
            if any(not line.startswith("# ") for line in lines):
                raise ProofError(f"{name} 有未提交变更")
            checked[path] = next(
                (line.removeprefix("# branch.oid ") for line in lines if line.startswith("# branch.oid ")),
                None,
            )
        if checked[path] != pkg["rev"]:
            raise ProofError(f"dependency revision mismatch: {name}")
        yield ".lake/packages/" + name, str(path)


def copy_pinned_packages(source, dest, *, metrics=None):
    """Reuse local git checkouts without linking to the originals' build trees."""
    output, packages = git_packages(dest)
    # Local projects can use one common packages directory (e.g. ../shared).
    # Resolve it before checking each checkout and copying its tracked files.
    local = (source / output.relative_to(dest)).resolve()
    pins = {name: (pkg["rev"], pkg["url"]) for name, pkg in packages.items() if (local / name).is_dir()}
    if pins:
        export_packages(local, output, pins, metrics=metrics)


def _pending_claims(targets, goals, workspace):
    """Only unpublished local propositions can have obsolete planning imports."""
    return {
        module_name(t["file"]): t["decl"]
        for key, t in targets.items()
        if t["workspace"] == workspace
        and key in goals
        and not goals[key].get("proof")
        and goals[key].get("kind") != "definition"
        and t.get("kind") != "definition"
        and not t.get("modules")
        and not t.get("core")
    }


def preview_imports(targets, goals, goal):
    """Retain the background a child module would re-export once proved."""
    todo, seen, omitted, background = [goal], set(), set(), set()
    pending = _pending_claims(targets, goals, targets[goal]["workspace"])
    referenced = set()
    scoped = targets[goal]["header"].startswith("module\n")
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        node = goals.get(key, {})
        # Ordinary previews splice only the direct premise headers. Fixed
        # module templates also inherit their descendants' public imports.
        if key == goal or scoped or node.get("kind") == "group":
            todo.extend(node.get("children", ()))
        if key in targets:
            item = targets[key]
            if item.get("kind") == "definition" or node.get("proof"):
                continue  # Keep the actual Lean import in every conditional preview.
            # Old premise headers can still name unfinished siblings or
            # detached branches. Never drop a real signature input.
            if key != goal:
                omitted.add(module_name(item["file"]))
            imports = module_imports(item["header"])
            omitted.update(imports & pending.keys())
            referenced.update(signature_refs(item["header"]))
            if key != goal and item["header"].startswith("module\n"):
                background.update(imports)
    omitted = {mod for mod in omitted if pending.get(mod) not in referenced}
    return dict(omitted=omitted, background=background - omitted)


def condition_imports(targets):
    """Build once per frontier. The set changes as implementations are published."""
    internal = {
        module_name(t["file"])
        for t in targets.values()
        if t.get("kind") != "definition" and not t.get("modules")
    }
    internal.update(module_name(t["core"]["file"]) for t in targets.values() if t.get("core"))
    return internal


def condition_key(targets, goal, ids, *, internal=None):
    """Child implementation imports are omitted from the conditional overlay."""
    if internal is None:
        internal = condition_imports(targets)
    raw = [(goal, targets[goal]["header"])]
    for k in ids:
        header = targets[k]["header"]
        raw.append(
            (
                k,
                "".join(
                    line for line in header.splitlines(keepends=True) if not module_imports(line) & internal
                ),
            )
        )
    return hashlib.sha256(json.dumps(raw).encode()).hexdigest()


_IMPORTS = OrderedDict()
_IMPORTS_LOCK = Lock()


def _source_imports(data, digest):
    """Parsing can be reused across snapshots. Source hashes may not be."""
    with _IMPORTS_LOCK:
        if digest in _IMPORTS:
            _IMPORTS.move_to_end(digest)
            return _IMPORTS[digest]
    names = frozenset(module_imports(data.decode("utf8")))
    # Keep neither proof text nor arbitrarily large import lists.
    if len(data) <= 128 * 1024 and len(names) <= 256 and sum(map(len, names)) <= 8192:
        with _IMPORTS_LOCK:
            _IMPORTS[digest] = names
            if len(_IMPORTS) > 256:
                _IMPORTS.popitem(last=False)
    return names


def _base_environment(name, load):
    files = {k: data for k in LAKE_FILES if (data := load(name, k)) is not None}
    hashes = {}
    for file, data in files.items():
        if file == "lake-manifest.json" and not json.loads(data).get("packages"):
            continue  # Lake may generate an empty manifest on first use.
        hashes[name + "/" + file] = hashlib.sha256(data).hexdigest()
    return hashes, tuple(_dependencies(files))


def _base_module(name, path, load):
    data = load(name, path)
    if data is not None:
        digest = hashlib.sha256(data).hexdigest()
        return digest, _source_imports(data, digest)


def draft_base(goal, goals, original, target, load, *, shared=None):
    """The editor and read-only monitor use the same revision with different file readers."""
    inputs, todo = {}, [goal]
    if shared is None:
        shared = {}
    roots = {target["workspace"]}
    while todo:
        key = todo.pop()
        if key in inputs:
            continue
        item = goals.get(key, {"proof": key})
        inputs[key] = item
        if item.get("proof"):
            roots.add(item["proof"].partition("#")[0])
        todo.extend(item.get("children", []))

    # Pin package revisions. Only follow local path dependencies within the run.
    sources, pending = {}, list(roots)
    while pending:
        name = pending.pop()
        if name not in shared:
            shared[name] = _base_environment(name, load)
        hashes, dependencies = shared[name]
        sources.update(hashes)
        for relative in dependencies:
            dep = Path(os.path.normpath(Path(name) / relative)).as_posix()
            if dep not in roots:
                roots.add(dep)
                pending.append(dep)

    modules = set().union(*(module_imports(part["header"]) for part in outputs(target)))
    modules.update(target.get("build", []))
    seen = set()
    while modules:
        module = modules.pop()
        if module in seen:
            continue
        seen.add(module)
        path = module.replace(".", "/") + ".lean"
        for name in roots:
            if (name, path) not in shared:
                shared[name, path] = _base_module(name, path, load)
            record = shared[name, path]
            if record is not None:
                sources[name + "/" + path] = record[0]
                modules.update(record[1] - seen)
    payload = json.dumps([original, target, inputs, sources], sort_keys=True)
    return hashlib.sha256(payload.encode()).hexdigest()


def _support_nodes(goal, target):
    nodes = module_nodes(goal, target)
    if target.get("core"):
        core = target["core"]
        # ':' is outside the plan ID grammar. Older projects retain their IDs.
        nodes.append(
            dict(
                id=core.get("node_id", f"{goal}-core"),
                title=core["decl"],
                parent_id=goal,
                kind="lemma",
                lean_decl_name=core["decl"],
                lean_file=core["file"],
                literal_statement=core["header"],
                depends_on=[],
            )
        )
    return nodes


def _block_library(target):
    """A Block-like name alone is not evidence that Tenon owns the module."""
    path = target["file"]
    if "/Block" in path:
        library = module_name(path).rpartition(".")[0]
        if library and path == block_file(library, target["decl"]):
            return library


def _route_signature(target):
    """Compare generated leaves syntactically. This is never kernel evidence."""
    if (
        not target
        or target.get("refutes")
        or target.get("kind") == "definition"
        or target.get("modules")
        or not _block_library(target)
        or not generated_caller(target)
    ):
        return None
    header = target["header"].rstrip()
    command = _DECL.search(header)
    if not command or "«" in header or _masked(header) != header or not header.endswith(":= by"):
        return None
    try:
        binders, result = _signature_parts(header[command.end() : -len(":= by")].strip())
    except ProofError:
        return None
    context = tuple(s.strip() for s in header[: command.start()].splitlines() if s.strip())
    return target["workspace"], context, [b.split() for b in binders], result.split()


def _retries_blocked(old, new, negative):
    if old == new:
        return True
    if not negative:
        return False
    # A failed counterexample search does not justify upgrading almost
    # everywhere to everywhere under the same or fewer hypotheses.
    ws, context, params, result = old
    space, imports, args, claim = new
    if ws != space or result[:1] != ["∀ᵐ"] or claim != ["∀", *result[1:]]:
        return False
    if tuple(s for s in context if s in imports or not s.startswith("open scoped ")) != imports:
        return False
    remaining = iter(params)
    return all(arg in remaining for arg in args)


def _parts(target):
    yield target
    yield from support_modules(target)
    if target.get("core"):
        yield target["core"]


def _open_check_host(scope, root, goal, targets, protected):
    """Only a unique, reachable direct consumer may host a shared leaf's explicit request."""
    seen, todo, hosts = set(), [root], []
    while todo:
        key = todo.pop()
        if key in seen or scope[key].get("blocked"):
            continue
        seen.add(key)
        children = scope[key].get("children", ())
        if goal in children:
            hosts.append(key)
        todo.extend(children)
    if len(hosts) != 1:
        return None
    other = hosts[0]
    target = targets.get(other, {})
    if (
        other in protected
        or scope[other].get("kind") in ("group", "definition")
        or scope[other].get("proof")
        or target.get("workspace") != targets[goal]["workspace"]
        or target.get("refutes")
        or other + "-refutation" in targets
    ):
        return None
    return other


class ProofProject:
    """A round-local CLI adapter. Submit and plan updates have a single writer."""

    def __init__(self, root, plan, goal, *, timeout=300, cancel=None, log=None, background_cache=None):
        self.root = Path(root).resolve(strict=True)
        self.plan = inside(self.root, plan)
        self.goal = goal
        self.timeout = timeout
        self.cancel = cancel
        self.log = log
        self.targets = {}
        self.workspaces = []
        self.environment = None
        self.imports = None
        self._built = set()
        # Cold requests share one build lane. Never wait for it under a writer lock.
        self._build_lane = Lock()
        self._preparation = ContextVar("build_preparation", default=None)
        self.lean_queue = None
        self._standalone = _DownstreamLimit()
        self.extended_callers = {}
        # Only a negative filter for textual suggestions. Never cache readiness.
        self.statement_shapes = {}
        self.reopened_scopes = set()
        self.background_cache = background_cache
        self.audit_home = self.audit_event = self.audit_checkpoint = None
        self.audit_limit = 0
        self._acceptance = None
        self._lock = ContextVar("proof_writer", default=None)
        self._call = ContextVar("proof_operation", default=None)

    def configure_audit(self, journal, config, *, checkpoint=None):
        self.audit_home = journal.path
        self.audit_limit = config.get("verify_timeout", 0)
        self.audit_checkpoint = checkpoint
        self.audit_event = lambda **data: journal.event("verification_progress", "system:verifier", **data)

    @property
    def _downstream(self):
        return self.lean_queue.pressure if self.lean_queue else self._standalone

    @classmethod
    def prepare(
        cls,
        source,
        destination,
        *,
        goal=None,
        workspaces=None,
        environment=None,
        claim_environment=None,
        package_metrics=None,
        imports=None,
        **options,
    ):
        """Accept a case directory or an explicit unfinished plan to continue."""
        source = Path(source).resolve(strict=True)
        dest = Path(destination).absolute()
        if dest.exists() or dest.is_symlink():
            raise ProofError("the destination must be new")
        continuing = source.is_file()
        src = source.parent if continuing else source
        case = {} if continuing else read(inside(src, "case.json"))
        plan = source.name if continuing else case["plan"]
        plan_path = inside(src, plan)
        data = read(plan_path)
        target = goal or case.get("goal") or data["root"]
        if target not in data["goals"]:
            raise ProofError(f"unknown goal: {target}")
        if not continuing and any(g.get("proof") for g in data["goals"].values()):
            raise ProofError("a fresh case must not contain pre-bound answers")
        folders = plan_path.parent
        if environment:
            if not continuing or workspaces or any(g.get("proof") for g in data["goals"].values()):
                raise ProofError("背景工程只能用于新计划")
            environment = Path(environment).resolve(strict=True)
            if not lake_root(environment) or "#" in environment.name:
                raise ProofError(
                    "--environment 需要一个含 lakefile.toml 或 lakefile.lean 的 Lake 工程目录，目录名不能含 #"
                )
            folders, workspaces = environment.parent, [environment.name]
        names = workspace_names(folders, data, case, workspaces)
        if continuing and cls(src, plan, target, **options).check()["state"] == "done":
            raise ProofError("the selected goal is already complete")
        if any(dest.resolve().is_relative_to(inside(folders, name)) for name in names):
            raise ProofError("the destination must be outside source workspaces")
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent) as temp:
            staging = Path(temp).resolve() / "project"
            plan_copy = staging / plan
            plan_copy.parent.mkdir(parents=True)
            shutil.copyfile(plan_path, plan_copy)
            project = cls(staging, plan, target, **options)
            project.workspaces = names
            project.environment = environment.name if environment else None
            project.imports = imports
            allowed = {inside(plan_copy.parent, w) for w in names}
            for name in names:
                local = inside(plan_copy.parent, name)
                original = inside(folders, name)
                if name == project.environment and claim_environment and claim_environment(original, local):
                    continue
                copy_workspace(original, local, continuing and not environment)
                attach_packages(local, case.get("packages", {}).get(name), allowed)
                if name == project.environment:
                    copy_pinned_packages(original, local, metrics=package_metrics)
            for name, entry in case.get("targets", {}).items():
                if data["goals"].get(name, {}).get("kind") == "definition":
                    entry = dynamic_target(entry)
                project._validate(name, entry)
                project.targets[name] = entry
            project._save()
            if project.check()["state"] == "done":
                raise ProofError("the selected goal is already complete")
            staging.rename(dest)
        return cls.open(dest, **options)

    @classmethod
    def open(cls, destination, *, recover=True, **options):
        root = Path(destination).resolve(strict=True)
        if inside(root, PENDING).exists():
            if not recover:
                raise ProofError("proof transaction is pending, retry after recovery")
            # The interrupted transaction may have been replacing META itself.
            with _proof_lock(root):
                undo = _pending(root)
                if undo:
                    project = cls._from_metadata(root, undo["files"], **options)
                    project._recover(undo)
                    return project
        return cls._from_metadata(root, {}, **options)

    @classmethod
    def _from_metadata(cls, root, files, **options):
        try:
            meta = (
                json.loads(files[META], object_pairs_hook=unique_keys)
                if META in files
                else read(inside(root, META))
            )
            if (
                not isinstance(meta, dict)
                or not isinstance(meta.get("plan"), str)
                or not isinstance(meta.get("goal"), str)
                or not isinstance(meta.get("targets"), dict)
                or not isinstance(meta.get("workspaces"), list)
                or not all(isinstance(w, str) for w in meta["workspaces"])
            ):
                raise ValueError("工程元数据不完整")
        except (TypeError, ValueError) as exc:
            raise ProofError(f"无法读取 {META}（{exc}）") from exc
        project = cls(root, meta["plan"], meta["goal"], **options)
        project.workspaces = meta["workspaces"]
        project.environment = meta.get("environment")
        project.imports = meta.get("imports")
        project.targets = meta["targets"]
        return project

    def _save(self):
        data = dict(
            plan=self.plan.relative_to(self.root).as_posix(),
            goal=self.goal,
            workspaces=self.workspaces,
            targets=self.targets,
        )
        if self.environment:
            data["environment"] = self.environment
        if self.imports:
            data["imports"] = self.imports
        write(self.root / META, json.dumps(data, ensure_ascii=False, indent=2) + "\n")

    @contextmanager
    def operation(self, *, run_id, call_id, actor, actor_type, role, task, tool, channel):
        """Link committed Tenon operations to the caller already authorized by the runtime."""
        trace = dict(
            run_id=run_id,
            call_id=call_id,
            requested_by=actor,
            actor_type=actor_type,
            role=role,
            task=task,
            tool=tool,
            caller_channel=channel,
        )
        receipt = {"operations": []}
        token = self._call.set((trace, receipt))
        try:
            yield receipt
        finally:
            self._call.reset(token)

    def _child_environment(self):
        env = os.environ.copy()
        if self.environment:
            # Match the LSP session, which selects Lean from the copied toolchain.
            env.pop("LEAN_SYSROOT", None)
            env.pop("ELAN_TOOLCHAIN", None)
        for key in list(env):
            if key in ("PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH") or key.startswith("TENON_"):
                del env[key]
        return env

    def _run(self, *args, data=None, allowed=(0,), actor=None, cwd=None, offline=False):
        if self.cancel and self.cancel():
            raise ProofError("proof execution cancelled")
        from tenon import host_resources

        guard = (
            host_resources.reserve("lean", cancelled=self.cancel)
            if cwd and args and Path(args[0]).name in ("lake", "lean")
            else nullcontext()
        )
        try:
            with guard:
                return self._execute_command(*args, data=data, allowed=allowed, actor=actor, cwd=cwd, offline=offline)
        except host_resources.Unavailable as exc:
            raise ProofError(str(exc)) from exc

    def _execute_command(self, *args, data=None, allowed=(0,), actor=None, cwd=None, offline=False):
        env = self._child_environment()
        if cwd:
            command = list(map(str, args))
            if offline:
                # The optional standby must not trigger Elan installation or
                # allow Lake to fetch a missing remote in the background.
                env.update(GIT_ALLOW_PROTOCOL="file", GIT_TERMINAL_PROMPT="0", MATHLIB_NO_CACHE_ON_UPDATE="1")
                elan, lake = shutil.which("elan"), shutil.which("lake")
                if elan and lake and os.path.samefile(elan, lake):
                    toolchain = (Path(cwd) / "lean-toolchain").read_text(encoding="utf-8").strip()
                    prefix = elan_toolchain(toolchain) / "bin"
                    command[0] = str(prefix / "lake")
                    env["PATH"] = str(prefix) + os.pathsep + env.get("PATH", "")
        else:
            # The desktop interpreter omits the working directory from sys.path.
            # Pass only this core, never a path supplied by the project.
            if env.get("PYTHONSAFEPATH"):
                env["PYTHONPATH"] = str(Path(__file__).resolve().parents[1])
            command = [sys.executable, "-B", "-X", "utf8", "-m", "tenon", args[0]]
            if args[0] != "plan":
                call = self._call.get()
                if call:
                    command.extend(("--runtime-call", json.dumps(call[0], ensure_ascii=False)))
                    actor = actor or call[0]["requested_by"]
                command.append("--actor=" + (actor or "system:runtime"))
            command.extend(map(str, args[1:]))
        if self.log:
            prefix = "" if cwd else "tenon "
            self.log(prefix + " ".join(str(a).replace(str(self.root), ".") for a in args))
        lock = self._lock.get()
        audit = self._acceptance if not cwd and args[0] == "verify" else None
        if audit:
            audit.start()
            env["TENON_VERIFY_DIR"] = str(audit.folder)
            if audit.attempt > 1 and not audit.memory_retry:
                env["TENON_VERIFY_ISOLATE"] = "1"
        # A slow reader can outlive the first communicate timeout. Some Python
        # versions then stop writing the rest of a pipe. Give the child the
        # complete input up front and poll only for output and cancellation.
        with (
            tempfile.TemporaryFile() if data else nullcontext(subprocess.DEVNULL) as stdin,
            handoff(lock) as (_, options),
        ):
            if data:
                stdin.write(data.encode("utf-8"))
                stdin.seek(0)
            proc = subprocess.Popen(
                command,
                cwd=cwd or Path(__file__).resolve().parents[1],
                text=True,
                encoding="utf-8",
                stdin=stdin,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=env,
                start_new_session=True,
                **options,
            )
        try:
            deadline = time.monotonic() + self.timeout
            while True:
                if self.cancel and self.cancel():
                    raise ProofError("proof execution cancelled")
                if audit and self.audit_checkpoint:
                    self.audit_checkpoint()
                remaining = audit.poll() if audit else deadline - time.monotonic()
                if remaining <= 0:
                    error = VerificationLimit if args[0] in ("verify", "lake") else ProofError
                    raise error(f"tenon {args[0]} timed out in {self.timeout}s")
                try:
                    stdout, stderr = proc.communicate(timeout=min(remaining, 0.3))
                    if audit:
                        audit.sample()
                    break
                except subprocess.TimeoutExpired:
                    # Use the existing cancellation loop to observe long builds.
                    if self.lean_queue and args[0] in ("verify", "lake"):
                        self.lean_queue.sample_lean()
                    elif not cwd and args[0] == "verify":
                        self._downstream.sample()
        except BaseException:
            with suppress(ProcessLookupError):
                kill_tree(proc)
            proc.communicate()
            raise
        if proc.returncode not in allowed:
            message = (stdout + stderr).strip()
            # The verify subprocess forwards a failed kernel_gate.lake invocation
            # on stderr. Do not match a Lean source location or a quoted identifier.
            if args[0] in ("verify", "lake") and (
                resource_failure(proc.returncode, message)
                or args[0] == "verify"
                and re.match(r"(?:lake [^\n]+ exited (?:-9|137)(?:\n|$)|TENON_VERIFY_LIMIT )", stderr)
            ):
                raise VerificationLimit(f"核验进程被终止或内存不足。{message[-1500:]}", memory=True)
            if args[0] == "verify" and len(message) > 4000:
                # stderr contains the actual failing declaration/caller. Preserve
                # the first cause as well as the trailing caller recovery marker.
                detail = stderr.strip() or message
                message = detail if len(detail) <= 4000 else detail[:2450] + "\n…\n" + detail[-1500:]
            raise ProofError(f"tenon {args[0]} failed ({proc.returncode})\n{message[-4000:]}")
        return subprocess.CompletedProcess(command, proc.returncode, stdout, stderr)

    def _workspace(self, name):
        if name not in self.workspaces:
            raise ProofError(f"unknown workspace: {name}")
        return inside(self.plan.parent, name)

    def load_plan(self):
        """One current, fully validated plan for a single read or locked edit."""
        if self.cancel and self.cancel():
            raise ProofError("proof execution cancelled")
        try:
            plan = Plan.load(self.plan)
            if self.goal not in plan.items:
                raise ValueError(f"未知目标 {self.goal}")
            return plan
        except (ValueError, OSError, KeyError, TypeError, AttributeError, RecursionError) as exc:
            raise ProofError(f"cannot load plan: {exc}") from exc

    def show(self, goal=None):
        plan = self.load_plan()
        goal = self.goal if goal is None else goal
        if not plan.contains(self.goal, goal):
            raise ProofError(f"outside current scope: {goal}")
        return plan.view(goal)

    def _scope(self):
        return self.show()["goals"]

    def _new_claim(self, goal, *, allow_group=False, early=False, plan=None, refuting=False):
        scope = plan.view(self.goal)["goals"] if plan else self._scope()
        claim = scope.get(goal)
        if not claim or claim.get("proof") or (not allow_group and claim.get("kind") == "group"):
            raise ProofError(f"{goal} is not a new mathematical claim")
        if claim["state"] not in ("prove", "compose", "split") and not (
            early and claim["state"] == "waiting" and self.premises(goal, plan)
        ):
            if refuting and claim["state"] == "waiting" and claim.get("children"):
                raise ProofError("本项 waiting，已有子项。须等直接前提全部核验后再申请否定检验，保留原有依赖。")
            raise ProofError(f"{goal} is not ready for a new proof: {claim['state']}")
        return scope

    def _change(self, plan, goal, action, value=None):
        # Caller owns the proof lock. Plan.change validates the complete
        # candidate before its atomic save, exactly as in the plan CLI.
        try:
            revised = plan.change(goal, action, value)
            if self.cancel and self.cancel():
                raise ProofError("proof execution cancelled")
            revised.save()
            return revised
        except (ValueError, OSError, KeyError, TypeError, AttributeError, RecursionError) as exc:
            raise ProofError(f"plan {action} failed: {exc}") from exc

    def block(self, goal, reason):
        with self._locked():
            plan = self.load_plan()
            if (
                goal not in plan.goals
                or plan.goals[goal].get("blocked")
                or plan.states[goal] == "done"
                or not plan.contains(self.goal, goal)
            ):
                raise ProofError(f"cannot block this goal: {goal}")
            if not isinstance(reason, str) or not reason.strip():
                raise ProofError("expected a reason for blocking")
            return self._ready(self._change(plan, goal, "block", reason).report(self.goal))

    def resume(self, goal):
        return self.resume_many([goal])

    def resume_many(self, goals):
        with self._locked():
            plan = self.load_plan()
            goals = tuple(goals)
            for goal in goals:
                if not plan.goals.get(goal, {}).get("blocked") or not plan.contains(self.goal, goal):
                    raise ProofError(f"goal is not directly blocked: {goal}")
                if self.targets.get(goal + "-refutation", {}).get("refutes") == goal:
                    raise ProofError("原命题已冻结，请继续否定检验或调整调用方的路线")
            revised = plan.resume_many(goals)
            if self.cancel and self.cancel():
                raise ProofError("proof execution cancelled")
            revised.save()
            return self._ready(revised.report(self.goal))

    def bind(self, goal, ref):
        """Reuse a registered declaration. The plan still checks all proof evidence."""
        if not isinstance(ref, str) or ref.count("#") != 1:
            raise ProofError("expected a workspace#node reference")
        with self._transaction(ref.partition("#")[0]):
            plan = self.load_plan()
            self._new_claim(goal, plan=plan)
            if goal in self.targets:
                raise ProofError("cannot replace a fixed target")
            revised = self._change(plan, goal, "bind", ref)
            if self._route_imports(revised, goal):
                self._save()
            return self._ready(revised.report(self.goal))

    def split(self, goal, via, children, *, extend=False):
        if goal in self.targets:
            current = self.route_info(goal)
            if bool(current["children"]) != extend or not isinstance(children, list) or not children:
                raise ProofError("已有子目标时才可追加，拆分和追加都需要非空子项")
            self.route(goal, via, current["children"] + children, steps=[], reason=via)
            return self.next()
        with self._locked():
            plan = self.load_plan()
            scope = self._new_claim(goal, allow_group=True, plan=plan)
            for child in children:
                if isinstance(child, str):
                    if "#" in child:
                        self._workspace(child.partition("#")[0])
                    elif child not in scope:
                        raise ProofError(f"outside current scope: {child}")
                elif isinstance(child, dict) and set(child) - {"id", "statement", "kind", "source"}:
                    raise ProofError("split one layer at a time, without pre-bound proofs")
            revised = self._change(
                plan, goal, "extend" if extend else "split", dict(via=via, children=children)
            )
            return self._ready(revised.report(self.goal))

    @staticmethod
    def _ancestors(plan, goal):
        parents, seen = list(plan.parents.get(goal, [])), set()
        for key in parents:
            if key not in seen:
                seen.add(key)
                yield key
                parents.extend(plan.parents.get(key, ()))

    def repeated_ancestors(self, plan, keys, *, fixed=()):
        """Only match identical pending generated claims, never logical equivalence."""
        signatures = {}

        def signature(key):
            t = self.targets.get(key)
            if (
                not t
                or key in fixed
                or key in plan.detached
                or key in plan.retired
                or plan.items[key].get("proof")
                or t.get("kind") == "definition"
                or t.get("modules")
                or t.get("refutes")
                or key + "-refutation" in self.targets
                or not _block_library(t)
            ):
                return None
            header = t["header"]
            command = _DECL.search(header)
            if not command or "«" in header or _masked(header) != header:
                return None  # Whitespace inside a literal can change the statement.
            # Ignore auto-imported premise files. Preserve external imports,
            # namespaces, opened scopes, variables, every binder and result.
            inputs = {
                "import " + module_name(self.targets[c]["file"])
                for c in plan.premises(key)
                if c in self.targets and self.targets[c].get("kind") != "definition"
            }
            lines = map(str.strip, header[: command.start()].splitlines())
            context = tuple(line for line in lines if line and line not in inputs)
            return t["workspace"], context, header[command.end() :].split()

        matches = {}
        for key in keys:
            claim = signature(key)
            if not claim:
                continue
            for parent in self._ancestors(plan, key):
                if parent not in signatures:
                    signatures[parent] = signature(parent)
                if claim == signatures[parent] and all(
                    generated_caller(self.targets[k]) for k in (key, parent)
                ):
                    matches[key] = parent
                    break
        return matches

    def _check_progress(self, plan, new):
        # Check upward from new claims and any predeclared direct inputs.
        # An existing repetition must not prevent a genuinely smaller split.
        candidates = set(new)
        for key in new:
            candidates.update(plan.premises(key))
        for key, parent in self.repeated_ancestors(plan, sorted(candidates)).items():
            if key in new or parent in new:
                raise ProofError(
                    f"{key} 与未完成的上级目标 {parent} 的 Lean 声明类型相同。"
                    "请直接证明原目标或拆分出更小的步骤，不能反向依赖上级。"
                )
        if not new:
            return
        stalled = {}
        for old, item in plan.goals.items():
            if not item.get("blocked") or item.get("proof") or old in plan.retired:
                continue
            check = old + "-refutation"
            negative = self.targets.get(check, {}).get("refutes") == old
            if negative and not plan.items.get(check, {}).get("blocked"):
                continue
            signature = _route_signature(self.targets.get(old))
            if signature:
                stalled[old] = signature, negative
        if not stalled:
            return
        for key in sorted(new):
            # Never restrict commissioned goals, checks or a new decomposition.
            if plan.items[key].get("children") or not any(
                plan.items[p].get("kind") != "group" for p in plan.parents.get(key, ())
            ):
                continue
            proposed = _route_signature(self.targets[key])
            if proposed:
                for old, (previous, negative) in stalled.items():
                    if old != key and _retries_blocked(previous, proposed, negative):
                        raise ProofError(
                            f"{key} 重复或加强了受阻的 {old}，没有引入新前提。"
                            + ("否定检验受阻不代表已证伪。" if negative else "")
                            + "请从原目标继续，或拆出更小的步骤。"
                            + str(plan.items[old]["blocked"])[:240]
                        )

    def route_info(self, goal, plan=None):
        """Return the active scope and its consumers, not retired branches."""
        plan = plan or Plan.load(self.plan)
        if goal not in plan.goals or goal in plan.detached:
            raise ProofError(f"目标不在当前路线中 {goal}")
        item = plan.goals[goal]
        history = item.get("routes", [])
        return dict(
            version=len(history) + 1,
            routes=history,
            via=item.get("via", ""),
            children=item.get("children", []),
            steps=item.get("steps", []),
            affected=list(self._ancestors(plan, goal)),
            descendants=[k for k, _, used in plan.walk(goal) if not used and k != goal],
        )

    def archived_targets(self, plan):
        """Published interfaces reachable through this run's old routes only."""
        if not plan.detached:
            return set()
        seen, todo = set(), [self.goal]
        while todo:
            key = todo.pop()
            if (
                key in seen
                or key not in plan.goals
                or key in plan.retired
                or self.targets.get(key, {}).get("refutes")
            ):
                continue
            seen.add(key)
            item = plan.goals[key]
            todo.extend(item.get("children", ()))
            for route in item.get("routes", ()):
                todo.extend(route["children"])
        return seen & plan.detached & self.targets.keys()

    def route_basis(self, plan, goal):
        """Pin the scope read by the Manager, without opening or caching proof files."""
        keys = [goal, *plan.items[goal].get("children", ())]
        view = [(k, plan.items[k], plan.states[k], self.targets.get(k)) for k in keys]
        return digest(json.dumps(view, sort_keys=True).encode())

    def _narrow_pending(self, plan, goal, removed, detached, names):
        """Retire only planning edges. All proof objects and their old routes must survive."""
        target = self.targets[goal]
        workspace = target["workspace"]
        if target.get("kind") == "definition" or target.get("modules") or target.get("core"):
            return False
        for key in removed | detached:
            item = plan.items[key]
            spec = self.targets.get(key)
            if (
                plan.states[key] != "done"
                or item.get("kind", "claim") not in ("claim", "leaf")
                or item.get("retired")
                or key + "-refutation" in self.targets
            ):
                return False
            ref = item.get("proof")
            if not ref or ref.partition("#")[0] != workspace:
                return False
            ws, node = plan._resolve(ref)
            if (
                node.kind not in ("theorem", "lemma")
                or not node.lean_decl_name
                or not node.lean_file
                or ws.states[node.id].direct is None
                or node.lean_decl_name.rsplit(".", 1)[-1] in names
            ):
                return False
            # Nested workspace references are not themselves direct edges.
            if key in removed or key in plan.goals:
                if (
                    not spec
                    or spec.get("refutes")
                    or spec.get("modules")
                    or spec.get("core")
                    or spec.get("kind") == "definition"
                    or spec["workspace"] != workspace
                    or ref != f"{workspace}#{key}"
                    or node.lean_decl_name != spec["decl"]
                    or node.lean_file != spec["file"]
                ):
                    return False
                source = inside(self._workspace(workspace), node.lean_file)
                header = spec["header"].rstrip() + "\n"
                with source.open(encoding="utf-8") as stream:
                    if stream.read(len(header)) != header:
                        return False
        return True

    def route(self, goal, via, children, *, steps, target=None, reason="", protected=(), _review=None):
        """Atomically publish one level of interfaces and the plan that consumes them."""
        if not isinstance(children, list) or not isinstance(reason, str):
            raise ProofError("路线需要完整子项列表和文本说明")
        workspace = self.targets.get(goal, {}).get("workspace") or self.workspaces[0]
        with self._locked():
            if read(self.root / META)["targets"] != self.targets:
                raise StaleCandidate("工程声明已变化，请重新读取目标")
            plan = Plan.load(self.plan)
            scope = {k for k, _, _ in plan.walk(self.goal)}
            item = plan.goals.get(goal, {})
            if goal not in scope or goal not in plan.goals or goal + "-refutation" in self.targets:
                raise ProofError("只能规划当前范围内未冻结的数学任务")
            opposite = self.targets.get(goal, {}).get("refutes")
            if opposite and (target is not None or not plan.items[opposite].get("blocked")):
                raise ProofError("否定检验仅能拆分辅助项，不能修改其声明")
            archived = self.archived_targets(plan)
            entries, declarations = [], {}
            if target is not None:
                declarations[goal] = target
            for child in children:
                if isinstance(child, str):
                    if "#" in child:
                        self._workspace(child.partition("#")[0])
                    elif (
                        (child not in scope and child not in archived)
                        or child in plan.retired
                        or self.targets.get(child, {}).get("refutes")
                    ):
                        raise ProofError(f"请复用当前有效范围内的目标 {child}")
                    elif plan.states.get(child) == "blocked" and child not in item.get("children", ()):
                        # The reusable list was captured before the model turn.
                        # A sibling may since have withdrawn its interface.
                        # Preserve existing edges, and allow pending premises.
                        raise ProofError(
                            f"{child} 已受阻，不能新增该依赖。请核对接口，选择其他路线或报告阻塞"
                        )
                    entries.append(child)
                    continue
                if (
                    not isinstance(child, dict)
                    or not isinstance(child.get("id"), str)
                    or child.get("kind") == "group"
                    or set(child) - {"id", "statement", "source", "kind", "target", "uses"}
                ):
                    raise ProofError("仅可规划一层子目标，不可预置证据或状态")
                child = dict(child)
                if child["id"] in archived:
                    raise ProofError(
                        f"旧路线已有目标 {child['id']}，请用 task.context(view=interfaces) 查看。"
                        "接口一致时只在 reuse 中填写原 ID，变更接口须使用新 ID 和声明名"
                    )
                if not child.get("source"):
                    child.pop("source", None)
                spec = child.pop("target", None)
                if spec is not None:
                    declarations[child["id"]] = spec
                entries.append(child)
            # A declaration can use a definition in its type or only in its
            # body. Infer the former only for explicitly listed siblings.
            # Body dependencies always require a specific ID. The regular
            # plan and verification gates check cycles and actual use.
            definitions = {
                key: spec
                for key, spec in self.targets.items()
                if key in scope
                and key not in plan.retired
                and spec.get("kind") == "definition"
                and not spec.get("refutes")
                and plan.states.get(key) != "blocked"
            }

            # A child can call a published lemma without making its parent
            # call it too. Check only the explicit IDs, never infer such edges.
            def published_claim(k, workspace):
                spec = self.targets.get(k)
                return (
                    spec
                    and k in scope
                    and k not in plan.retired
                    and not spec.get("refutes")
                    and spec.get("kind") != "definition"
                    and k + "-refutation" not in self.targets
                    and spec.get("workspace") == workspace
                    and plan.states.get(k) == "done"
                    and plan.items[k].get("proof") == f"{workspace}#{k}"
                )

            siblings = []
            for entry in entries:
                if isinstance(entry, str):
                    if entry in definitions and plan.states.get(entry) != "done":
                        siblings.append(entry)
                elif entry.get("kind") == "definition":
                    key = entry["id"]
                    spec = declarations.get(key)
                    if isinstance(spec, dict) and isinstance(spec.get("decl"), str):
                        definitions[key] = spec
                        siblings.append(key)
            for entry in entries:
                if isinstance(entry, str):
                    continue
                key = entry["id"]
                spec = declarations.get(key) or {}
                uses = entry.pop("uses", [])
                if (
                    not isinstance(uses, list)
                    or not isinstance(spec, dict)
                    or any(not isinstance(k, str) or k == key for k in uses)
                    or len(set(uses)) != len(uses)
                ):
                    raise ProofError(f"{key} 的 uses 须为其他目标的 ID 列表，不可重复")
                for ref in uses:
                    if ref in definitions and definitions[ref].get("workspace") == spec.get("workspace"):
                        continue
                    if entry.get("kind", "claim") == "claim" and published_claim(ref, spec.get("workspace")):
                        continue
                    raise ProofError(
                        f"{key} 的 uses 仅允许同一工作区的定义，命题还可用已核验定理。请检查 {ref}"
                    )
                if siblings and isinstance(spec.get("header"), str):
                    refs = signature_refs(spec["header"])
                    uses = uses + [
                        k
                        for k in siblings
                        if k != key
                        and k not in uses
                        and definitions[k].get("workspace") == spec.get("workspace")
                        and definitions[k]["decl"] in refs
                    ]
                if uses:
                    entry.update(
                        children=uses,
                        via="复用已核验定理" if any(k not in definitions for k in uses) else "使用共享定义",
                    )
            try:
                revised = plan.change(
                    goal, "route", dict(via=via, children=entries, steps=steps, reason=reason)
                )
            except ValueError as exc:
                raise ProofError(str(exc)) from exc
            revised, _ = self._reconnect_refutations(revised, scope)
            info = self.route_info(goal, revised)
            removed = [k for k in item.get("children", []) if k not in info["children"]]
            current = {k for k, _, _ in revised.walk(self.goal)}
            detached = scope - current
            # Reattaching an interface also restores its current subtree. Check
            # every returning node, including shared children. Plan.change has
            # already checked the complete graph for cycles and duplicate IDs.
            restored = []
            for k in sorted((current - scope) & plan.items.keys()):
                if "#" in k:
                    self._workspace(k.partition("#")[0])
                    continue
                if (
                    k not in archived
                    or k + "-refutation" in self.targets
                    or plan.states[k] == "blocked"
                    or ("proof" in plan.items[k] and plan.states[k] != "done")
                ):
                    raise ProofError(f"旧目标 {k} 超出范围、受阻或证据无效，无法复用。请改用新 ID 和声明名")
                if "proof" not in plan.items[k]:
                    check_signature(self.targets[k])
                    self._validate(k, self.targets[k], plan=revised)
                restored.append(k)
            busy = detached.intersection(protected)
            if busy:
                raise RouteBusy(busy, item)
            # Replanning an unbound caller may drop an unsuitable shared
            # premise. Its proof must stay reachable, and the caller's frozen
            # type must not name it. Never detach evidence to make a plan pass.
            caller = self.targets.get(goal, target)
            header = caller.get("header") if isinstance(caller, dict) else None
            refs = signature_refs(header) if isinstance(header, str) else set()
            # A short theorem name can also be in scope via open or namespace.
            # Ignore generated import rows: they are not uses in the caller type.
            names = set()
            if (
                removed
                and header
                and (plan.states[goal] == "waiting" or re.search(r"(?m)^\s*(?:namespace|open)\s+", header))
            ):
                for line in _masked(header).splitlines():
                    if not line.lstrip().startswith("import "):
                        names.update(re.findall(r"[\w']+", line))

            # The plan may omit real edges (e.g. a helper introduced in
            # another branch). A verified active consumer still preserves
            # that evidence even when the redundant planning edge goes.
            def still_used(key):
                ref = plan.items[key].get("proof")
                if not ref or plan.states[key] != "done" or not reason.strip():
                    return False
                workspace, _, node = ref.partition("#")
                evidence = plan.projects.get(workspace)
                if not evidence or plan.items[key].get("children"):
                    return False
                for other in current & scope:
                    source = plan.items[other].get("proof", "")
                    if plan.states[other] == "done" and source.startswith(workspace + "#"):
                        caller = source.partition("#")[2]
                        if caller != node and node in evidence.closure(caller, actual=True):
                            return True
                return False

            # An unbound caller can narrow a completed split. No replacement
            # interfaces or new proof are published by this edit. The existing
            # route journal keeps each binding, and submit checks actual calls.
            narrowing = (
                removed
                and not declarations
                and not item.get("proof")
                and not opposite
                and header
                and reason.strip()
                and set(info["children"]) < set(item["children"])
                and any(self.targets.get(k, {}).get("kind") != "definition" for k in info["children"])
                and all(
                    plan.states[k] == "done"
                    and k in self.targets
                    and plan.items[k].get("proof") == f"{workspace}#{k}"
                    for k in item["children"]
                )
            )
            required = [
                k
                for k in removed
                if (plan.items[k].get("proof") or plan.states[k] == "done")
                and (
                    (
                        k in detached
                        and not (narrowing and self.targets[k].get("kind") != "definition")
                        and not still_used(k)
                    )
                    or k not in self.targets
                    or plan.states[k] != "done"
                    or self.targets[k]["decl"] in refs
                    or self.targets[k]["decl"].rsplit(".", 1)[-1] in names
                )
            ]
            removed_keys = set(removed)
            # Early composition is still available on a partial split. Only a
            # Manager who read this version may remove verified claims from it.
            mixed = (
                required
                and _review
                and plan.states[goal] == "waiting"
                and not declarations
                and not opposite
                and not item.get("proof")
                and goal in self.targets
                and header
                and reason.strip()
                and info["children"] == [k for k in item["children"] if k not in removed_keys]
                and all(
                    k in self.targets and plan.states[k] in ("done", "waiting", "prove", "compose", "split")
                    for k in info["children"]
                )
                and all(revised.states.get(k) == "done" for k in removed_keys | detached)
                and self._narrow_pending(plan, goal, removed_keys, detached, names)
            )
            if _review:
                # Check contract and read-version against this locked plan.
                _review(plan, removed_keys, detached if mixed else None)
            if required and not mixed:
                # Explain a visible mismatch only after the original rejection.
                # Do not try a sorted proposal or predict the other checks.
                if (
                    _review
                    and plan.states[goal] == "waiting"
                    and not declarations
                    and not opposite
                    and not item.get("proof")
                    and header
                    and set(info["children"]) < set(item["children"])
                    and all(plan.states[k] == "done" for k in removed_keys)
                    and info["children"] != [k for k in item["children"] if k not in removed_keys]
                ):
                    raise ProofError(
                        "保留项的相对顺序已改变。请用 task.context 传本层 task、省略 view，核对 task.children。"
                        "只删已证边须按原顺序保留其余项，未结项必须全留。"
                        "Manager 的 route 用 reuse，children 留空。直接调用 plan.route 用 children。"
                        "仍须核对其余条件，不满足时须保留已绑定或通过的直接依赖。"
                    )
                raise ProofError("改换路线须保留已绑定或通过的直接依赖 " + "、".join(required))
            for k in removed:
                check = k if self.targets.get(k, {}).get("refutes") else k + "-refutation"
                if self.targets.get(check, {}).get("refutes") and plan.items[check].get("proof"):
                    raise ProofError("已有否定证明，须通过已证伪路线处理")
            # Until now only the proposed plan has changed in memory. Start
            # the rollback journal at the first mutation under the same lock.
            with self._changes(workspace):
                new = declarations.keys() - self.targets.keys()
                for key, spec in declarations.items():
                    if not isinstance(spec, dict) or set(spec) - {
                        "workspace",
                        "file",
                        "decl",
                        "header",
                        "kind",
                    }:
                        raise ProofError("路线只接受未填写证明的声明接口")
                    parsed = dynamic_target(spec)
                    if key in self.targets:
                        if any(parsed.get(k) != self.targets[key].get(k) for k in spec):
                            raise ProofError(f"不能修改已固定的接口 {key}，请省略该声明")
                        continue
                    check_signature(parsed)
                    self._validate(key, parsed, plan=revised)
                    self.targets[key] = parsed
                self._normalize_interfaces(revised, new)
                self._route_imports(revised, goal, *restored, *declarations)
                self._check_progress(revised, new)
                self._check_blocks([*declarations, *(k for k in restored if "proof" not in plan.items[k])])
                revised.save()
                self._save()
            return dict(info, removed=removed, detached=sorted(detached), restored=restored)

    def _validate(self, goal, target, *, replacing=(), plan=None):
        if not isinstance(target, dict):
            raise ProofError("expected a target object")
        for key in ("workspace", "file", "decl", "header", "check"):
            if not isinstance(target.get(key), str) or not target[key].strip():
                raise ProofError(f"missing target.{key}")
        if self.environment and target["workspace"] != self.environment:
            raise ProofError(f"本地依赖只读，请在 {self.environment} 中创建新模块")
        goals = plan.goals if plan is not None else read(self.plan)["goals"]
        if goal not in goals:
            raise ProofError(f"unknown goal: {goal}")
        if (goals[goal].get("kind") == "definition") != (target.get("kind") == "definition"):
            raise ProofError("定义任务需要 def，命题任务需要 theorem 或 lemma")
        modules = target.get("build", [])
        if not isinstance(modules, list) or any(
            not isinstance(m, str) or not MODULE.fullmatch(m) for m in modules
        ):
            raise ProofError("build must list Lean module names")
        if not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", target["file"]) or not MODULE.fullmatch(
            module_name(target["file"])
        ):
            raise ProofError("expected a Lean module path")
        reserved = set()
        for key, other in self.targets.items():
            if key != goal and key not in replacing and other["workspace"] == target["workspace"]:
                reserved.update(reservations(other))
        for part in _parts(target):
            dest = inside(self._workspace(target["workspace"]), part["file"])
            if self.environment and any(
                dest.is_relative_to(self._workspace(w)) for w in self.workspaces if w != self.environment
            ):
                raise ProofError("不得在嵌套的本地依赖中创建声明")
            if dest.exists() or names_for(part) & reserved:
                raise ProofError(f"{goal} 的声明 {part['decl']} 或文件 {dest.name} 已占用，请核对接口或改名")
        if not MODULE.fullmatch(target["decl"]) or not target["header"].rstrip().endswith(":= by"):
            raise ProofError("expected a qualified declaration and header ending in := by")
        if not isinstance(target.get("suffix", ""), str):
            raise ProofError("invalid target footer")
        for key in ("header", "check", "suffix"):
            reject_commands(target.get(key, ""))
        example = target["check"].partition("example ")[2]
        if not re.search(r"(?<![\w.'])" + re.escape(target["decl"]) + r"(?![\w.'])", example):
            raise ProofError("include a downstream example invoking the declaration")

    def declare(self, goal, target):
        target = dynamic_target(target)
        check_signature(target)
        with self._transaction(target["workspace"]):
            self._new_claim(goal, early=True)
            if goal in self.targets:
                raise ProofError(f"target is already fixed or outside scope: {goal}")
            self._validate(goal, target)
            self.targets[goal] = dict(target)
            plan = Plan.load(self.plan)
            self._normalize_interfaces(plan, {goal})
            self._route_imports(plan, goal)
            self._check_progress(plan, {goal})
            self._check_blocks([goal])
            self._save()

    def _normalize_interfaces(self, plan, keys, *, persist=False):
        """Align generated blocks with an unambiguous Lake root, including their callers."""
        if not keys:
            return {}
        workspaces = {self.targets[k]["workspace"] for k in keys}
        libraries = {w: lake_libraries(self._workspace(w)) for w in workspaces}
        # Only Tenon's own file/caller pair may move. Track the exact old
        # module as well as its canonical spelling for dependent imports.
        paths, known = {}, {}
        for k, t in self.targets.items():
            workspace = t["workspace"]
            roots = libraries.get(workspace)
            if not roots or not (library := _block_library(t)):
                continue
            module = module_name(t["file"])
            if library not in roots:
                if k not in keys or not generated_caller(t):
                    continue
                if len(roots) != 1:
                    if persist:
                        continue  # No unambiguous repair for an old checkpoint.
                    raise ProofError(f"{k} 的 library 应选择当前工程的 Lean 库 " + "、".join(roots))
                if persist and inside(self._workspace(workspace), t["file"]).exists():
                    continue
                paths[k] = block_file(roots[0], t["decl"])
                known[workspace, module.casefold()] = module_name(paths[k])
                module = module_name(paths[k])
            if len(roots) == 1:
                known[workspace, module.casefold()] = module

        if persist and paths:
            # Moving a child must not strand a frozen or hand-written caller.
            moved = {(self.targets[k]["workspace"], module_name(self.targets[k]["file"])): k for k in paths}
            for key, t in self.targets.items():
                imports = module_imports(t["header"]) | module_imports(t["check"])
                used = [name for name in imports if (t["workspace"], name) in moved]
                if used and (key not in keys or not generated_caller(t)):
                    for name in used:
                        paths.pop(moved.pop((t["workspace"], name)))
                        known.pop((t["workspace"], name.casefold()), None)

        updates, report, basic = {}, {}, {}
        for key in sorted(keys):
            target = self.targets[key]
            workspace = target["workspace"]
            imported = module_imports(target["header"])
            aliases = {
                name: canonical
                for name in imported | module_imports(target["check"])
                if (canonical := known.get((workspace, name.casefold()))) and name != canonical
            }
            if aliases and not generated_caller(target):
                continue
            updated = target
            if aliases or key in paths:
                updated = dict(
                    target,
                    file=paths.get(key, target["file"]),
                    header=rename_imports(target["header"], aliases),
                    check=rename_imports(target["check"], aliases),
                )
            # A manager can propose the umbrella import even when the selected
            # preset contains only local modules. Never change a custom caller.
            if any(m.partition(".")[0] == "Mathlib" for m in imported) and _block_library(updated):
                root = self._workspace(workspace)
                if workspace not in basic:
                    basic[workspace] = _basic_workspace(root)
                if (
                    basic[workspace]
                    and not updated.get("modules")
                    and not updated.get("refutes")
                    and not (root / updated["file"]).exists()
                    and generated_caller(updated)
                ):
                    arithmetic = basic_arithmetic_target(updated)
                    if arithmetic is None:
                        if persist:
                            continue
                        raise ProofError(
                            "当前工程未配置 Mathlib，请核对所需导入和声明类型，或选择含依赖的预设"
                        )
                    updated = arithmetic
            scoped = with_notation_scopes(updated)
            if scoped != target:
                self._validate(key, scoped, plan=plan)
                updates[key] = scoped
                report[key] = sorted(set(aliases.values()))
                if "Mathlib" in imported and "Mathlib" not in module_imports(scoped["header"]):
                    report[key].append("removed import Mathlib")
                if scoped != updated:
                    report[key].append("declaration environment")
        if updates:
            # New declarations are already in a transaction. At restart journal
            # the metadata only if it actually needs a change.
            with self._changes(next(iter(updates.values()))["workspace"]) if persist else nullcontext():
                self.targets.update(updates)
                if persist:
                    self._check_blocks(updates)
                    self._save()
        return report

    def repair_interfaces(self, *, fixed=()):
        """Repair a checkpoint before dispatch. No published or frozen target is mutable."""
        if not self.targets:
            return {}
        with self._locked():
            if read(self.root / META)["targets"] != self.targets:
                raise StaleCandidate("工程声明已变化，请重新读取目标")
            plan = self.load_plan()
            keys = {
                k
                for k, t in self.targets.items()
                if k in plan.items
                and k not in fixed
                and k not in plan.detached
                and k not in plan.retired
                and not plan.items[k].get("proof")
                and not t.get("refutes")
                and k + "-refutation" not in self.targets
                and not t.get("modules")
                and not t.get("core")
            }
            return self._normalize_interfaces(plan, keys, persist=True)

    def _check_blocks(self, keys):
        """Reject mistyped generated module paths, not undeclared external packages."""
        known = {module_name(t["file"]) for t in self.targets.values()}
        for key in keys:
            target = self.targets[key]
            library = module_name(target["file"]).partition(".")[0]
            for module in sorted(module_imports(target["header"]) - known):
                if not re.fullmatch(re.escape(library) + r"\.Block[0-9a-f]{12,20}", module):
                    continue
                path = module.replace(".", "/") + ".lean"
                if not any(inside(self._workspace(w), path).is_file() for w in self.workspaces):
                    raise ProofError(f"{key} 导入的模块 {module} 未登记且缺少源文件，请核对模块路径")

    def local_interface_hint(self, goal, diagnostic):
        """Offer an exact local source match for Lean's error. Do not import it."""
        target = self.targets.get(goal)
        if not target:
            return ""
        root = self._workspace(target["workspace"])
        library = module_name(target["file"]).partition(".")[0]
        for name in re.findall(r"(?i:unknown (?:identifier|constant)) `([\w.']+)`", diagnostic):
            name = name.removeprefix("_root_.")
            if not MODULE.fullmatch(name):
                continue
            path = block_file(library, name)
            with suppress(OSError, UnicodeError, ProofError):
                source = inside(root, path).read_text(encoding="utf-8")
                if source_header(source, name):
                    return f"本地 {path} 含同名声明 {name}，请核对语义、登记及实际导入后再试。"
        return ""

    def release_reservations(self, targets):
        """Withdraw only unpublished signatures. The plan and goal IDs survive."""
        if not targets:
            return
        with self._locked():
            stored = read(self.root / META)["targets"]
            for key, target in targets.items():
                self._new_claim(key)
                if stored.get(key) != target or self.targets.get(key) != target:
                    raise ProofError("待消解的声明已经改变")
                self._validate(key, target)
            original = self.targets
            self.targets = {k: t for k, t in original.items() if k not in targets}
            try:
                self._save()
            except BaseException:
                self.targets = original
                raise

    def refute(self, goal, reason, *, _protected=None):
        """Open a *sibling* check. A refuted goal never becomes a proved goal."""
        target = self.targets.get(goal)
        if not target or target.get("refutes") or target.get("modules"):
            raise ProofError("需要先固定原命题，不能对反例任务重复取否定")
        extra = goal + "-refutation"
        with self._transaction(target["workspace"]):
            if read(self.root / META)["targets"] != self.targets:
                raise StaleCandidate("工程声明已变化，请重新读取目标")
            if self.targets.get(extra, {}).get("refutes") == goal:
                raise ProofError("已有配对的否定检验，不能重复建立。配对本身不代表已证伪。")
            plan = self.load_plan()
            scope = self._new_claim(goal, plan=plan, refuting=True)
            claim = scope[goal]
            parent = next((k for k, item in scope.items() if goal in item.get("children", [])), None)
            original = parent
            if parent and scope[parent].get("blocked") and _protected is not None:
                parent = _open_check_host(scope, self.goal, goal, self.targets, _protected) or original
            if not parent or extra in plan.items or extra in self.targets:
                raise ProofError("需要可承载独立检验的父项和未使用的检验标识")
            # A closed set of premises is background, never an assumption of
            # the negation. Preserve all edges and the original declaration.
            if claim.get("children") and (
                plan.states[goal] != "compose"
                or any(plan.states[k] != "done" for k in plan.premises(goal))
            ):
                raise ProofError("仍有未核验前提，不能冻结原分支")
            if scope[parent].get("blocked"):
                raise ProofError("承载同级检验的直接父项已挂起，不能扩展。单独开放子项不会解除父项挂起。")
            changed = self._route_imports(plan, goal)
            if claim.get("children") and self.targets[goal] != target:
                raise ProofError("原命题的导入已变化，须重新核对接口")
            if parent != original and changed:
                raise ProofError("共享检验需要同时更新原声明的导入，已取消本次变更")
            check = dict(negative_target(self.targets[goal]), refutes=goal)
            child = dict(
                id=extra,
                statement="原命题的否定 · " + claim["statement"],
                kind="leaf",
                source=claim.get("source") or goal,
            )
            extended = self._change(
                plan, parent, "extend", dict(via=scope[parent]["via"], children=[child])
            )
            self._change(extended, goal, "block", f"另立否定检验 {extra}。{reason}")
            self._validate(extra, check)
            self.targets[extra] = check
            self._save()
        return self.next()

    def _reconnect_refutations(self, plan, before=None):
        """Keep one check alive while its original still has a consumer.

        A check is a scheduling sibling. When the branch that hosted it is
        retired, transfer it before computing detached jobs or invalidations.
        Recovery also handles old plans saved without that transfer.
        """
        repairs = {}
        for key, target in self.targets.items():
            goal = target.get("refutes")
            if (
                not goal
                or key not in plan.detached
                or key in plan.retired
                or (before is not None and key not in before)
                or not plan.contains(self.goal, goal)
                or not plan.items[goal].get("blocked")
                or not plan.parents[goal]
            ):
                continue
            if key != goal + "-refutation" or self._negative(plan, key) != target:
                raise ProofError(f"未能确认原否定检验的接口 {key}")
            parent = next(
                (
                    k
                    for k in plan.parents[goal]
                    if plan.contains(self.goal, k) and not plan.items[k].get("blocked")
                ),
                None,
            )
            if parent:
                plan = plan.change(parent, "extend", dict(via=plan.items[parent]["via"], children=[key]))
                repairs[key] = parent
        return plan, repairs

    def reconnect_refutations(self):
        """Idempotent repair of orphaned checks in a saved checkpoint."""
        if not any(t.get("refutes") for t in self.targets.values()):
            return {}
        with self._locked():
            plan, repairs = self._reconnect_refutations(self.load_plan())
            if repairs:
                plan.save()
            return repairs

    def _negative(self, plan, key, original=None):
        goal = self.targets[key]["refutes"]
        check = negative_check(
            original or self.targets[goal], (self.targets.get(k) for k in plan.premises(key))
        )
        return dict(check, refutes=goal)

    def refutations(self, plan=None):
        """Require the exact frozen negation and current kernel evidence."""
        plan = plan or Plan.load(self.plan)
        result = {}
        for key, check in self.targets.items():
            goal = check.get("refutes")
            if (
                goal not in self.targets
                or key != goal + "-refutation"
                or not plan.goals.get(goal, {}).get("blocked")
                or plan.states.get(key) != "done"
                or plan.goals[key].get("proof") != f"{check['workspace']}#{key}"
            ):
                continue
            try:
                expected = self._negative(plan, key)
                _, node = plan._resolve(plan.goals[key]["proof"])
                source = inside(self._workspace(check["workspace"]), check["file"])
                if (
                    check == expected
                    and node.lean_file == check["file"]
                    and node.lean_decl_name == check["decl"]
                    and source.read_text(encoding="utf-8").startswith(check["header"].rstrip() + "\n")
                ):
                    result[goal] = key
            except (ProofError, OSError, ValueError):
                continue
        return result

    def _definition_inputs(self, key):
        """A sibling may use a shared definition in its *type*, even though
        neither declaration is a proof premise of the other."""
        target = self.targets[key]
        refs = signature_refs(target["header"])
        imports = module_imports(target["header"])
        return {
            k: module_name(t["file"])
            for k, t in self.targets.items()
            if t.get("kind") == "definition"
            and k != key
            and t["workspace"] == target["workspace"]
            and (t["decl"] in refs or module_name(t["file"]) in imports)
        }

    def repair_imports(self, goal):
        """Upgrade an unpublished interface from before the import preflight.
        Only add project definition imports. Both halves change atomically.
        A change of draft_base invalidates any check of the old draft."""
        key = self.targets[goal].get("refutes", goal)
        target = self.targets[key]
        refs = self._definition_inputs(key)
        if not refs or set(refs.values()) <= module_imports(target["header"]):
            return []
        with self._transaction(target["workspace"]):
            if read(self.root / META)["targets"] != self.targets:
                raise StaleCandidate("工程声明已变化，请重新读取目标")
            plan = Plan.load(self.plan)
            extra = key + "-refutation"
            if any(plan.items.get(k, {}).get("proof") for k in (key, extra)):
                return []
            missing = {
                name
                for k, name in refs.items()
                if plan.states.get(k) == "done" and k not in plan.detached and k not in plan.retired
            } - module_imports(target["header"])
            if not missing:
                return []
            updated = dict(target, header=with_imports(target["header"], missing))
            self._validate(key, updated, plan=plan)
            if extra in self.targets:
                if self.targets[extra] != self._negative(plan, extra):
                    raise ProofError("否定声明与原命题不一致，无法自动补充导入")
                check = self._negative(plan, extra, updated)
                self._validate(extra, check, plan=plan)
                self.targets[extra] = check
            self.targets[key] = updated
            self._save()
            return sorted(missing)

    def _route_imports(self, plan, *changed_goals):
        """Keep the parent signature and caller. Only module inputs may change."""
        changed_goals = set(changed_goals)
        pending = {}
        changed = False
        for key, _, reused in plan.walk(self.goal):
            item = plan.items[key]
            if reused or key not in self.targets or item.get("proof") or key + "-refutation" in self.targets:
                continue
            inputs = list(plan.premises(key))
            if key not in changed_goals and changed_goals.isdisjoint(inputs):
                continue
            if self.targets[key].get("refutes"):
                updated = self._negative(plan, key)
                if self.targets[key] != updated:
                    self._validate(key, updated, plan=plan)
                    self.targets[key] = updated
                    changed = True
                continue
            history = item.get("retired", {})
            prior = {k for route in item.get("routes", ()) for k in route["children"]}
            obsolete = {
                module_name(self.targets[k]["file"])
                for k in (*history, *history.values(), *prior)
                if k in self.targets
            }
            needed = set()
            for k in inputs:
                if k in self.targets:
                    if not self.targets[k].get("refutes"):
                        needed.add(module_name(self.targets[k]["file"]))
                elif plan.items[k].get("proof"):
                    _, node = plan._resolve(plan.items[k]["proof"])
                    if node.lean_file:
                        needed.add(module_name(node.lean_file))
            if key in changed_goals:
                for dep, name in self._definition_inputs(key).items():
                    if dep in plan.detached or dep in plan.retired:
                        continue
                    if (
                        plan.states[dep] != "done"
                        and dep not in inputs
                        and not any(k == dep for k, _, _ in plan.walk(key))
                    ):
                        raise ProofError(
                            f"{key} 声明引用尚未完成的定义 {dep}，请先完成定义或将其列为直接依赖"
                        )
                    needed.add(name)
            target = self.targets[key]
            workspace = target["workspace"]
            if workspace not in pending:
                pending[workspace] = _pending_claims(self.targets, plan.items, workspace)
            claims = pending[workspace]
            imports = module_imports(target["header"])
            refs = signature_refs(target["header"])
            for module in (imports & claims.keys()) - needed:
                if claims[module] in refs:
                    raise ProofError(f"{key} 的类型引用未完成的命题 {claims[module]}，请登记依赖并等待核验")
                obsolete.add(module)
            obsolete -= needed

            def clean(text):
                return "".join(
                    line for line in text.splitlines(keepends=True) if not module_imports(line) & obsolete
                )

            header = clean(target["header"])
            updated = dict(target, header=with_imports(header, needed), check=clean(target["check"]))
            if updated != target:
                self._validate(key, updated, plan=plan)
                self.targets[key] = updated
                changed = True
        return changed

    def replan(self, goal, via, children):
        """Retire only proved-false direct premises. Never edit the delivery inventory."""
        if not isinstance(via, str) or not via.strip() or not isinstance(children, list):
            raise ProofError("改换路线需要说明理由和替代子项列表")
        workspace = self.targets.get(goal, {}).get("workspace") or self.workspaces[0]
        with self._transaction(workspace):
            plan = Plan.load(self.plan)
            scope = {k for k, _, _ in plan.walk(self.goal)}
            item = plan.goals.get(goal, {})
            if (
                goal not in scope
                or item.get("kind") == "group"
                or item.get("proof")
                or item.get("blocked")
                or not item.get("children")
            ):
                raise ProofError("只可改换未证数学命题的推导路线")
            refuted = self.refutations(plan)
            rejected = {k: v for k, v in refuted.items() if k in item["children"]}
            if not rejected:
                raise ProofError("没有经正式核验反驳的直接子项")
            remove = set(rejected) | set(rejected.values())
            for entry in children:
                if isinstance(entry, str):
                    if "#" in entry:
                        self._workspace(entry.partition("#")[0])
                    elif entry not in scope or entry in refuted or entry in refuted.values():
                        raise ProofError("替代子项须在当前有效范围内")
                elif not isinstance(entry, dict) or set(entry) - {"id", "statement", "source", "kind"}:
                    raise ProofError("替代子项不能预置证明、依赖或状态")
            try:
                kept = [k for k in item["children"] if k not in remove]
                kept.extend(entry for entry in children if entry not in item["children"])
                plan = plan.change(
                    goal,
                    "route",
                    dict(via=via, children=kept, steps=[], reason="正式核验反驳 " + "、".join(rejected)),
                )
                item = plan.goals[goal]
                item["retired"] = {**item.get("retired", {}), **rejected}
                plan = Plan(self.plan, plan.data)
                plan, _ = self._reconnect_refutations(plan, scope)
            except ValueError as exc:
                raise ProofError(str(exc)) from exc
            plan.save()
            if self._route_imports(plan, goal):
                self._save()
            return self.next()

    def base(self, goal, target=None, *, original=None):
        """Bind a draft to its declaration, plan inputs, Lake environment and local import graph."""
        return self._input_base(goal, read(self.plan)["goals"], target, original)

    def attempted_base(self, goal):
        """Historical evidence only. Ignore solely this task's subsequent wait."""
        goals = read(self.plan)["goals"]
        goals[goal].pop("blocked", None)
        return self._input_base(goal, goals, None, None)

    def _base_reader(self):
        roots = {}

        def load(name, file):
            if name not in roots:
                roots[name] = self._workspace(name)
            path = inside(roots[name], file)
            return path.read_bytes() if path.is_file() else None

        return load

    def _input_base(self, goal, goals, target, original):
        if goal not in self.targets:
            raise ProofError(f"no target for {goal}")
        original = original or self.targets[goal]
        return draft_base(goal, goals, original, target or original, self._base_reader())

    def batch_bases(self, keys, *, targets=None):
        """Share reads only within this writer-held or private snapshot.

        Each candidate keeps its own closure and source list. Never carry a
        hit across a gate release, a build, a publication or a later call.
        """
        keys = list(keys)
        if not keys:
            return {}
        goals = read(self.plan)["goals"]
        load = self._base_reader()
        shared, bases = {}, {}
        for key in keys:
            if key not in self.targets:
                raise ProofError(f"no target for {key}")
            original = self.targets[key]
            target = targets[key] if targets is not None else original
            bases[key] = draft_base(key, goals, original, target, load, shared=shared)
        return bases

    def editor_base(self, goal, target):
        """Optional guard for header probes on the package-free Main template."""

        ws = target["workspace"]
        root = self._workspace(ws)

        def load(name, file):
            if name != ws:
                raise ValueError("another workspace")
            path = inside(root, file)
            data = path.read_bytes() if path.is_file() else None
            if file not in LAKE_FILES:
                if data is None:
                    if file != "Init.lean":
                        raise ValueError("unresolved import")
                else:
                    simple_imports(data.decode("utf8"))
            return data

        try:
            if not _basic_workspace(root) or target.get("modules") or target.get("core"):
                return None
            simple_imports(target["header"])
            return draft_base(goal, read(self.plan)["goals"], self.targets[goal], target, load)
        except (KeyError, ValueError, OSError, ProofError, TypeError, AttributeError):
            return None

    def checked_modules(self, workspace, requested=(), *, plan=None):
        """Use the same live evidence for suggestions and explicit imports."""
        plan = plan or self.load_plan()
        ws = plan.projects.get(workspace)
        current = {}
        if ws:
            # A binding alone does not certify a helper or its source file.
            registered = {(n.lean_decl_name, n.lean_file): n.id for n in ws.nodes.values()}
            for key, target in self.targets.items():
                if (
                    target["workspace"] != workspace
                    or plan.states.get(key) != "done"
                    or plan.goals[key].get("proof") != f"{workspace}#{key}"
                ):
                    continue
                for part in outputs(target):
                    name = part["decl"]
                    node = registered.get((name, part["file"]))
                    if not node or (node != key and node not in ws.closure(key, actual=True)):
                        continue
                    current[name] = {k: part[k] for k in ("file", "decl", "header")}
        missing = set(requested) - current.keys()
        if missing:
            current.update(self._historical_modules(workspace, missing, plan=plan))
        return current

    def _historical_modules(self, workspace, names, *, hints=False, plan=None):
        """A revision may retain verified modules outside the new goal list.

        Resolve only requested names. Never promote a file or a stale ledger
        entry to a proof. The normal submit gate still checks actual use.
        """
        root = self._workspace(workspace)
        index = inside(root, ".tenon/nodes.json")
        if not index.is_file():
            return {}
        reserved = {part["decl"] for t in self.targets.values() for part in outputs(t)}

        def wanted(name):
            return (
                name
                and name not in reserved
                and (name in names or (hints and name.rsplit(".", 1)[-1] in names))
            )

        if not any(wanted(n.get("lean_decl_name")) for n in read(index)):
            return {}
        ws = (plan and plan.projects.get(workspace)) or WorkspaceEvidence(root)
        result = {}
        for key, node in ws.nodes.items():
            name, file = node.lean_decl_name, node.lean_file
            if (
                not wanted(name)
                or key in self.targets
                or key.startswith("core:")
                or not file
                or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", file)
                or ws.readiness(key, reviewed=bool(plan and plan.validation == "reviewed"))[0] != "done"
            ):
                continue
            source = inside(root, file).read_text(encoding="utf-8")
            header = source_header(source, name)
            if header:
                result[name] = dict(decl=name, file=file, header=header)
                if hints:
                    result[name]["ref"] = f"{workspace}#{key}"
        return result

    def extended(self, goal, modules=(), reuse=(), *, plan=None):
        if goal not in self.targets:
            raise ProofError(f"no target for {goal}")
        original = self.targets[goal]
        if len(reuse) > 8 or not all(isinstance(name, str) for name in reuse):
            raise ProofError("只能复用已合入本工作区的声明")
        available = self.checked_modules(original["workspace"], reuse, plan=plan) if reuse else {}
        if missing := [name for name in reuse if name not in available]:
            raise UnavailableReuse(missing)
        return extend_target(original, list(modules), [available[name] for name in reuse])

    def candidate(self, goal, proof="", parts=None, *, required=False):
        """Render the candidate without writing into the official workspace."""
        self._new_claim(goal)
        if goal not in self.targets:
            raise ProofError(f"no target for {goal}")
        target = self.targets[goal]
        self._validate(goal, target)
        return render(target, proof, parts, required=required)

    def draft_text(self, goal, proof="", parts=None):
        files = self.candidate(goal, proof, parts)
        return preview(self.targets[goal], files)

    def block_hints(self, available, context, diagnostic, instruction):
        """Suggest only named, checked interfaces. Other lookups use project search."""
        task = context["task"]
        mentioned = set(
            re.findall(
                r"[\w']+(?:\.[\w']+)*",
                " ".join(
                    (
                        diagnostic,
                        instruction,
                        task.get("statement", ""),
                        task.get("via", ""),
                        *task.get("steps", []),
                    )
                ),
            )
        )
        workspace = context.get("target", {}).get("workspace")
        if workspace and (self.root.parent / "revisions").is_dir():
            available = available | self._historical_modules(workspace, mentioned, hints=True)
        supplied = set(context.get("interfaces", {}).values())
        hints = []
        for name, item in available.items():
            if (name in mentioned or name.split(".")[-1] in mentioned) and item["header"] not in supplied:
                # Never pass a truncated Lean signature off as the actual type.
                hint = dict(decl=name)
                if len(item["header"]) <= 500:
                    hint["header"] = item["header"]
                hints.append(hint)
                if len(hints) == 8:
                    break
        return hints

    def context(self, goal, *, list_files=True, plan=None):
        plan, report = self.frontier(plan)
        task = next((t for t in report["ready"] + report["blocked"] if t["id"] == goal), None)
        if task is None:
            info = plan.view(self.goal)["goals"].get(goal)
            if info is None:
                raise ProofError(f"outside current scope: {goal}")
            task = dict(info, id=goal, action=info["state"])
        task["kind"] = plan.goals.get(goal, {}).get("kind", "claim")
        target = self.targets.get(goal, {})
        # Omit the acceptance probe, local paths to caches and all old proof bodies.
        public = {
            k: target[k]
            for k in (
                "workspace",
                "file",
                "decl",
                "header",
                "suffix",
                "context",
                "modules",
                "refutes",
                "kind",
            )
            if k in target
        }
        existing = task.get("proof") or task.get("action") in (
            "verify",
            "review",
            "repair",
            "connect",
            "mismatch",
        )
        if existing:
            public = {}
        inputs = {}
        for child in dict.fromkeys([*task.get("children", []), *task.get("premises", [])]):
            if child in self.targets:
                inputs[child] = self.targets[child]["header"]
        for item in task.get("inputs", []):
            if "proof" not in item:
                continue
            workspace, _, key = item["proof"].partition("#")
            if key in inputs or not item.get("file") or not item.get("decl"):
                continue
            source = inside(self._workspace(workspace), item["file"])
            if source.is_file():
                signature = source_header(source.read_text(encoding="utf-8"), item["decl"])
                if signature:
                    inputs[item["decl"]] = signature
        projects = {}
        for name in self.workspaces:
            path = self._workspace(name)
            config = path / "lakefile.toml"
            if not config.exists():
                config = path / "lakefile.lean"
            projects[name] = dict(config=config.read_text(encoding="utf-8")[:1800] if config.exists() else "")
            if list_files:
                modules = []
                for base, dirs, files in os.walk(path):
                    dirs[:] = [d for d in dirs if not d.startswith(".") and not lake_root(Path(base) / d)]
                    modules.extend(
                        (Path(base) / f).relative_to(path).as_posix() for f in files if f.endswith(".lean")
                    )
                projects[name]["files"] = sorted(modules)
        context = dict(
            task=task,
            target=public,
            existing=bool(existing),
            workspaces=projects,
            interfaces=inputs,
            validation=report["validation"],
        )
        if self.environment:
            context["environment"] = self.environment
        return context

    def premises(self, goal, plan=None):
        """Only frozen proposition interfaces can unlock a provisional proof."""
        from .declarations import conditional_supported

        if self.targets.get(goal, {}).get("refutes"):
            return []
        if plan is None and not read(self.plan)["goals"].get(goal, {}).get("children"):
            return []
        plan = plan or Plan.load(self.plan)
        if plan.states.get(goal) != "waiting":
            return []
        item = plan.items[goal]
        if item.get("kind") in ("group", "definition") or item.get("proof"):
            return []
        # Keep real imports for every completed input. Only pending propositions
        # can be replaced by binders. Definitions always need their real bodies.
        ids = []
        for child in plan.premises(goal):
            if self.targets.get(child, {}).get("refutes"):
                return []
            if plan.states[child] == "done":
                continue
            if plan.items[child].get("kind") == "definition":
                return []
            ids.append(child)
        if not ids or any(
            k not in self.targets or plan.states[k] not in ("prove", "compose", "waiting", "split")
            for k in ids
        ):
            return []
        # The preview imports the direct premises' headers too. Their definition
        # imports must exist before Lean can elaborate those interfaces.
        if any(
            plan.items[k].get("kind") == "definition" and plan.states[k] != "done"
            for child in ids
            for k in plan.premises(child)
        ):
            return []
        unfinished = {
            k
            for k, t in self.targets.items()
            if t.get("kind") == "definition" and plan.states.get(k) != "done"
        }
        if unfinished and any(
            unfinished.intersection(self._definition_inputs(task))
            for task in (goal, *ids)
            if task in self.targets
        ):
            return []
        inputs = [self.targets[k] for k in ids]
        parent = self.targets.get(goal)
        if not conditional_supported(parent, inputs):
            return []
        return ids

    def provisional(self, goal, ids, proof, *, audit=False, plan=None):
        from .declarations import conditional_source

        plan = plan or Plan.load(self.plan)
        if ids != self.premises(goal, plan) or not ids:
            raise StaleCandidate("条件已变化，请按最新声明检查")
        return conditional_source(
            self.targets[goal],
            [self.targets[k] for k in ids],
            proof,
            audit=audit,
            **preview_imports(self.targets, plan.items, goal),
        )

    def check_conditional(self, goal, ids, proof, *, queue=None, timing=None):
        """Build a closed parameterized lemma without publishing formal evidence."""
        from . import conditional

        code = self.provisional(goal, ids, proof, audit=True)
        if timing is not None:
            timing["conditional_proof"] = digest(proof.encode())
        target = self.targets[goal]
        name = target["workspace"]
        folder = self._workspace(name)
        plan = read(self.plan)
        core = None
        if plan.get("validation") == "lean":
            core = conditional.prepare(
                target,
                [self.targets[k] for k in ids],
                proof,
                **preview_imports(self.targets, plan["goals"], goal),
            )
        try:
            with queue.checking(timing=timing) if queue else nullcontext():
                if core is not None:
                    with tempfile.TemporaryDirectory(dir=self.root.parent, prefix=".conditional-") as tmp:
                        # Do not queue copies of a large build while waiting for a Lean slot.
                        with queue.read() if queue else nullcontext():
                            copy = self._snapshot(Path(tmp) / "project")
                        saved = conditional.build(
                            copy._workspace(name), core, copy._run, cache_folder=folder, timing=timing
                        )
                        if saved is not None:
                            return saved or None
                conditional.check_stdin(folder, code, self._run, timing=timing)
        finally:
            if queue and (
                ids != self.premises(goal) or code != self.provisional(goal, ids, proof, audit=True)
            ):
                raise StaleCandidate("条件核验期间前提已变化")

    def scheduling_roots(self, plan):
        """Explicitly requested subtrees share the normal frontier, never the acceptance root."""
        roots = [
            self.goal,
            *(
                k
                for k in sorted(self.reopened_scopes)
                if k != self.goal
                and k in plan.goals
                and k not in plan.retired
                and not plan.items[k].get("blocked")
                and plan.states[k] != "done"
                and plan.contains(self.goal, k)
            ),
        ]
        # A shared check can be hidden by its host's temporary block even
        # though a different, open caller is still waiting on the original.
        shared = [
            (k, t["refutes"])
            for k, t in self.targets.items()
            if t.get("refutes")
            and len(plan.parents.get(t["refutes"], ())) > 1
            and k not in plan.retired
            and plan.states.get(k) != "done"
            and plan.contains(self.goal, k)
            and not plan.items[k].get("blocked")
        ]
        if shared:
            visible = set(roots)
            for k in reversed(plan.order):
                if k in visible and not plan.items[k].get("blocked"):
                    visible.update(plan.items[k].get("children", ()))
            roots.extend(k for k, original in shared if original in visible and k not in visible)
        return roots

    def _early(self, plan, report):
        """Add work to the runtime frontier without changing plan.check or plan.draft."""
        refuted = self.refutations(plan) if any(t.get("refutes") for t in self.targets.values()) else {}
        if refuted:
            report["refuted"] = refuted
        todo, seen = [(k, []) for k in reversed(self.scheduling_roots(plan))], set()
        while todo:
            key, path = todo.pop()
            if key in seen or plan.states[key] not in ("waiting", "blocked"):
                continue
            seen.add(key)
            item = plan.items[key]
            if item.get("blocked"):
                continue
            children = item.get("children", [])
            path = path + [key]
            todo.extend((k, path) for k in reversed(children))
            if not children or item.get("kind") == "group" or item.get("proof"):
                continue
            task = dict(item, id=key, path=path, parents=plan.parents[key])
            false = {k: refuted[k] for k in children if k in refuted}
            if false:
                task.update(action="replan", refuted=false)
            else:
                ids = self.premises(key, plan)
                if not ids:
                    continue
                task.update(
                    action="compose",
                    premises=ids,
                    inputs=[
                        dict(goal=k, decl=self.targets[k]["decl"], file=self.targets[k]["file"])
                        for k in plan.premises(key)
                        if k in self.targets
                    ],
                )
            report["ready"].append(task)
        return report

    def frontier(self, plan=None):
        """One consistent plan and its ready list, scoped to the caller's read or write barrier."""
        try:
            plan = plan or self.load_plan()
            report = plan.report(self.goal, extra_roots=self.scheduling_roots(plan)[1:])
            return plan, self._early(plan, self._ready(report))
        except ValueError as exc:
            raise ProofError(str(exc)) from exc

    def next(self, team=None, worker=None, *, early=False):
        if team is None:
            if worker is not None:
                raise ProofError("--worker 需要 --team")
            if early:
                return self.frontier()[1]
        plan = self.load_plan()
        report = plan.report(self.goal)
        if team is not None:
            try:
                plan.distribute(report, team, worker)
            except ValueError as exc:
                raise ProofError(str(exc)) from exc
        return self._ready(report)

    def _ready(self, report):
        # A fixed interface is immediately assignable. Dynamic scopes can
        # still refine its internal route without changing the declaration.
        for item in report["ready"]:
            if item["action"] == "split" and item["id"] in self.targets:
                item["action"] = "prove"
                if item["id"] == report["goal"]:
                    report["state"] = "prove"
        return report

    def check(self):
        # As in plan check (without --all), report only the first ready item.
        # Always read fresh evidence. Never use the early scheduling frontier.
        report = self.load_plan().report(self.goal)
        report["ready"] = report["ready"][:1]
        return self._ready(report)

    @staticmethod
    def _uncommitted_artifacts(folder, path):
        """New source modules can become importable before a later gate fails."""
        if path.suffix != ".lean" or not path.is_relative_to(folder):
            return
        module = path.relative_to(folder).with_suffix("")
        if not MODULE.fullmatch(".".join(module.parts)):
            return
        for subdir in ("lib/lean", "ir"):
            stem = inside(folder, Path(".lake/build") / subdir / module)
            if not stem.parent.is_dir():
                continue
            for file in stem.parent.iterdir():
                if file.name.startswith(stem.name + ".") and file.is_file():
                    yield file

    def _rollback_files(self, undo):
        """Check every preimage and both log boundaries before the first mutation."""
        folder = self._workspace(undo["workspace"])
        state = inside(folder, ".tenon")
        if not folder.is_dir() or (state.exists() and not state.is_dir()):
            raise ValueError("工作区目录异常")
        saved = {self.plan, self.root / META}
        if not undo["fresh"]:
            saved.update([state / "workspace.json", state / "nodes.json"])
        changes = {}
        for name, text in undo["files"].items():
            path = inside(self.root, name)
            if (
                name != path.relative_to(self.root).as_posix()
                or (path.exists() and not path.is_file())
                or (text is not None and not isinstance(text, str))
            ):
                raise ValueError(f"无效的回滚文件 {name}")
            if path not in saved and not (
                path.is_relative_to(folder)
                and path.suffix == ".lean"
                and MODULE.fullmatch(".".join(path.relative_to(folder).with_suffix("").parts))
            ):
                raise ValueError(f"回滚文件超出工作区 {name}")
            changes[path] = text
        plan = json.loads(changes[self.plan], object_pairs_hook=unique_keys)
        if (
            not isinstance(plan["goals"], dict)
            or self.goal not in plan["goals"]
            or plan["root"] not in plan["goals"]
        ):
            raise ValueError("回滚计划缺少目标")
        if not undo["fresh"]:
            workspace = Workspace(
                **json.loads(changes[state / "workspace.json"], object_pairs_hook=unique_keys)
            )
            nodes = [
                Node(**n) for n in json.loads(changes[state / "nodes.json"], object_pairs_hook=unique_keys)
            ]
            validate(workspace, nodes)
        for name, size in undo["sizes"].items():
            path = inside(state, name)
            if type(size) is not int or size < 0 or not path.is_file() or path.stat().st_size < size:
                raise ValueError(f"{name} 缺失或短于回滚点")
            with path.open("rb") as log:
                while log.tell() < size:
                    row = log.readline()
                    if not row.endswith(b"\n") or log.tell() > size or not isinstance(json.loads(row), dict):
                        raise ValueError(f"{name} 的回滚点不完整")
        for path, text in list(changes.items()):
            if text is None:
                changes.update(dict.fromkeys(self._uncommitted_artifacts(folder, path)))
        return state, changes

    def _recover(self, undo=None):
        undo = undo or _pending(self.root)
        if not undo:
            return
        try:
            saved = self._from_metadata(self.root, undo["files"])
            if (saved.plan, saved.goal, saved.workspaces) != (self.plan, self.goal, self.workspaces):
                raise ValueError("回滚工程与当前工程不符")
            state, changes = self._rollback_files(undo)
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
            raise ProofError(f"工程事务无法安全回滚，已保留现场（{exc}）") from exc
        for path, text in changes.items():
            if text is None:
                path.unlink(missing_ok=True)
            elif not path.exists() or path.read_bytes() != text.encode():
                write(path, text)
        self.targets = saved.targets
        if undo["fresh"]:
            if state.exists():
                shutil.rmtree(state)
        else:
            for name, size in undo["sizes"].items():
                with (state / name).open("rb+") as f:
                    if os.fstat(f.fileno()).st_size < size:
                        raise ProofError(f"{name} 短于回滚点")
                    f.truncate(size)
        (self.root / PENDING).unlink()

    @contextmanager
    def _locked(self):
        with _proof_lock(self.root) as fd:
            token = self._lock.set(fd)
            try:
                self._recover()
                yield
            finally:
                self._lock.reset(token)

    @contextmanager
    def _transaction(self, workspace, file=None, *, additional=()):
        with self._locked(), self._changes(workspace, file, additional=additional):
            yield

    @contextmanager
    def _changes(self, workspace, file=None, *, additional=()):
        # A Tenon command can append evidence before updating nodes.json.
        # The child inherits the lock if the supervisor vanishes mid-command.
        if self._lock.get() is None:
            raise RuntimeError("proof changes require the writer lock")
        state = inside(self._workspace(workspace), ".tenon")
        pending = self.root / PENDING
        paths = [self.plan, inside(self.root, META)]
        sizes = {}
        if state.exists():
            paths.extend(inside(state, name) for name in ("workspace.json", "nodes.json"))
            sizes = {name: inside(state, name).stat().st_size for name in LOGS}
        if not all(p.is_file() for p in paths):
            raise ProofError("工程记录缺失，无法建立回滚点")
        if file:
            paths.append(file)
        paths.extend(additional)
        files = {
            p.relative_to(self.root).as_posix(): p.read_bytes().decode() if p.exists() else None
            for p in dict.fromkeys(paths)
        }
        undo = dict(workspace=workspace, files=files, fresh=not state.exists(), sizes=sizes)
        undo["sha256"] = digest(json.dumps(undo, sort_keys=True).encode())
        write(pending, json.dumps(undo, ensure_ascii=False))
        try:
            yield
            # Report only the rows that survived the transaction. The log
            # offset and the appended rows are read under the same lock.
            call = self._call.get()
            if call and (state / "operations.jsonl").is_file():
                trace, receipt = call
                with (state / "operations.jsonl").open("rb") as stream:
                    stream.seek(sizes.get("operations.jsonl", 0))
                    rows = [
                        dict(workspace=workspace, id=r["id"], actor=r["actor"], action_kind=r["action_kind"])
                        for r in map(json.loads, stream)
                        if r.get("call_id") == trace["call_id"] and r.get("run_id") == trace["run_id"]
                    ]
            pending.unlink()
            if call and (state / "operations.jsonl").is_file():
                receipt["operations"].extend(rows)
        except BaseException:
            self._recover()
            raise

    def restore_packages(self, home=None):
        """A restored run excludes .lake. Rehydrate pinned checkouts before dispatch."""
        checked = {}
        for name in self.workspaces:
            folder = self._workspace(name)
            cache, packages = git_packages(folder)
            if not packages or all((cache / k).is_dir() for k in packages):
                continue
            lock = folder / "lake-manifest.json"
            before = lock.read_bytes()
            revision = packages.get("mathlib", {}).get("rev", "")
            if home and not cache.exists() and re.fullmatch(r"[0-9a-f]{40}", revision):
                from .protocol import mathlib_environment
                from .state import RunError

                # Checkpoints omit build trees. Reuse only an identical system preset,
                # through the same independent checkout and artifact checks as a new run.
                try:
                    chain = (folder / "lean-toolchain").read_text(encoding="utf-8").strip()
                    seed = mathlib_environment(home, chain, revision=revision)
                    files = ("lakefile.toml", "lean-toolchain")
                    if (all((seed / f).read_bytes() == (folder / f).read_bytes() for f in files)
                            and _same_seed_lock((seed / lock.name).read_bytes(), before)
                            and lock.read_bytes() == before):
                        copy_pinned_packages(seed, folder)
                except (OSError, ValueError, RunError):
                    pass  # Missing or unusable cache. Lake still has the original lock.
            try:
                try:
                    self._run("lake", "env", "lean", "--version", cwd=folder)
                finally:
                    if not lock.exists() or lock.read_bytes() != before:
                        write(lock, before.decode("utf-8"))
                        raise ProofError("Lake 修改了锁定清单，已恢复原文件")
                # _package_inputs is a generator. Validate every checkout now.
                list(_package_inputs(folder, checked))
            except (ProofError, OSError) as exc:
                raise DependencyError(f"未能恢复 {name} 的锁定依赖，候选已保留。{exc}") from exc

    def warm_committed(self, queue, emit, checkpoint):
        """Seed cold copies from verified sources before workers can introduce candidates."""
        for name in self.workspaces:
            folder = self._workspace(name)
            manifest = folder / "lake-manifest.json"
            if not manifest.is_file() or not builds.supported(folder):
                continue
            # A path dependency may have a separate local output tree. Leave
            # those builds to the normal path instead of publishing a subset.
            if any(p.get("type") != "git" for p in read(manifest).get("packages", ())):
                continue
            modules = builds.cold_modules(folder)
            if not modules:
                continue
            checkpoint()
            emit("baseline_started", workspace=name, missing=len(modules))
            try:
                with tempfile.TemporaryDirectory(dir=self.root.parent, prefix=".warm-") as tmp:
                    with self._locked():
                        generation = builds.Generation(self, name, Path(tmp) / "project")

                    def compile_modules(copy):
                        copy._run(
                            "lake", "build", *("+" + m for m in modules),
                            cwd=copy._workspace(name), offline=True,
                        )

                    with queue.lean(task="baseline", verifier=True):
                        generation.build(compile_modules, required=modules)
                    checkpoint()
                    with self._locked():
                        stats = generation.publish(self)
                        self._built.update((name, m) for m in modules)
            except (OSError, ProofError) as exc:
                # Not a verdict: a later normal verifier still has to build and audit.
                checkpoint()
                emit("baseline_deferred", workspace=name, error_type=type(exc).__name__)
            else:
                emit("baseline_ready", workspace=name, requested=len(modules), **stats)

    def _background_imports(self, target, *, probe=False):
        """Resolve missing packages in the copy, then build only imported modules."""
        workspace = self._workspace(self.environment)
        cache, packages = git_packages(workspace)
        if not (workspace / "lake-manifest.json").exists() or any(
            not (cache / name).is_dir() for name in packages
        ):
            if probe:
                return None
            self._run("lake", "env", "lean", "--version", cwd=workspace)
            cache, packages = git_packages(workspace)
        roots = [self._workspace(w) for w in self.workspaces]
        for name, pkg in packages.items():
            root = cache / name
            roots.append(inside(root, pkg["subDir"]) if pkg.get("subDir") else root)
        imports = set().union(*(module_imports(part["header"]) for part in outputs(target)))
        return {
            m for m in imports if any((root / (m.replace(".", "/") + ".lean")).is_file() for root in roots)
        }

    def _pending_imports(self, target, *, probe=False):
        name, deps = target["workspace"], target.get("build", [])
        if self.environment:
            imports = self._background_imports(target, probe=probe)
            if imports is None:
                return None
            deps = sorted(set(deps) | imports)
        return [m for m in deps if (name, m) not in self._built]

    def _build(self, target):
        name = target["workspace"]
        pending = self._pending_imports(target)
        if pending:
            # Before the first declaration there may be no Tenon workspace yet.
            # Only invoke Lake in the isolated project.
            path = self._workspace(name)

            def build():
                self._run("lake", "build", *("+" + m for m in pending), cwd=path)

            start = time.monotonic()
            override = not self.environment and any(
                os.environ.get(k) for k in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT")
            )
            if self.background_cache is not None and not self._built and not override:
                roots = {w: self._workspace(w) for w in self.workspaces}
                status = build_background(
                    self.background_cache, roots, LAKE_FILES, (name, sorted(pending)), build
                )
            else:
                build()
                status = "skip"
            self._built.update((name, m) for m in pending)
            return dict(workspace=name, cache=status, duration_ms=round((time.monotonic() - start) * 1000))

    def _build_target(self, goal):
        target = self.targets[goal]
        if target["header"].startswith("module\n") and self.premises(goal):
            background = preview_imports(self.targets, read(self.plan)["goals"], goal)["background"]
            target = dict(target, build=sorted(background | set(target.get("build", ()))))
        return target

    def _warm_imports(self, jobs):
        for job in jobs:
            target = self._build_target(job["goal"])
            if (
                not (self._workspace(target["workspace"]) / "lake-manifest.json").is_file()
                or self._pending_imports(target, probe=True) != []
                or set(self._definition_inputs(job["goal"]).values()) - module_imports(target["header"])
            ):
                return False
        return True

    @contextmanager
    def preparing(self, queue, jobs):
        """Coalesce duplicate cold requests. Warm work never waits behind a compiler."""
        with queue.commit():
            if self._warm_imports(jobs):
                yield
                return
        started = time.monotonic()
        with ExitStack() as trash, self._build_lane:
            timing = dict(build_lane_ms=round((time.monotonic() - started) * 1000))
            # A preceding generation may already have satisfied this request.
            with queue.commit():
                if self._warm_imports(jobs):
                    yield
                    return
            with queue.lean(task="prove:" + jobs[0]["goal"], timing=timing), queue.commit():
                token = self._preparation.set((queue, trash, timing))
                try:
                    yield
                finally:
                    self._preparation.reset(token)

    def build(self, goal):
        data = self._preparation.get()
        target = deepcopy(self._build_target(goal))
        folder = self._workspace(target["workspace"])
        manifest = folder / "lake-manifest.json"
        # Package resolution can create a lockfile, and path projects may write
        # several roots. Only one pinned local output tree is exchangeable here.
        if (
            data is None or not manifest.is_file() or not builds.supported(folder)
            or any(pkg.get("type") == "path" for pkg in read(manifest).get("packages", ()))
            or self._pending_imports(target, probe=True) is None
        ):
            with self._locked():
                result = self._build(target)
                if result:
                    result["build_mode"] = "locked"
                return result

        queue, trash, timing = data
        for attempt in range(2):
            pending = self._pending_imports(target, probe=True)
            if pending == []:
                return
            if (
                pending is None or goal not in self.targets or self._build_target(goal) != target
                or not manifest.is_file()
                or any(pkg.get("type") == "path" for pkg in read(manifest).get("packages", ()))
                or not builds.supported(folder)
            ):
                raise StaleCandidate("构建目标或依赖已变化")
            local = [m for m in pending if (folder / (m.replace(".", "/") + ".lean")).is_file()]
            captured = time.monotonic()
            temp = trash.enter_context(tempfile.TemporaryDirectory(dir=self.root.parent, prefix=".prepare-"))
            with self._locked():
                generation = builds.Generation(self, target["workspace"], Path(temp) / "project")
            detached = time.monotonic()
            with queue.compiling():
                result = generation.build(lambda copy: copy._build(target), required=local)
                finished = time.monotonic()
            acquired = time.monotonic()
            if not result or goal not in self.targets or self._build_target(goal) != target:
                raise StaleCandidate("构建期间目标发生变化")
            try:
                with self._locked():
                    stats = generation.publish(self)
                    self._built.update((target["workspace"], m) for m in pending)
            except StaleCandidate:
                # Allow one fresh snapshot after an unrelated committed publication.
                if attempt or (self.cancel and self.cancel()):
                    raise
                continue
            timing.update(
                capture_ms=round((detached - captured) * 1000),
                compile_ms=round((finished - detached) * 1000),
                writer_wait_ms=round((acquired - finished) * 1000),
                install_ms=round((time.monotonic() - acquired) * 1000),
            )
            result.update(build_mode="private", discarded=attempt, timing=timing.copy(), **stats)
            return result

    def record_tool(self, workspace, summary, *, outcome="success", friction=None, duration_ms=None):
        """Link an explicit diagnostic to an existing workspace without creating evidence."""
        folder = self._workspace(workspace)
        if not (folder / ".tenon" / "operations.jsonl").is_file():
            return False
        call = self._call.get()
        if not call:
            raise ProofError("record_tool requires a runtime operation")
        opts = ["--outcome=" + outcome]
        if friction is not None:
            opts.append("--friction=" + friction)
        if duration_ms is not None:
            opts.append("--duration-ms=" + str(duration_ms))
        with self._transaction(workspace):
            self._run("note", folder, *opts, "--", call[0]["tool"], summary)
        return True

    def _verify(self, workspace, checks=None, *, incremental=False):
        if self.lean_queue:
            self.lean_queue.sample_lean()
        elif checks:
            self._downstream.sample()
        # The kernel uses one slot of its own while downstream examples run.
        # With one grant, the caller process and the kernel take turns.
        workers = 1 + min(len(checks or ()), self._downstream.workers)
        if self._acceptance and self._acceptance.memory_retry:
            workers = 1
        call = self._call.get()
        timing = call[1].setdefault("timing", {}) if call else None
        slots = (
            self.lean_queue.lean(verifier=True, workers=workers, timing=timing)
            if self.lean_queue
            else nullcontext(workers)
        )
        with slots as granted:
            return self._audit(workspace, checks, incremental, granted - 1)

    def _audit(self, workspace, checks, incremental, workers):
        opts = ["--downstream"] if checks else []
        if self.imports and workspace == self.environment:
            opts.extend(("--import-index", self.root / META))
        if checks:
            opts.extend(
                f"--generated-caller={key}"
                for key, source in checks.items()
                if key in self.targets and generated_caller(self.targets[key]) == source
            )
            opts.extend(
                f"--extended-caller={key}"
                for key, source in checks.items()
                if self.extended_callers.get(key) == source
            )
            if len(checks) > 1 or not workers:
                opts.extend(("--downstream-workers", str(workers)))
            call = self._call.get()
            if call:
                call[1]["downstream"] = dict(workers=max(1, workers), pressure=self._downstream.level)
        if incremental:
            opts.append("--incremental")
        try:
            return self._run(
                "verify",
                self._workspace(workspace),
                "--plan",
                self.plan,
                "--add-refs",
                "--brief",
                *opts,
                actor="system:verifier",
                data=json.dumps(checks, ensure_ascii=False) if checks else None,
            ).stdout
        except VerificationLimit:
            raise
        except ProofError as exc:
            line = str(exc).rstrip().rpartition("\n")[2]
            if checks and line.startswith("TENON_CALLER_FAILURE "):
                with suppress(ValueError, TypeError):
                    failed = json.loads(line.split(" ", 1)[1])
                    if isinstance(failed, list) and failed and set(failed) <= checks.keys():
                        source = checks[failed[0]] if len(failed) == 1 else None
                        raise CallerError(failed, str(exc).rsplit("\n", 1)[0], source) from exc
            raise

    def verify(self, workspace):
        with self._transaction(workspace):
            return self._verify(workspace)

    def _check_modules(self, goal, target, *, plan=None):
        if not target.get("modules") and not target.get("reused") and not target.get("core"):
            return
        plan = plan or Plan.load(self.plan)
        ws, node = plan._resolve(plan.goals[goal]["proof"])
        used = set(ws.closure(node.id, actual=True))
        for name in target.get("reused", []):
            if not any(ws.nodes[key].lean_decl_name == name for key in used):
                raise ProofError(f"未实际使用复用声明 {name}")
        for entry in _support_nodes(goal, target):
            record = ws.nodes.get(entry["id"])
            if (
                entry["id"] not in used
                or not record
                or record.lean_file != entry["lean_file"]
                or record.lean_decl_name != entry["lean_decl_name"]
            ):
                raise ProofError(f"未实际使用已登记模块 {entry['lean_decl_name']}")

    def _inputs(self, *, lake_only=False):
        """Pin all sources audited together, including other local Lake projects."""
        result, checked = {}, {}
        for name in self.workspaces:
            folder = self._workspace(name)
            files = Store(folder).snapshot(False)
            try:
                files.update(_package_inputs(folder, checked))
            except (ProofError, OSError) as exc:
                raise DependencyError(f"无法核对 {name} 的依赖，候选已保留。{exc}") from exc
            for key in (() if lake_only else LOGS):
                path = inside(folder, ".tenon/" + key)
                if path.exists():
                    files[".tenon/" + key] = file_digest(path)
            result[name] = files
        return result

    def partial_identity(self, *, inputs=None, plan_digest=None):
        """Scheduling hint only. Never supplies evidence to the plan or acceptance."""
        kernel = Path(__file__).resolve().parents[1] / "tenon"
        verifier = {
            p.name: digest(p.read_bytes())
            for p in (
                *sorted(kernel.glob("*.py")),
                kernel / "Probe.lean",
                kernel / "ProofUse.lean.inc",
                Path(__file__),
                Path(__file__).with_name("declarations.py"),
            )
        }
        inputs = [
            self.goal,
            digest(self.plan.read_bytes()) if plan_digest is None else plan_digest,
            digest((self.root / META).read_bytes()),
            self._inputs() if inputs is None else inputs,
            self.extended_callers,
            verifier,
        ]
        return digest(json.dumps(inputs, sort_keys=True).encode())

    def _snapshot(self, root):
        # A private build tree matters even for rejected candidates: no in-flight
        # .olean may be imported by an editor. Reuse pinned packages as in prepare.
        def skip(directory, names):
            return {"snapshots"} if Path(directory).name == ".tenon" else {".proof.lock", ".lake"}

        shutil.copytree(self.root, root, ignore=skip, symlinks=True)
        copy = ProofProject.open(root, recover=False, log=self.log, timeout=self.timeout, cancel=self.cancel)
        copy._built.update(self._built)
        copy.lean_queue = self.lean_queue
        copy._standalone = self._standalone
        copy.extended_callers = self.extended_callers.copy()
        allowed = {copy._workspace(w) for w in self.workspaces}
        for name in self.workspaces:
            src, dest = self._workspace(name), copy._workspace(name)
            if (dest / ".tenon").exists():
                inside(dest, ".tenon/snapshots").mkdir()
            cache, packages = git_packages(src)
            attach_packages(dest, cache if packages else None, allowed, mounted=True)
            for directory in (".lake/build", ".lake/config"):
                build = inside(src, directory)
                if not build.is_dir():
                    continue
                output = inside(dest, directory)
                output.parent.mkdir(exist_ok=True)
                if sys.platform == "darwin":
                    result = subprocess.run(["cp", "-cRp", build, output], capture_output=True)
                    if result.returncode:
                        raise OSError(os.fsdecode(result.stderr))
                else:
                    shutil.copytree(build, output, symlinks=True)
        return copy

    def staged_submit(self, queue, goal, proof, *, parts, base, modules=(), reuse=(), before_publish=None):
        """Called by the single verifier with the writer gate held at both ends."""
        started = time.monotonic()
        trace, receipt = self._call.get()
        target = self.extended(goal, modules, reuse)
        name = target["workspace"]
        folder = self._workspace(name)
        if not (folder / "lake-manifest.json").exists():
            self._run("lake", "env", "lean", "--version", cwd=folder)
        sources = render(target, proof, parts, required=True)
        with tempfile.TemporaryDirectory(dir=self.root.parent, prefix=".verify-") as tmp:
            copy = self._snapshot(Path(tmp) / "project")
            captured = time.monotonic()
            timing = receipt.setdefault("timing", {})
            copy.lean_queue = queue
            with queue.detached(task="prove:" + goal, timing=timing):
                detached = time.monotonic()
                version = copy._inputs()
                timing["staged_inputs_ms"] = round((time.monotonic() - detached) * 1000)
                # Keep operation attribution, but return only the official
                # transaction's receipt. A crash leaves the job in 'applying'.
                token = copy._call.set((trace, {"operations": []}))
                try:
                    copy.submit(goal, proof, parts=parts, base=base, modules=modules, reuse=reuse)
                finally:
                    copy._call.reset(token)
                staged = copy._workspace(name)
                if any(inside(staged, f).read_bytes() != text.encode() for f, text in sources.items()):
                    raise ProofError("核验期间候选文件发生变化")
                verified = time.monotonic()

            if before_publish:
                before_publish()
            if self.extended(goal, modules, reuse) != target:
                raise StaleCandidate("核验期间辅助模块已改变")
            acquired = time.monotonic()
            result = self._publish(name, staged, version, {goal: target}, {goal: base}, sources)
            timing.update(
                snapshot_ms=round((captured - started) * 1000),
                detached_ms=round((verified - detached) * 1000),
                writer_wait_ms=round((acquired - verified) * 1000),
                publish_ms=round((time.monotonic() - acquired) * 1000),
            )
            return result

    def _publish(self, name, staged, version, targets, bases, sources):
        """Publish only the checked declarations. Never replace a concurrent Manager's plan."""
        folder = self._workspace(name)
        paths = [inside(folder, f) for f in sources]
        with self._transaction(name, additional=paths):
            checking = time.monotonic()
            if read(self.root / META)["targets"] != self.targets or version != self._inputs():
                raise StaleCandidate("核验期间依赖或工程版本已改变，请重新读取任务")
            if operation := self._call.get():
                timing = operation[1].setdefault("timing", {})
                timing["live_inputs_ms"] = round((time.monotonic() - checking) * 1000)
            plan = Plan.load(self.plan)
            active = {k for k, _, _ in plan.walk(self.goal)}
            originals = {k: self.targets[k] if t.get("core") else t for k, t in targets.items()}
            current = self.batch_bases(targets, targets=originals)
            for goal, target in targets.items():
                if goal not in active or current[goal] != bases[goal]:
                    raise StaleCandidate("核验期间目标所在路线发生变化")
                if any(
                    k != goal and t["workspace"] == name and reservations(t) & reservations(target)
                    for k, t in self.targets.items()
                ):
                    raise StaleCandidate("核验期间声明已被其他分支登记，请读取新工作区")
                plan.draft(goal, f"{name}#{goal}", target["file"], target["decl"], batch=targets)
                self._validate(goal, target, plan=plan)
            if any(self.targets[k] != t for k, t in targets.items()):
                self.targets.update(targets)
                self._save()
            for path, text in zip(paths, sources.values()):
                write(path, text)
                other = staged / path.relative_to(folder)
                for artifact in self._uncommitted_artifacts(staged, other):
                    dest = inside(folder, artifact.relative_to(staged))
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    artifact.replace(dest)
            state = inside(folder, ".tenon")
            src = staged / ".tenon"
            (state / "snapshots").mkdir(parents=True, exist_ok=True)
            for blob in (src / "snapshots").iterdir():
                dest = inside(state, "snapshots/" + blob.name)
                if not dest.exists():
                    blob.replace(dest)
            for filename in ("workspace.json", "nodes.json", "audit-cache.json"):
                if (src / filename).is_file():
                    (src / filename).replace(inside(state, filename))
            for filename in LOGS:
                with inside(state, filename).open("ab") as live, (src / filename).open("rb") as out:
                    out.seek(live.tell())
                    shutil.copyfileobj(out, live)
            bound = Plan.load(self.plan).bind_many({goal: f"{name}#{goal}" for goal in targets})
            if any(bound.states[k] not in ("done", "review") for k in targets):
                raise ProofError("核验结果与当前计划不一致，已撤回合入")
            bound.save()
            for goal, target in targets.items():
                self._check_modules(goal, target, plan=bound)
            result = self._ready(bound.report(self.goal))
        self._built.update((name, module_name(f)) for f in sources)
        return result

    def staged_conditions(self, queue, batch, *, on_phase=None):
        """Compile a dependency-closed set in a private copy with one kernel audit."""
        started = time.monotonic()
        name = batch[0]["workspace"]
        folder = self._workspace(name)
        if not (folder / "lake-manifest.json").exists():
            self._run("lake", "env", "lean", "--version", cwd=folder)
        collecting = time.monotonic()
        bases = self.batch_bases(j["goal"] for j in batch)
        captured = time.monotonic()
        trace, receipt = self._call.get()
        with tempfile.TemporaryDirectory(dir=self.root.parent, prefix=".verify-") as tmp:
            copy = self._snapshot(Path(tmp) / "project")
            copy.lean_queue = queue
            timing = receipt.setdefault("timing", {})
            timing["base_ms"] = round((captured - collecting) * 1000)
            timing["snapshot_ms"] = round((time.monotonic() - started) * 1000)
            with queue.detached(task="prove:" + batch[0]["goal"], timing=timing):
                if on_phase:
                    on_phase("verify")
                detached = time.monotonic()
                version = copy._inputs()
                timing["staged_inputs_ms"] = round((time.monotonic() - detached) * 1000)
                staged = copy._workspace(name)
                staged_receipt = {"operations": []}
                token = copy._call.set((trace, staged_receipt))
                try:
                    targets, sources = copy._compile_conditions(name, batch, folder)
                finally:
                    copy._call.reset(token)
                    if "downstream" in staged_receipt:
                        receipt["downstream"] = staged_receipt["downstream"]
                if any(inside(staged, f).read_bytes() != text.encode() for f, text in sources.items()):
                    raise ProofError("核验期间候选文件发生变化")
                verified = time.monotonic()
                timing["detached_ms"] = round((verified - detached) * 1000)
            acquired = time.monotonic()
            timing["writer_wait_ms"] = round((acquired - verified) * 1000)
            if on_phase:
                on_phase("publish")
            report = self._publish(name, staged, version, targets, bases, sources)
            timing["publish_ms"] = round((time.monotonic() - acquired) * 1000)
            return report, [k for k, t in targets.items() if t.get("core")]

    def _compile_conditions(self, name, batch, cache_folder):
        from . import conditional

        folder = self._workspace(name)
        plan = Plan.load(self.plan)
        keys = {j["goal"] for j in batch}
        internal = condition_imports(self.targets)
        nodes, targets, sources = [], {}, {}
        direct = self.batch_bases(j["goal"] for j in batch if not j["result"].get("condition_key"))
        for job in batch:
            goal, result = job["goal"], job["result"]
            target = self.targets[goal]
            ids = result.get("premises", [])
            if job["workspace"] != name or target["workspace"] != name:
                raise StaleCandidate("核验工作区已改变")
            if not result.get("condition_key"):
                # A direct candidate never acquires conditional evidence by being batched.
                if (
                    ids
                    or result.get("core")
                    or result.get("base") != direct[goal]
                    or any(plan.states[k] != "done" for k in plan.premises(goal))
                ):
                    raise StaleCandidate("候选基准版本或依赖已变化")
            elif (
                not set(ids) <= set(plan.premises(goal))
                or condition_key(self.targets, goal, ids, internal=internal) != result["condition_key"]
            ):
                raise StaleCandidate("条件接口已改变")
            node = plan.draft(
                goal, f"{name}#{goal}", target["file"], target["decl"], kind="theorem", batch=keys
            )
            self._validate(goal, target, plan=plan)
            self._build(target)
            restored = None
            if result.get("core"):
                restored = conditional.restore(
                    folder,
                    target,
                    [self.targets[k] for k in ids],
                    result["proof"],
                    result["core"],
                    cache_folder=cache_folder,
                )
            if restored:
                target, files = restored
                target["core"]["node_id"] = f"core:{goal}"
                self._validate(goal, target, plan=plan)
            else:
                files = render(target, result["proof"], required=True)
            if sources.keys() & files.keys() or any(inside(folder, file).exists() for file in files):
                raise ProofError("联合核验不能覆盖已有文件")
            sources.update(files)
            targets[goal] = target
            nodes.append(node)
            nodes.extend(_support_nodes(goal, target))

        tree = dict(nodes=nodes)
        if not (folder / ".tenon").is_dir():
            tree["workspace"] = dict(
                id=folder.name, title=name, lean_project_root=".", root_node_id=nodes[0]["id"]
            )
        self._run("tree", folder, "--add", "-", data=json.dumps(tree, ensure_ascii=False))
        bound = Plan.load(self.plan).bind_many({goal: f"{name}#{goal}" for goal in targets})
        bound.save()
        for file, source in sources.items():
            write(inside(folder, file), source)
        self._verify(name, {k: caller_source(t) for k, t in targets.items()}, incremental=True)
        checked = Plan.load(self.plan)
        for goal, target in targets.items():
            if goal in checked.uncovered:
                raise UnusedInputs(checked, goal)
            if checked.states[goal] not in ("done", "review"):
                raise ProofError(f"{goal} 实际引用检查失败 {checked.reasons.get(goal, checked.states[goal])}")
            self._check_modules(goal, target, plan=checked)
        return targets, sources

    def submit(self, goal, proof, *, actor="agent:worker", parts=None, base=None, modules=(), reuse=()):
        if not isinstance(proof, str) or not proof.strip():
            raise ProofError("expected a nonempty tactic proof")
        self._new_claim(goal)
        if goal not in self.targets:
            raise ProofError(f"no target for {goal}")
        target = self.extended(goal, modules, reuse)
        self._validate(goal, target)
        sources = render(target, proof, parts, required=True)
        if self._call.get():
            actor = self._call.get()[0]["requested_by"]
        name = target["workspace"]
        folder = self._workspace(name)
        files = [inside(folder, filename) for filename in sources]
        ref = f"{name}#{goal}"
        changed = target != self.targets[goal]
        with self._transaction(name, additional=files):
            if read(self.root / META)["targets"] != self.targets:
                raise ProofError("工程声明已在运行器之外改变，请先检查项目")
            if any(path.exists() for path in files):
                raise ProofError("refusing to overwrite an existing file")
            if base is not None and base != self.base(goal, target):
                raise StaleCandidate("候选基准版本已过期，请重新读取任务")
            if changed:
                self.targets[goal] = target
                self._save()
            self._build(target)
            kind = "definition" if target.get("kind") == "definition" else "theorem"
            try:
                node = self.load_plan().draft(goal, ref, target["file"], target["decl"], kind=kind)
            except ValueError as exc:
                raise ProofError(str(exc)) from exc
            nodes = [node, *module_nodes(goal, target)]
            tree = nodes
            if not (folder / ".tenon").is_dir():
                tree = dict(
                    workspace=dict(
                        id=folder.name, title=name, lean_project_root=".", root_node_id=node["id"]
                    ),
                    nodes=nodes,
                )
            self._run("tree", folder, "--add", "-", data=json.dumps(tree, ensure_ascii=False), actor=actor)
            self._change(self.load_plan(), goal, "bind", ref)
            for path, source in zip(files, sources.values()):
                write(path, source)
            # verify builds every registered module, including the new helpers.
            verb, intent = ("Define", "实现定义") if kind == "definition" else ("Prove", "更新证明")
            self._run(
                "note",
                folder,
                "edit_proof",
                f"{verb} {target['decl']}",
                "-n",
                goal,
                "-m",
                intent,
                actor=actor,
            )
            self._verify(name, {goal: caller_source(target)}, incremental=True)
            checked = self.load_plan()
            self._check_modules(goal, target, plan=checked)
            if goal in checked.uncovered:
                raise UnusedInputs(checked, goal)
            if checked.states[goal] not in ("done", "review"):
                raise ProofError(json.dumps(checked.report(goal), ensure_ascii=False)[-4000:])
            return self._ready(checked.report(self.goal))

    def accept(self, *, partial=False):
        """Rebuild the selected closure, not unrelated unfinished branches."""
        scope = self._scope()
        if partial:
            # A file edit can demote a bound declaration before the audit
            # starts. Never issue a receipt for a silently smaller closure.
            stale = [
                k
                for k, g in scope.items()
                if g.get("proof") and g["state"] in ("verify", "mismatch", "repair", "connect")
            ]
            if stale:
                raise ProofError("已有证明记录失效，请检查工程后继续证明 " + "、".join(stale[:4]))
            scope = {k: g for k, g in scope.items() if g["state"] == "done"}
        graph = {k: g.get("children", []) for k, g in scope.items()}
        order = list(TopologicalSorter(graph).static_order())
        dependencies = {}
        for goal in order:
            ref = scope[goal].get("proof")
            if goal in self.targets:
                target = self.targets[goal]
                if target.get("refutes"):
                    expected = negative_check(
                        self.targets[target["refutes"]], (self.targets.get(k) for k in graph[goal])
                    )
                    if target != dict(expected, refutes=target["refutes"]):
                        raise ProofError(f"否定目标与原声明不匹配 {goal}")
                for part in _parts(target):
                    path = inside(self._workspace(target["workspace"]), part["file"])
                    if ref != f"{target['workspace']}#{goal}" or not path.is_file():
                        raise ProofError(f"missing or changed target: {goal}")
                    if target.get("packed") is True:
                        if not packed_headers_match(target, path.read_text(encoding="utf-8")):
                            raise ProofError(f"missing or changed target: {goal}")
                        break
                    if not path.read_text(encoding="utf-8").startswith(part["header"].rstrip() + "\n"):
                        raise ProofError(f"missing or changed target: {goal}")
            if ref:
                workspace = ref.partition("#")[0]
                deps = dependencies.setdefault(workspace, set())
                for child in graph[goal]:
                    other = scope[child].get("proof", "").partition("#")[0]
                    if other and other != workspace:
                        deps.add(other)
        for workspace in TopologicalSorter(dependencies).static_order():
            checks = {
                k: caller_source(self.targets[k])
                for k in order
                if k in self.targets and self.targets[k]["workspace"] == workspace
            }
            audit = None
            if self.audit_home and checks:
                folder = self.audit_home / (".verify-" + digest(workspace.encode())[:24])
                audit = _Acceptance(
                    folder, len(checks), self.timeout, self.audit_limit, self.audit_event, partial
                )
            while True:
                try:
                    with self._transaction(workspace):
                        self._acceptance = audit
                        try:
                            self._verify(workspace, checks)
                        finally:
                            self._acceptance = None
                        checked = Plan.load(self.plan)
                        for goal in checks:
                            self._check_modules(goal, self.targets[goal], plan=checked)
                except VerificationLimit as exc:
                    # The transaction has rolled back. No candidate, proof, or model
                    # turn is replayed. One retry at most, with a fresh worker grant.
                    if not audit or audit.attempt != 1 or self.cancel and self.cancel():
                        raise
                    audit.memory_retry = exc.memory
                    audit.emit(
                        **dict(audit.last, phase="retry"),
                        attempt=2,
                        partial=partial,
                        detail=str(exc)[:240],
                        limit_s=audit.limit,
                    )
                    if self.lean_queue:
                        self.lean_queue.sample_lean()
                    continue
                if audit:
                    shutil.rmtree(audit.folder, ignore_errors=True)
                break
        result = self.check()
        if partial:
            after = self._scope()
            if any(after.get(k, {}).get("state") != "done" for k in scope):
                raise ProofError("独立重验后有已登记结果失效")
        elif result["state"] != "done":
            raise ProofError(f"goal {self.goal}: {result['state']}")
        return result
