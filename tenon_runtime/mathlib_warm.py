"""One disposable, import-tested Mathlib checkout per local Tenon installation.

Only the fixed system environment is eligible. A warm checkout moves exactly
once into the run's normal private staging directory. It carries no plan,
proof, verification record or shared mutable build tree.
"""

from hashlib import sha256
import json
import os
import platform
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
from time import monotonic, sleep

from tenon.portable import directory_fd, file_lock, private, private_stage
from .proof import (
    ProofError,
    ProofProject,
    _memory_pressure,
    _package_inputs,
    copy_pinned_packages,
    copy_workspace,
    inside,
)
from .packages import git
from .protocol import DEFAULT_TOOLCHAIN, MATHLIB_REVISION, mathlib_cache_path, mathlib_environment
from .state import RunError, encode, home_path, run_ids, run_path

_active = {}
_failures = {}
_guard = threading.Lock()
_errors = (OSError, ValueError, KeyError, TypeError, RuntimeError)


def _slot(home):
    return mathlib_cache_path(home, DEFAULT_TOOLCHAIN).parent / "standby"


def _signature(folder):
    # Both the source and the copy must match the configuration that passed
    # import. Bump the layout version if the checkout policy changes.
    items = ["1", sys.platform, platform.machine(), DEFAULT_TOOLCHAIN, MATHLIB_REVISION]
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        items.append(sha256(inside(folder, name).read_bytes()).hexdigest())
    return sha256(encode(items).encode()).hexdigest()


def _check_packages(folder):
    # _package_inputs is a generator. Always consume it to check Git HEAD
    # and the clean worktree, including when the original changed after prep.
    list(_package_inputs(folder, {}))


def _source_link(folder, path):
    # Some locked packages use relative documentation links. Only accept
    # Git-tracked links between regular source files in that same checkout.
    name, *parts = path.relative_to(folder / ".lake/packages").parts
    package = folder / ".lake/packages" / name
    target = path.resolve(strict=True)
    rel = target.relative_to(package)
    link = os.readlink(path)
    if (
        not parts
        or os.path.isabs(link)
        or any(p.startswith(".") for p in [*parts, *rel.parts])
        or not target.is_file()
        or not git(package, "ls-files", "-s", "--", Path(*parts).as_posix()).startswith("120000 ")
    ):
        raise ValueError("external Mathlib link")
    git(package, "ls-files", "--error-unmatch", "--", rel.as_posix())
    return os.fsencode(link)


def _seal(folder):
    """Identify the same files on the same volume, including compiled artifacts.

    This receipt is local and non-portable. ctime catches in-place writes
    even if the previous mtime was restored. A different inode, added entry
    or external link invalidates the import check, never a proof check.
    """
    digest = sha256()
    count = size = 0
    dirs = [str(folder)]
    offset = len(dirs[0])
    while dirs:
        path = dirs.pop()
        digest.update(os.fsencode(path[offset:]) + b"\0")
        with os.scandir(path) as entries:
            for item in sorted(entries, key=lambda d: d.name):
                s = item.stat(follow_symlinks=False)
                if stat.S_ISDIR(s.st_mode):
                    dirs.append(item.path)
                elif stat.S_ISLNK(s.st_mode):
                    digest.update(_source_link(folder, Path(item.path)) + b"\0")
                elif stat.S_ISREG(s.st_mode) and s.st_nlink == 1:
                    count += 1
                    size += s.st_size
                else:
                    raise ValueError("unexpected Mathlib cache entry")
                digest.update(os.fsencode(item.name) + b"\0")
                digest.update(f"{s.st_dev} {s.st_ino} {s.st_size} {s.st_ctime_ns} {s.st_mtime_ns}\n".encode())
    return dict(digest=digest.hexdigest(), files=count, logical_bytes=size)


def _private(slot):
    meta = slot.lstat()
    return (
        stat.S_ISDIR(meta.st_mode)
        and private(slot, meta)
        and {p.name for p in slot.iterdir()} == {"main", "receipt.json"}
    )


def _receipt(slot, source):
    receipt = inside(slot, "receipt.json")
    if not _private(slot) or not receipt.is_file() or receipt.stat().st_size > 4096:
        raise ValueError("untrusted standby")
    r = json.loads(receipt.read_bytes())
    if (
        r["signature"] != _signature(source)
        or _signature(inside(slot, "main")) != r["signature"]
        or type(r["timing"]["import_ms"]) is not int
        or not isinstance(r["seal"], dict)
    ):
        raise ValueError("different environment")
    return r


def _probe(project, *, offline=False):
    import errno
    from tenon import host_resources

    folder = project._workspace(project.environment)
    lock = folder / "lake-manifest.json"
    before = lock.read_bytes()
    try:
        project._run("lake", "env", "lean", "--stdin", cwd=folder, data="import Mathlib\n", offline=offline)
    except (ProofError, OSError) as exc:
        if isinstance(exc, host_resources.Unavailable):
            raise RunError(str(exc)) from exc
        if getattr(exc, "errno", None) in (errno.ENFILE, errno.EMFILE, errno.ENOMEM) or (
            "too many open files" in str(exc).lower()
        ):
            raise RunError("系统文件或内存资源不足，Mathlib 导入中止。请等资源释放后重试") from exc
        raise RunError("Mathlib 导入失败，请检查 Lean 工具链和依赖缓存，或重新选择环境") from exc
    if lock.read_bytes() != before:
        raise RunError("Mathlib 依赖版本发生变化，已取消创建")


def _cpu_ms():
    if os.name == "nt":
        from time import process_time

        return round(1000 * process_time())
    import resource

    # Process-wide deltas (including completed Lake/Git children). These are
    # approximate when the monitor is also handling other requests.
    return round(
        1000
        * sum(
            r.ru_utime + r.ru_stime
            for r in (resource.getrusage(resource.RUSAGE_SELF), resource.getrusage(resource.RUSAGE_CHILDREN))
        )
    )


class Startup:
    def __init__(self, home, progress, previous=None):
        self.home, self.progress = home, progress
        self.previous, self.seal = previous, None
        self.start, self.cpu = monotonic(), _cpu_ms()
        self.metrics = dict(cache="cold", claim_ms=0, copy_ms=0, import_ms=0)
        self.stage = None
        self.step("environment")

    def step(self, stage, *, notify=True):
        elapsed = round((monotonic() - self.start) * 1000)
        if self.stage:
            self.metrics[self.stage + "_ms"] = elapsed - self.metrics["elapsed_ms"]
        self.stage = stage
        self.metrics.update(elapsed_ms=elapsed, cpu_ms=_cpu_ms() - self.cpu)
        if notify and self.progress:
            self.progress(stage, **self.metrics)

    def claim(self, source, dest):
        if self.previous:
            main, seal = self.previous
            self.step("claim")
            try:
                valid = (
                    main.resolve(strict=True) == main
                    and _signature(main) == _signature(source)
                    and _seal(main) == seal
                )
                if valid:
                    _check_packages(source)
                    _check_packages(main)
            except _errors:
                valid = False
            if valid:
                # Keep the live directory untouched until the guarded publish.
                # An empty inventory only needs the three Lake input files.
                dest.mkdir()
                for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                    shutil.copyfile(source / name, dest / name)
                self.seal = seal
                self.metrics.update(cache="existing")
                return True
        slot = _slot(self.home)
        try:
            if (
                slot.is_dir()
                and slot.resolve() == slot
                and _private(slot)
                and slot.stat().st_dev == dest.parent.stat().st_dev
            ):
                self.step("claim")
                # Race-safe across processes. EXDEV or a concurrent winner
                # just takes the normal path, without waiting for a refill.
                with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
                    taken = slot.rename(Path(tmp) / "standby")
                    r = _receipt(taken, source)
                    main = taken / "main"
                    if _seal(main) != r["seal"]:
                        raise ValueError("standby changed")
                    _check_packages(source)
                    _check_packages(main)
                    main.rename(dest)
                self.seal = r["seal"]
                self.metrics.update(cache="warm", precheck_ms=r["timing"]["import_ms"])
                return True
        except RunError:
            # A progress listener can stop a withdrawn commission.
            raise
        except _errors:
            if dest.exists():
                raise
        self.step("copy")
        return False

    def finish(self, project):
        if self.metrics["cache"] == "cold":
            self.step("import")
            _probe(project)
            self.step("seal")
            try:
                self.seal = _seal(project._workspace(project.environment))
            except _errors:
                # A local reuse receipt is optional and never a proof receipt.
                self.seal = None
        self.step("ready")
        self.metrics["environment_ready_ms"] = self.metrics["elapsed_ms"]
        return self.metrics


def status(home):
    """Lightweight polling. Full validation happens after exclusive checkout."""
    home = home_path(home)
    with _guard:
        progress = _active.get(home)
    if progress:
        return progress
    try:
        source = mathlib_environment(home, DEFAULT_TOOLCHAIN, revision=MATHLIB_REVISION)
    except RunError:
        return dict(state="missing")
    try:
        return dict(state="ready", **_receipt(_slot(home), source)["timing"])
    except _errors:
        with _guard:
            return _failures.get(home, dict(state="empty"))


def _cleanup(parent):
    # The producer holds the exclusive lock here. Only remove interrupted
    # private stages with our own marker, never arbitrary sibling folders.
    for folder in parent.glob(".standby-*"):
        info = folder.lstat()
        if stat.S_ISDIR(info.st_mode) and private(folder, info) and (folder / ".tenon-standby").is_file():
            shutil.rmtree(folder)


def warm(home, *, progress=None, background=False):
    """Do not let speculative work compete with queued foreground imports."""
    from tenon import host_resources

    try:
        with host_resources.reserve("setup", timeout=0 if background else 1800, background=background):
            return _warm(home, progress=progress, background=background)
    except host_resources.Unavailable:
        return dict(state="deferred", reason="resources")


def _warm(home, *, progress=None, background=False):
    """Synchronous preparation for one installed system preset. Never install."""
    home = home_path(home)
    try:
        source = mathlib_environment(home, DEFAULT_TOOLCHAIN, revision=MATHLIB_REVISION)
    except RunError:
        return dict(state="missing")
    slot = _slot(home)
    try:
        fd = directory_fd(slot.parent)
    except OSError:
        return dict(state="error")
    locked = False
    try:
        try:
            file_lock(fd, blocking=False)
            locked = True
        except BlockingIOError:
            return dict(state="busy")
        _cleanup(slot.parent)
        if slot.exists():
            try:
                return dict(state="ready", **_receipt(slot, source)["timing"])
            except _errors:
                # Clear only the private disposable copy, never the source.
                if not _private(slot):
                    raise
                shutil.rmtree(slot)

        # Clean abandoned stages first so an interrupted copy cannot keep
        # the worker permanently below its space reserve. APFS can clone
        # artifacts, whereas the portable path copies their full contents.
        if background:
            reserve = (4 if sys.platform == "darwin" else 16) * 1024**3
            if shutil.disk_usage(slot.parent).free < reserve:
                return dict(state="deferred", reason="disk")
            if _memory_pressure()[0] in (2, 4):
                return dict(state="deferred", reason="memory")

        def update(stage, **fields):
            with _guard:
                _active[home] = dict(state="preparing", stage=stage, **fields)
            if progress:
                progress(stage, **fields)

        timer = Startup(home, update)
        with private_stage(slot.parent, ".standby-") as root:
            marker = root / ".tenon-standby"
            marker.touch()
            main = root / "main"
            timer.step("copy")
            copy_workspace(source, main, False)
            copy_pinned_packages(source, main, metrics=timer.metrics if os.name == "nt" else None)
            signature = _signature(main)
            if signature != _signature(source):
                raise ValueError("environment changed")
            project = ProofProject(root, "plan.json", "")
            project.environment = "main"
            project.workspaces = ["main"]
            if background and _memory_pressure()[0] in (2, 4):
                return dict(state="deferred", reason="memory")
            timer.step("import")
            _probe(project, offline=True)
            timer.step("seal")
            _check_packages(main)
            if signature != _signature(main):
                raise ValueError("Lake changed the environment")
            seal = _seal(main)
            timer.metrics.update(files=seal["files"], logical_bytes=seal["logical_bytes"])
            timer.step("ready", notify=False)
            r = dict(signature=signature, seal=seal, timing=timer.metrics)
            (root / "receipt.json").write_text(encode(r), encoding="utf-8")
            marker.unlink()
            root.rename(slot)
        if progress:
            progress("ready", **timer.metrics)
        return dict(state="ready", **timer.metrics)
    except _errors as exc:
        with _guard:
            last = _active.get(home, {})
        return dict(last, state="error", error=type(exc).__name__)
    finally:
        if locked:
            with _guard:
                _active.pop(home, None)
        os.close(fd)


def _background(home):
    # Set priority in a separate process, not on the server that dispatches
    # real work. macOS taskpolicy also lowers disk scheduling priority.
    cmd = [sys.executable, "-B", "-X", "utf8", "-m", "tenon_runtime.mathlib_warm", str(home)]
    if sys.platform == "darwin" and Path("/usr/bin/taskpolicy").exists():
        cmd[:0] = ["/usr/bin/taskpolicy", "-b"]
    result = dict(state="error")
    try:
        # Importing Mathlib can consume several GiB. Yield to proof workers
        # already holding the project lock, including the one that just
        # consumed the standby. No extra scheduler or long-lived lock.
        from .monitor_data import _alive

        for key in run_ids(home):
            try:
                folder = run_path(home, key)
                while _alive(folder):
                    sleep(2)
            except (RunError, OSError):
                continue
        with subprocess.Popen(
            cmd,
            cwd=Path(__file__).resolve().parents[1],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
        ) as proc:
            for line in proc.stdout:
                item = json.loads(line)
                if item["state"] == "preparing":
                    with _guard:
                        _active[home] = item
                else:
                    result = item
    except _errors:
        pass
    finally:
        with _guard:
            _active.pop(home, None)
            if result["state"] in ("error", "deferred"):
                _failures[home] = result


def prewarm(home, *, wait=False):
    """Offline refill after startup or a successful claim. Only detached workers wait."""
    home = home_path(home)
    if status(home)["state"] not in ("empty", "deferred", "error"):
        return False
    with _guard:
        if home in _active:
            return False
        _failures.pop(home, None)
        _active[home] = dict(state="preparing", stage="environment")
    if wait:
        _background(home)
    else:
        threading.Thread(target=_background, args=(home,), name="mathlib-standby", daemon=True).start()
    return True


if __name__ == "__main__":
    if hasattr(os, "nice"):
        os.nice(10)

    def report(stage, **info):
        print(encode(dict(state="preparing", stage=stage, **info)), flush=True)

    print(encode(warm(sys.argv[1], progress=report, background=True)))
