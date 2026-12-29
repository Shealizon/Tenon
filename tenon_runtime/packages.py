"""Offline reuse of pinned Lake packages and isolated background builds."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from time import perf_counter_ns
import zipfile

from tenon.portable import extended_path


_FILTER_FIRST = sys.platform == "win32"
_ARTIFACTS = (
    ("lib/lean", ("trace", "olean", "olean.private", "olean.server", "ilean", "ir", "ir.sig")),
    ("ir", ("c",)),
)


def git(folder, *args):
    # Never inherit a caller's index, object directory, worktree or remote transport.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(
        GIT_OPTIONAL_LOCKS="0",
        GIT_ALLOW_PROTOCOL="file",
        GIT_TERMINAL_PROMPT="0",
        GIT_CONFIG_NOSYSTEM="1",
        GIT_CONFIG_GLOBAL=os.devnull,
        GIT_NO_LAZY_FETCH="1",
    )
    proc = subprocess.run(
        ["git", "-C", str(folder), *args],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        stdin=subprocess.DEVNULL,
    )
    if proc.returncode:
        raise ValueError(f"{folder.name} 的本地 Git 依赖不可用。{proc.stderr.strip()}")
    return proc.stdout.strip()


def check_package(path, revision):
    if path.is_symlink() or not (path / ".git").is_dir() or (path / ".git").is_symlink():
        raise ValueError(f"依赖目录必须是独立检出 {path}")
    # One process and one consistent index read for the commit and worktree.
    lines = git(path, "status", "--porcelain=v2", "--branch", "--no-ahead-behind",
                "--untracked-files=normal").splitlines()
    heads = [line.removeprefix("# branch.oid ") for line in lines if line.startswith("# branch.oid ")]
    if heads != [revision] or not revision or revision == "(initial)":
        raise ValueError(f"{path.name} 的版本与 Lake 锁文件不符")
    if any(not line.startswith("# ") for line in lines):
        raise ValueError(f"{path.name} 有未提交变更")


def _copy_selected(src, dest, modules, extensions, stats):
    """One Windows pass, to a new private tree. Reject junctions as well as symlinks."""
    def visit(folder, output, prefix):
        output.mkdir()
        with os.scandir(folder) as entries:
            for entry in entries:
                info = entry.stat(follow_symlinks=False)
                if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT:
                    raise ValueError("依赖构建目录含链接或重解析点")
                if stat.S_ISDIR(info.st_mode):
                    visit(Path(entry.path), output / entry.name, prefix + entry.name + "/")
                    continue
                if not stat.S_ISREG(info.st_mode):
                    raise ValueError("依赖构建目录含非常规文件")
                stem, _, kind = entry.name.partition(".")
                if prefix + stem not in modules or kind.removesuffix(".hash") not in extensions:
                    stats["skipped"] += 1
                    continue
                start = perf_counter_ns()
                copied = output / entry.name
                shutil.copy2(entry.path, copied, follow_symlinks=False)
                result = copied.lstat()
                if (
                    not stat.S_ISREG(result.st_mode)
                    or result.st_nlink != 1
                    or result.st_size != info.st_size
                    or getattr(result, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
                ):
                    raise ValueError("依赖构建产物副本异常")
                stats["write_ns"] += perf_counter_ns() - start
                stats["copied"] += 1
                stats["bytes"] += info.st_size

    visit(src, dest, "")


def copy_artifacts(source, target, *, stats=None):
    """Only import Lean artifacts with a corresponding tracked upstream module."""
    if stats is None:
        stats = {}
    start = perf_counter_ns()
    stats.update(copied=0, skipped=0, bytes=0, write_ns=0)
    modules = {p[:-5] for p in git(target, "ls-files", "-z", "*.lean").split("\0") if p}
    for subdir, extensions in _ARTIFACTS:
        rel = Path(".lake/build") / subdir
        src, dest = source / rel, target / rel
        if not src.is_dir():
            continue
        if src.resolve() != src:
            raise ValueError(f"缓存目录经过外部链接 {src}")
        if _FILTER_FIRST and dest.parent.resolve() != dest.parent:
            raise ValueError("依赖构建目标经过外部链接")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if _FILTER_FIRST:
            # Keep V5's long-path handling for the full recursive I/O pass.
            # Validation and Git continue to use ordinary, canonical paths.
            _copy_selected(Path(extended_path(src)), Path(extended_path(dest)), modules, extensions, stats)
            continue
        if sys.platform == "darwin" and src.stat().st_dev == dest.parent.stat().st_dev:
            # Copy on write on APFS. A source checkout is never a runtime dependency.
            result = subprocess.run(["cp", "-cRp", str(src), str(dest)], capture_output=True)
            if result.returncode:
                raise ValueError(f"无法复制 {src}。{os.fsdecode(result.stderr)}")
        else:
            # Staging adds another directory to deep Mathlib module paths.
            dest = Path(extended_path(dest))
            shutil.copytree(extended_path(src), dest, symlinks=True)
        for directory, folders, files in os.walk(dest):
            base = Path(directory)
            prefix = base.relative_to(dest).as_posix()
            for folder in folders:
                if (base / folder).is_symlink():
                    raise ValueError(f"依赖构建目录含链接 {folder}")
            for name in files:
                stem, _, kind = name.partition(".")
                module = stem if prefix == "." else prefix + "/" + stem
                if module not in modules or kind.removesuffix(".hash") not in extensions:
                    (base / name).unlink()
                elif (base / name).is_symlink():
                    raise ValueError(f"依赖构建产物含链接 {name}")

    if _FILTER_FIRST:
        stats["filter_ns"] = perf_counter_ns() - start - stats["write_ns"]


def export_packages(source, cache, pins, *, metrics=None):
    """Create the entire cache atomically, or reuse exactly the same pins."""
    if cache.is_symlink():
        raise ValueError("缓存目录不能是符号链接")
    cache = cache.resolve()
    if cache.exists() and any(cache.iterdir()):
        if {p.name for p in cache.iterdir()} != set(pins):
            raise ValueError("缓存包含锁文件以外的目录或缺少依赖")
        for name, (revision, _) in pins.items():
            check_package(cache / name, revision)
        return
    cache.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=extended_path(cache.parent), prefix=".lake-export-") as tmp:
        staging = cache.parent / Path(tmp).name / "packages"
        staging.mkdir()
        entries = list(pins.items())
        names = {name.casefold() for name in pins}
        # Only independent, validated children of the private staging directory
        # can overlap. Never publish while a copy or a verification is pending.
        if any(not name or name in (".", "..") or Path(name).name != name for name in pins):
            raise ValueError("无效的依赖目录名")
        if _FILTER_FIRST and len(names) != len(pins):
            raise ValueError("依赖名称大小写冲突")
        stats_rows = [dict(index=i + 1, filter_first=_FILTER_FIRST) for i in range(len(entries))]
        parallel = _FILTER_FIRST and len(entries) > 1

        def export(index):
            name, (revision, url) = entries[index]
            src, dest = source / name, staging / name
            stats = stats_rows[index]
            start = perf_counter_ns()
            check_package(src, revision)
            checkout = perf_counter_ns()
            stats["source_check_ns"] = checkout - start
            dest.mkdir()
            # Fetch a single pinned commit from disk to a fresh, independent repository.
            # Do not copy the original git config, reflog, hooks or untracked files.
            git(dest, "init", "-q")
            git(dest, "fetch", "-q", "--no-write-fetch-head", "--depth=1", "--no-tags", str(src), revision)
            git(dest, "checkout", "-q", "--detach", revision)
            git(dest, "remote", "add", "origin", url)
            artifacts = perf_counter_ns()
            stats["checkout_ns"] = artifacts - checkout
            copy_artifacts(src, dest, stats=stats)
            verify = perf_counter_ns()
            stats["artifacts_ns"] = verify - artifacts
            check_package(dest, revision)
            stats["target_check_ns"] = perf_counter_ns() - verify

        before = perf_counter_ns()
        try:
            if parallel:
                with ThreadPoolExecutor(max_workers=2) as pool:
                    for _ in pool.map(export, range(len(entries))):
                        pass
            else:
                for i in range(len(entries)):
                    export(i)
            staging.rename(cache)
        finally:
            if metrics is not None:
                metrics.setdefault("package_steps", []).extend(stats_rows)
                metrics["package_wall_ns"] = perf_counter_ns() - before
                metrics["package_workers"] = 2 if parallel else 1
                metrics["checked_packages"] = sum("target_check_ns" in r for r in stats_rows)


def _background_inputs(roots, config, request):
    inputs, outputs = [], {}
    for name, root in sorted(roots.items()):
        for directory, dirs, files in os.walk(root):
            base = Path(directory)
            dirs[:] = [d for d in dirs if not d.startswith(".") and base / d not in roots.values()]
            for file in files:
                if file not in config and not file.endswith(".lean"):
                    continue
                path = base / file
                rel = path.relative_to(root)
                inputs.append((name, rel.as_posix(), hashlib.sha256(path.read_bytes()).hexdigest()))
                if file in config:
                    continue
                for folder, extensions in _ARTIFACTS:
                    for ext in extensions:
                        for suffix in ("", ".hash"):
                            part = Path(folder) / rel.with_suffix("." + ext + suffix)
                            outputs[name + "/" + str(part)] = (root, part)
    key = [sys.platform, platform.machine(), request, sorted(inputs)]
    return hashlib.sha256(json.dumps(key).encode()).hexdigest(), outputs


def _restore(archive, outputs):
    # Only materialize paths derived from current sources. Finish all CRC
    # checks before publishing any files to the fresh workspace.
    with tempfile.TemporaryDirectory(dir=archive.parent) as tmp, zipfile.ZipFile(archive) as z:
        staged = {}
        for entry in z.infolist():
            root, part = outputs[entry.filename]
            build = staged.setdefault(root, Path(tmp) / str(len(staged)))
            dest = build / part
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(entry) as src, dest.open("xb") as out:
                shutil.copyfileobj(src, out)
        for root, build in staged.items():
            dest = root / ".lake/build"
            if dest.resolve() != dest:
                raise ValueError("缓存目标经过外部链接")
            dest.parent.mkdir(exist_ok=True)
            build.rename(dest)


def _publish(archive, outputs):
    archive.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=archive.parent) as tmp:
        stage = Path(tmp) / "build.zip"
        with zipfile.ZipFile(stage, "w") as z:
            for name, (root, part) in outputs.items():
                path = root / ".lake/build" / part
                if not path.is_file():
                    continue
                if path.resolve() != path:
                    raise ValueError("背景构建产物经过外部链接")
                if path.suffix == ".trace":
                    trace = json.loads(path.read_bytes())
                    # Keep Lake's dependency hashes, not logs or old paths.
                    if not isinstance(trace, dict) or "depHash" not in trace:
                        return False
                    trace.pop("log", None)
                    trace.pop("inputs", None)
                    z.writestr(name, json.dumps(trace))
                else:
                    z.write(path, name)
        if z.filelist:
            stage.replace(archive)
            return True
    return False


def build_background(cache, roots, config, request, build):
    """Only the first pre-proof build can seed the cache. Always run Lake."""
    errors = (OSError, ValueError, KeyError, RuntimeError, zipfile.BadZipFile, EOFError)
    key, hit = None, False
    try:
        if cache.resolve() == cache and all(
            not (r / ".tenon").exists()
            and not (r / ".lake/build").exists()
            and (r / "lean-toolchain").is_file()
            and (r / "lake-manifest.json").is_file()
            for r in roots.values()
        ):
            key, outputs = _background_inputs(roots, config, request)
            archive = cache / (key + ".zip")
            if archive.is_file() and not archive.is_symlink():
                _restore(archive, outputs)
                hit = True
    except errors:
        pass
    build()
    if hit:
        return "hit"
    try:
        if key and outputs and key == _background_inputs(roots, config, request)[0]:
            if _publish(archive, outputs):
                return "miss"
    except errors:
        pass
    return "skip"
