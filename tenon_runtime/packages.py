"""Offline reuse of pinned Lake packages and isolated background builds."""

import hashlib
import json
import os
import platform
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import zipfile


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
    if git(path, "rev-parse", "HEAD") != revision:
        raise ValueError(f"{path.name} 的版本与 Lake 锁文件不符")
    if git(path, "status", "--porcelain", "--untracked-files=normal"):
        raise ValueError(f"{path.name} 有未提交变更")


def copy_artifacts(source, target):
    """Only import Lean artifacts with a corresponding tracked upstream module."""
    modules = {p[:-5] for p in git(target, "ls-files", "-z", "*.lean").split("\0") if p}
    for subdir, extensions in _ARTIFACTS:
        rel = Path(".lake/build") / subdir
        src, dest = source / rel, target / rel
        if not src.is_dir():
            continue
        if src.resolve() != src:
            raise ValueError(f"缓存目录经过外部链接 {src}")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if sys.platform == "darwin" and src.stat().st_dev == dest.parent.stat().st_dev:
            # Copy on write on APFS. A source checkout is never a runtime dependency.
            result = subprocess.run(["cp", "-cRp", str(src), str(dest)], capture_output=True)
            if result.returncode:
                raise ValueError(f"无法复制 {src}。{os.fsdecode(result.stderr)}")
        else:
            shutil.copytree(src, dest, symlinks=True)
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


def export_packages(source, cache, pins):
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
    with tempfile.TemporaryDirectory(dir=cache.parent, prefix=".lake-export-") as tmp:
        staging = Path(tmp).resolve() / "packages"
        staging.mkdir()
        for name, (revision, url) in pins.items():
            src, dest = source / name, staging / name
            check_package(src, revision)
            dest.mkdir()
            # Fetch a single pinned commit from disk to a fresh, independent repository.
            # Do not copy the original git config, reflog, hooks or untracked files.
            git(dest, "init", "-q")
            git(dest, "fetch", "-q", "--no-write-fetch-head", "--depth=1", "--no-tags", str(src), revision)
            git(dest, "checkout", "-q", "--detach", revision)
            git(dest, "remote", "add", "origin", url)
            copy_artifacts(src, dest)
            check_package(dest, revision)
        staging.rename(cache)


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
