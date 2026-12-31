"""Disposable, optimistic Lake build generations. No proof or acceptance data."""

import ctypes
import json
import os
from pathlib import Path
import platform
import shutil
import stat
import sys
from time import monotonic

from tenon.store import Store, file_digest
from .declarations import MODULE, ProofError, StaleCandidate, module_name


def _stamp(path):
    s = path.lstat()
    return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns


def _files(root):
    """Detect replacement even if length and mtime have been preserved."""
    if root.is_symlink() or root.resolve() != root:
        raise ProofError("构建目录经过外部链接")
    if not root.exists():
        return None
    result = {"": _stamp(root)}
    stack = [root]
    while stack:
        for path in stack.pop().iterdir():
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                stack.append(path)
            elif not stat.S_ISREG(mode):
                raise ProofError("构建产物包含非普通文件")
            result[path.relative_to(root).as_posix()] = _stamp(path)
    return result


def _inputs(project):
    inputs = project._inputs(lake_only=True)
    for name, files in inputs.items():
        # Plan edits and journal appends cannot affect Lake. All local Lean sources,
        # toolchain pins, lockfiles and validated package checkouts still participate.
        inputs[name] = {k: v for k, v in files.items() if not k.startswith(".tenon/")}
        path = project._workspace(name) / "lakefile.lean"
        if path.is_file():
            inputs[name][path.name] = file_digest(path)
    env = project._child_environment()
    options = tuple(sorted((k, v) for k, v in env.items() if k.startswith(("LEAN_", "LAKE_", "ELAN_"))))
    tools = []
    for name in ("lean", "lake"):
        path = shutil.which(name, path=env.get("PATH"))
        if path:
            p = Path(path).resolve(strict=True)
            tools.append((str(p), _stamp(p)))
    return sys.platform, platform.machine(), tools, options, inputs


def _install(src, dest):
    """Exchange entire cache directories. Never merge files from two generations."""
    if not dest.exists():
        dest.parent.mkdir(exist_ok=True)
        src.rename(dest)
        return
    if sys.platform == "linux":
        proc = ctypes.CDLL(None, use_errno=True)
        result = proc.renameat2(-100, os.fsencode(src), -100, os.fsencode(dest), 2)  # RENAME_EXCHANGE
    elif sys.platform == "darwin":
        proc = ctypes.CDLL(None, use_errno=True)
        result = proc.renamex_np(os.fsencode(src), os.fsencode(dest), 2)  # RENAME_SWAP
    else:
        raise OSError("atomic directory exchange unavailable")
    if result:
        code = ctypes.get_errno()
        raise OSError(code, os.strerror(code))


def supported(folder):
    if not (folder / ".lake/build").exists():
        return True
    symbol = {"linux": "renameat2", "darwin": "renamex_np"}.get(sys.platform)
    return bool(symbol and hasattr(ctypes.CDLL(None), symbol))


def _complete(folder, module):
    path = folder / ".lake/build/lib/lean" / Path(*module.split("."))
    trace, binary = path.with_suffix(".trace"), path.with_suffix(".olean")
    try:
        key = json.loads(trace.read_bytes())["depHash"]
        return (isinstance(key, str) and bool(key) and not trace.is_symlink()
                and not binary.is_symlink() and binary.is_file() and binary.stat().st_size > 0)
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        return False


def cold_modules(folder):
    """Select only committed declarations, never a draft or a plan reservation."""
    if not (folder / ".tenon/nodes.json").is_file():
        return []
    _, nodes = Store(folder).load()
    modules = set()
    for node in nodes:
        if node.status != "fully_verified" or node.kind == "blueprint" or not node.lean_file:
            continue
        mod = module_name(node.lean_file)
        if (MODULE.fullmatch(mod) and node.lean_file == mod.replace(".", "/") + ".lean"
                and (folder / node.lean_file).is_file() and not _complete(folder, mod)):
            modules.add(mod)
    return sorted(modules)


class Generation:
    """Only the supervisor can publish. A full Lake build and audit still run on every submission."""

    def __init__(self, project, name, root):
        self.start = monotonic()
        self.name = name
        self.dest = project._workspace(name) / ".lake/build"
        self.previous = _files(self.dest)
        self.copy = project._snapshot(root)
        self.copy.background_cache = getattr(project, "background_cache", None)
        self.folder = self.copy._workspace(name)
        self.src = self.folder / ".lake/build"
        self.output = None

    def build(self, action, *, required=()):
        self.inputs = _inputs(self.copy)
        before = _files(self.src) or {}
        result = action(self.copy)
        if self.inputs != _inputs(self.copy):
            raise StaleCandidate("构建期间快照输入发生变化")
        if any(not _complete(self.folder, module) for module in required):
            raise ProofError("预构建未生成完整的模块产物")
        self.output = _files(self.src) or {}
        touched = [k for k, v in self.output.items() if k.endswith(".olean") and v != before.get(k)]
        self.changed = len(touched)
        return result

    def publish(self, project):
        if project.cancel and project.cancel():
            raise ProofError("构建已取消")
        if self.output is None or self.inputs != _inputs(project) or self.previous != _files(self.dest):
            raise StaleCandidate("构建期间工作区输入或产物已变化")
        if self.output != (_files(self.src) or {}):
            raise StaleCandidate("预构建产物在发布前已变化")
        if self.output:
            _install(self.src, self.dest)
        return dict(changed_oleans=self.changed, generation_ms=round((monotonic() - self.start) * 1000))
