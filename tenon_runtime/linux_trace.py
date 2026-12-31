"""Server-only Lean path tracing. Never activate this for arbitrary Lake work."""

from contextlib import contextmanager
from contextvars import ContextVar
import ctypes as c
import errno
import os
from pathlib import Path
from platform import machine
import stat
import sys
import tempfile
import threading

from .state import RunError

PATH_REQUEST = ContextVar("axiom_path_request", default=False)
_BWRAP = Path("/usr/bin/bwrap")
_LIMIT = Path("/usr/bin/prlimit")
_LIB = Path("/usr/lib/x86_64-linux-gnu/libseccomp.so.2")
_GATE = threading.BoundedSemaphore(1)
_MAX_OUTPUT = 192 << 20


def _trusted(p):
    target = p.resolve(strict=True)
    s = target.stat()
    return (
        target.is_relative_to("/usr")
        and stat.S_ISREG(s.st_mode)
        and s.st_uid == 0
        and not (s.st_mode & (stat.S_IWGRP | stat.S_IWOTH | stat.S_ISUID | stat.S_ISGID))
    )


def available():
    try:
        return (
            sys.platform == "linux"
            and machine() == "x86_64"
            and os.geteuid() != 0
            and all(_trusted(p) for p in (_BWRAP, _LIMIT, _LIB))
            and all(os.access(p, os.X_OK) for p in (_BWRAP, _LIMIT))
        )
    except (OSError, RuntimeError):
        return False


class _Arg(c.Structure):
    _fields_ = [("index", c.c_uint), ("op", c.c_int), ("mask", c.c_uint64), ("value", c.c_uint64)]


def _filter(fd):
    """Compile in the trusted parent. No preexec_fn in the multithreaded panel."""
    lib = c.CDLL(str(_LIB))
    lib.seccomp_init.argtypes = [c.c_uint32]
    lib.seccomp_init.restype = c.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes = [c.c_char_p]
    lib.seccomp_rule_add_array.argtypes = [c.c_void_p, c.c_uint32, c.c_int, c.c_uint, c.POINTER(_Arg)]
    lib.seccomp_export_bpf.argtypes = [c.c_void_p, c.c_int]
    lib.seccomp_release.argtypes = [c.c_void_p]
    lib.seccomp_release.restype = None
    ctx = lib.seccomp_init(0x7FFF0000)  # SCMP_ACT_ALLOW
    if not ctx:
        raise OSError("seccomp init")

    def deny(name, code=errno.EPERM, arg=None):
        nr = lib.seccomp_syscall_resolve_name(name.encode("ascii"))
        if nr < 0 or lib.seccomp_rule_add_array(
            ctx, 0x00050000 | code, nr, int(arg is not None), c.byref(arg) if arg is not None else None
        ):
            raise OSError("seccomp rule")

    try:
        for name in (
            "socket socketpair connect bind listen accept accept4 sendto sendmsg sendmmsg "
            "fork vfork setns unshare mount umount2 pivot_root move_mount open_tree fsopen "
            "fsmount mount_setattr ptrace bpf keyctl add_key request_key perf_event_open "
            "process_vm_readv process_vm_writev pidfd_getfd io_uring_setup userfaultfd "
            "open_by_handle_at kexec_load init_module finit_module delete_module "
            "link linkat symlink symlinkat mknod mknodat"
        ).split():
            deny(name)
        # glibc may retry with clone(). Only ordinary threads are permitted.
        deny("clone3", errno.ENOSYS)
        deny("clone", arg=_Arg(0, 7, 0x00010000, 0))  # MASKED_EQ, CLONE_THREAD absent
        for flag in (0x20000, 0x02000000, 0x04000000, 0x08000000, 0x10000000, 0x20000000, 0x40000000):
            deny("clone", arg=_Arg(0, 7, flag, flag))
        if lib.seccomp_export_bpf(ctx, fd) or not os.fstat(fd).st_size:
            raise OSError("seccomp export")
        os.lseek(fd, 0, os.SEEK_SET)
    finally:
        lib.seccomp_release(ctx)


def _directory(path):
    if (
        not path.is_absolute()
        or path.resolve(strict=True) != path
        or not path.is_dir()
        or path == Path("/")
        or ":" in str(path)
    ):
        raise ValueError("invalid trace directory")
    return str(path)


def _command(stage, tool, deps, args, output, fd):
    lean = tool / "bin/lean"
    binary = str(lean)
    if not PATH_REQUEST.get() or not available() or lean.resolve(strict=True) != lean:
        raise ValueError("trace backend unavailable")
    work = _directory(stage)
    library = _directory(tool / "lib")
    if stage.stat().st_uid != os.geteuid() or stage.stat().st_mode & 0o077:
        raise ValueError("nonprivate staging area")
    cmd = [
        str(_LIMIT),
        "--as=21474836480",
        "--cpu=165",
        "--core=0",
        "--nofile=512",
        "--nproc=256",
        "--fsize=134217728",
        "--",
        str(_BWRAP),
        "--unshare-all",
        "--unshare-user",
        "--unshare-net",
        "--unshare-pid",
        "--new-session",
        "--die-with-parent",
        "--cap-drop",
        "ALL",
        "--clearenv",
        "--seccomp",
        str(fd),
        "--ro-bind",
        "/usr/lib/x86_64-linux-gnu",
        "/usr/lib/x86_64-linux-gnu",
        "--ro-bind",
        "/usr/lib64",
        "/usr/lib64",
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib64",
        "/lib64",
        "--proc",
        "/proc",
        "--remount-ro",
        "/proc",
        "--dev",
        "/dev",
        "--remount-ro",
        "/dev",
        "--ro-bind",
        binary,
        binary,
        "--ro-bind",
        library,
        library,
        "--ro-bind",
        work,
        work,
    ]
    for path in dict.fromkeys(deps):
        d = _directory(path)
        if path in (tool / "lib/lean", stage / "checked"):
            continue
        if path.parts[-4:] != (".lake", "build", "lib", "lean"):
            raise ValueError("not a Lean library")
        cmd.extend(["--ro-bind", d, d])
    if output is not None:
        out = _directory(output)
        if output.parent != stage or output.stat().st_mode & 0o077 or any(output.iterdir()):
            raise ValueError("not an empty scratch directory")
        cmd.extend(["--bind", out, out])
    env = {
        "PATH": str(tool / "bin"),
        "LEAN_PATH": os.pathsep.join(map(str, deps)),
        "HOME": work,
        "TMPDIR": work,
        "LANG": "C.UTF-8",
        "LEAN_NUM_THREADS": "2",
    }
    for k, value in env.items():
        cmd.extend(["--setenv", k, value])
    cmd.extend(["--chdir", work, "--remount-ro", "/", "--", binary, "-j2", *args])
    return cmd


def _check_files(output):
    total = 0
    if output is None:
        return
    with os.scandir(output) as files:
        for count, entry in enumerate(files, 1):
            try:
                s = entry.stat(follow_symlinks=False)
            except FileNotFoundError:
                continue
            total += s.st_size
            if count > 32 or not stat.S_ISREG(s.st_mode) or s.st_nlink != 1 or total > _MAX_OUTPUT:
                raise RunError("隔离编译输出超限")


@contextmanager
def launch(stage, tool, deps, args, output, check, unavailable):
    if not PATH_REQUEST.get() or not available():
        raise unavailable("隔离工具不可用", reason="sandbox")
    if not _GATE.acquire(blocking=False):
        raise unavailable("已有隔离核验正在执行", reason="busy")
    try:
        with tempfile.TemporaryFile() as profile:
            try:
                _filter(profile.fileno())
                cmd = _command(stage, tool, deps, args, output, profile.fileno())
            except (ValueError, OSError, AttributeError, RuntimeError) as exc:
                raise unavailable("无法建立强制隔离策略", reason="sandbox") from exc

            def poll():
                if check:
                    check()
                _check_files(output)

            poll()
            yield cmd, (profile.fileno(),), poll
            poll()
    finally:
        _GATE.release()
