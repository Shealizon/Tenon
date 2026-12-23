"""Native locks, handoff and ownership shared by the CLI, supervisor and tools."""

from contextlib import contextmanager
import ntpath
import os
from pathlib import Path, PureWindowsPath
import signal
import subprocess

if os.name == "nt":
    from . import _win32
else:
    import fcntl


def relative_path(name):
    """Reject rooted paths, drive-relative names, devices and NTFS streams."""
    path = name if isinstance(name, PureWindowsPath) else Path(name)
    if path.anchor:
        return False
    if not isinstance(path, PureWindowsPath):
        return True
    if hasattr(ntpath, "isreserved"):
        return not ntpath.isreserved(path)
    return not any(
        ":" in p or p.endswith((" ", ".")) or PureWindowsPath(p).is_reserved()
        for p in path.parts
        if p != ".."
    )


def open_local(path, flags, mode=0o600):
    """Open a local file without following a final symlink or blocking on a pipe."""
    if os.name == "nt":
        return _win32.open_file(path, flags)
    return os.open(path, flags | os.O_NOFOLLOW | os.O_NONBLOCK, mode)


def unlinked(fd):
    if os.name == "nt":
        return _win32.delete_pending(fd)
    return not os.fstat(fd).st_nlink


def user_id():
    if os.name == "nt":
        return _win32.user_id()
    return os.getuid()


def owned(path, info=None):
    if os.name == "nt":
        return _win32.check_owner(path, private=False)
    info = info or (os.fstat(path) if isinstance(path, int) else os.stat(path))
    return info.st_uid == os.getuid()


def private(path, info=None):
    if os.name == "nt":
        return _win32.check_owner(path, private=True)
    info = info or (os.fstat(path) if isinstance(path, int) else os.stat(path))
    return owned(path, info) and not info.st_mode & 0o077


def file_lock(fd, *, shared=False, blocking=True):
    """Released by close. A separate lock byte never interferes with file data."""
    if os.name == "nt":
        return _win32.file_lock(fd if isinstance(fd, int) else fd.fileno(), shared, blocking)
    flags = fcntl.LOCK_SH if shared else fcntl.LOCK_EX
    fcntl.flock(fd, flags if blocking else flags | fcntl.LOCK_NB)


def directory_fd(path):
    """Use an explicit lock file where directories cannot take advisory locks."""
    if os.name == "nt":
        return open_local(path / ".tenon.lock", os.O_CREAT | os.O_RDWR)
    return os.open(path, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)


def lease_fd(path, *, probe=False):
    """An exclusive reservation survives the parent's close and a worker handoff.

    On Windows, the inherited file object carries its sharing mode, unlike a
    byte-range lock. Readers of live progress use open_local(), not a probe.
    """
    flags = os.O_RDONLY if probe else os.O_CREAT | os.O_RDWR
    if os.name == "nt":
        return _win32.open_file(path, flags, reserve=True)
    fd = open_local(path, flags)
    try:
        file_lock(fd, shared=probe, blocking=False)
        return fd
    except BaseException:
        os.close(fd)
        raise


@contextmanager
def handoff(fd):
    """Only the requested lease may cross a worker process boundary."""
    if os.name != "nt":
        yield fd, dict(pass_fds=(fd,) if fd is not None else ())
    elif fd is None:
        yield None, {}
    else:
        import msvcrt

        dup = os.dup(fd)
        try:
            handle = msvcrt.get_osfhandle(dup)
            os.set_handle_inheritable(handle, True)
            startup = subprocess.STARTUPINFO(lpAttributeList={"handle_list": [handle]})
            yield handle, dict(startupinfo=startup, close_fds=True)
        finally:
            os.close(dup)


def received(fd):
    if os.name == "nt":
        import msvcrt

        os.set_handle_inheritable(fd, False)
        return msvcrt.open_osfhandle(fd, os.O_RDWR | os.O_BINARY | os.O_NOINHERIT)
    return fd


def alive(pid):
    # os.kill(pid, 0) would terminate a Windows process.
    if not isinstance(pid, int) or not 0 < pid < 2**32:
        return False
    if os.name == "nt":
        return _win32.running(pid)
    try:
        os.kill(pid, 0)
        return True
    except (OSError, OverflowError):
        return False


def kill_tree(proc):
    if os.name == "nt":
        if proc.poll() is None:
            _win32.stop_tree(proc)
    else:
        os.killpg(proc.pid, signal.SIGKILL)


def mount_directory(source, destination):
    """Only for validated, temporary local Lake mounts. No developer mode needed."""
    if os.name == "nt":
        import _winapi

        _winapi.CreateJunction(str(source), str(destination))
    else:
        destination.symlink_to(source, target_is_directory=True)
