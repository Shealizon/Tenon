"""Native locks, handoff and ownership shared by the CLI, supervisor and tools."""

from contextlib import contextmanager
import ntpath
import os
from pathlib import Path, PureWindowsPath
import secrets
import shutil
import signal
import subprocess
import tempfile

if os.name == "nt":
    from . import _win32
else:
    import fcntl


# A detached venv redirector can give the real python.exe a fresh console.
# Keep a separate process group with an invisible console that children inherit.
BACKGROUND_FLAGS = getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0) | getattr(
    subprocess, "CREATE_NO_WINDOW", 0
)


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


def extended_path(parent):
    """Opt in to long paths for local copies and cleanup, without changing stored paths.

    Use only for an already validated, absolute directory. Keep ordinary paths
    for Git, Lake, persisted configuration and project identity comparisons.
    """
    if not isinstance(parent, PureWindowsPath) or not parent.is_absolute() or ".." in parent.parts:
        return parent
    path = str(parent)
    if path.startswith(("\\\\?\\", "\\\\.\\")):
        return parent
    return "\\\\?\\UNC\\" + path[2:] if path.startswith("\\\\") else "\\\\?\\" + path


def open_local(path, flags, mode=0o600):
    """Open a local file without following a final symlink or blocking on a pipe."""
    if os.name == "nt":
        return _win32.open_file(path, flags)
    return os.open(path, flags | os.O_NOFOLLOW | os.O_NONBLOCK, mode)


def private_dir(path, *, parents=False, exist_ok=True):
    """Create Tenon storage without changing permissions on existing objects."""
    try:
        if os.name == "nt":
            _win32.mkdir(path)
        else:
            # Path.mkdir(parents=True) only applies mode to the last component.
            path.mkdir(mode=0o700, exist_ok=exist_ok)
    except FileNotFoundError:
        if not parents or path.parent == path:
            raise
        private_dir(path.parent, parents=True)
        private_dir(path, exist_ok=exist_ok)
    except FileExistsError:
        if os.name != "nt" or not exist_ok or not path.is_dir() or path.lstat().st_file_attributes & 0x400:
            raise


@contextmanager
def private_stage(parent, prefix):
    """An isolated staging directory, optionally renamed into place by its caller."""
    folder = parent / (prefix + secrets.token_hex(10))
    private_dir(folder, exist_ok=False)
    try:
        yield folder
    finally:
        if folder.exists():
            shutil.rmtree(folder)


def private_tempfile():
    """Anonymous worker input, removed on last close even after process handoff."""
    if os.name != "nt":
        return tempfile.TemporaryFile()
    path = Path(tempfile.gettempdir()) / ("tenon-" + secrets.token_hex(16))
    fd = _win32.open_file(path, os.O_CREAT | os.O_EXCL | os.O_RDWR, temporary=True)
    return os.fdopen(fd, "w+b")


@contextmanager
def private_output(path, *, text=False):
    """Atomically publish a new private file in the same directory."""
    tmp = path.with_name(".tenon-" + secrets.token_hex(16))
    fd = open_local(tmp, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
    try:
        with os.fdopen(
            fd, "w" if text else "wb", encoding="utf-8" if text else None, newline="\n" if text else None
        ) as out:
            if not private(fd):
                raise PermissionError("Private storage required")
            yield out
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def write_private(path, data):
    with private_output(path) as out:
        out.write(data)


def unlinked(fd):
    if os.name == "nt":
        return _win32.delete_pending(fd)
    return not os.fstat(fd).st_nlink


def file_change_token(fd, info):
    """Opaque change stamp for an open file. None means caches must be bypassed."""
    if os.name != "nt":
        return info.st_ctime_ns
    # Windows st_ctime can be the creation time, unchanged by in-place edits.
    try:
        return _win32.change_time(fd)
    except OSError:
        return None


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


def _hold_managed_core():
    """Keep a shared lease across panels and detached workers using this managed build."""
    root = Path(__file__).resolve().parents[1]
    if root.parent.name != "core" or len(root.name) != 20:
        return None
    try:
        lease = os.fdopen(open_local(root / ".lease", os.O_RDONLY), "rb")
    except FileNotFoundError:
        return None  # A pre-lease installation is never collected.
    try:
        file_lock(lease, shared=True, blocking=False)
        return lease
    except BaseException:
        lease.close()
        raise


_managed_core_lease = _hold_managed_core()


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


def local_file_stat(path):
    """Get fresh, non-following file metadata comparable with an open reader."""
    if os.name != "nt":
        return path.lstat()
    # On Windows path.stat() and fstat() can report different ctimes. Open
    # the path again so a replacement still has a distinct file identity.
    fd = open_local(path, os.O_RDONLY)
    try:
        return os.fstat(fd)
    finally:
        os.close(fd)
