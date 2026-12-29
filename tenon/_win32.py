"""Windows file leases, NT ownership and process control. Loaded only on Windows."""

from contextlib import contextmanager
import ctypes as c
from ctypes.wintypes import BOOL, DWORD, HANDLE, LPCWSTR
import errno
from functools import lru_cache
import hashlib
import msvcrt
import os
import subprocess


_kernel = c.WinDLL("kernel32", use_last_error=True)
_security = c.WinDLL("advapi32", use_last_error=True)
P = c.c_void_p
OUT = c.POINTER(P)


def _api(lib, name, result, *args):
    func = getattr(lib, name)
    func.restype, func.argtypes = result, args
    return func


_create = _api(_kernel, "CreateFileW", HANDLE, LPCWSTR, DWORD, DWORD, P, DWORD, DWORD, HANDLE)
_mkdir = _api(_kernel, "CreateDirectoryW", BOOL, LPCWSTR, P)
_sid_text = _api(_security, "ConvertSidToStringSidW", BOOL, P, OUT)
_descriptor = _api(
    _security, "ConvertStringSecurityDescriptorToSecurityDescriptorW", BOOL, LPCWSTR, DWORD, OUT, P
)
_close = _api(_kernel, "CloseHandle", BOOL, HANDLE)
_info = _api(_kernel, "GetFileInformationByHandleEx", BOOL, HANDLE, DWORD, P, DWORD)
_lock = _api(_kernel, "LockFileEx", BOOL, HANDLE, DWORD, DWORD, DWORD, DWORD, P)
_peek = _api(_kernel, "PeekNamedPipe", BOOL, HANDLE, P, DWORD, P, P, P)
_process = _api(_kernel, "OpenProcess", HANDLE, DWORD, BOOL, DWORD)
_wait = _api(_kernel, "WaitForSingleObject", DWORD, HANDLE, DWORD)
_system = _api(_kernel, "GetSystemDirectoryW", DWORD, c.c_wchar_p, DWORD)
_free = _api(_kernel, "LocalFree", P, P)
_token = _api(_security, "OpenProcessToken", BOOL, HANDLE, DWORD, OUT)
_tokeninfo = _api(_security, "GetTokenInformation", BOOL, HANDLE, DWORD, P, DWORD, P)
_size = _api(_security, "GetLengthSid", DWORD, P)
_security_info = _api(_security, "GetSecurityInfo", DWORD, HANDLE, DWORD, DWORD, OUT, OUT, OUT, OUT, OUT)
_ace = _api(_security, "GetAce", BOOL, P, DWORD, OUT)
_known = _api(_security, "IsWellKnownSid", BOOL, P, DWORD)


class _Overlapped(c.Structure):
    _fields_ = [("internal", P), ("high", P), ("offset", DWORD), ("upper", DWORD), ("event", HANDLE)]


def file_lock(fd, shared, blocking):
    # Reserve one byte far beyond the contents, including for an empty file.
    flags = (0 if shared else 2) | (0 if blocking else 1)
    where = _Overlapped(upper=1 << 29)
    if not _lock(msvcrt.get_osfhandle(fd), flags, 0, 1, 0, c.byref(where)):
        code = c.get_last_error()
        if code == 33:  # ERROR_LOCK_VIOLATION
            raise BlockingIOError(errno.EAGAIN, "File is busy")
        raise c.WinError(code)


class _SecurityAttributes(c.Structure):
    _fields_ = [("length", DWORD), ("descriptor", P), ("inherit", BOOL)]


@lru_cache(maxsize=1)
def _private_attributes():
    # Elevated SSH tokens can default to a group owner. Set the actual user
    # and a protected DACL at creation, without changing the token or parent.
    text, descriptor, size = P(), P(), DWORD()
    if not _sid_text(_sid(), c.byref(text)):
        raise c.WinError(c.get_last_error())
    try:
        user = c.wstring_at(text)
    finally:
        _free(text)
    sddl = f"O:{user}D:P(A;OICI;FA;;;{user})(A;OICI;FA;;;SY)(A;OICI;FA;;;BA)"
    if not _descriptor(sddl, 1, c.byref(descriptor), c.byref(size)):
        raise c.WinError(c.get_last_error())
    try:
        # Keep the self-relative descriptor alive with the cached attributes.
        data = c.create_string_buffer(c.string_at(descriptor, size.value))
        return _SecurityAttributes(c.sizeof(_SecurityAttributes), c.cast(data, P), False)
    finally:
        _free(descriptor)


def mkdir(path):
    if not _mkdir(os.fspath(path), c.byref(_private_attributes())):
        raise c.WinError(c.get_last_error())


def _open(path, access, creation, *, reserve=False, directory=False, temporary=False, pin=False):
    # OPEN_REPARSE_POINT prevents following a final symlink. Allow deletion for
    # atomic replace and unlinked Pilot tickets. A reservation denies new writers.
    share = 1 if pin else 5 if reserve else 7
    flags = 0x00200000 | (0x02000000 if directory else 0)
    if temporary:
        flags |= 0x04000000  # FILE_FLAG_DELETE_ON_CLOSE
        access |= 0x10000  # DELETE
    # OPEN_EXISTING needs no attributes. OPEN_ALWAYS ignores them for existing files.
    attrs = None if creation == 3 else c.byref(_private_attributes())
    handle = _create(os.fspath(path), access, share, attrs, creation, flags, None)
    if handle == P(-1).value:
        code = c.get_last_error()
        if reserve and code == 32:  # ERROR_SHARING_VIOLATION
            raise BlockingIOError(errno.EAGAIN, "File is busy")
        raise c.WinError(code)
    try:
        attrs = (DWORD * 2)()
        if not _info(handle, 9, attrs, c.sizeof(attrs)):  # FileAttributeTagInfo
            raise c.WinError(c.get_last_error())
        if attrs[0] & 0x400:  # FILE_ATTRIBUTE_REPARSE_POINT
            raise PermissionError("Refusing a reparse point")
        return handle
    except BaseException:
        _close(handle)
        raise


@contextmanager
def pinned_directory(path):
    """Prevent replacement or conversion to a junction while traversing a real directory."""
    handle = _open(path, 0x81, 3, directory=True, pin=True)  # LIST_DIRECTORY | READ_ATTRIBUTES
    try:
        yield
    finally:
        _close(handle)


def open_file(path, flags, reserve=False, *, temporary=False):
    if flags & ~(os.O_RDWR | os.O_CREAT | os.O_EXCL | os.O_WRONLY | os.O_BINARY):
        raise ValueError("Unsupported open flags")
    creation = (1 if flags & os.O_EXCL else 4) if flags & os.O_CREAT else 3
    access = 0x80000000
    if flags & (os.O_RDWR | os.O_WRONLY):
        access |= 0x40000000
    if temporary and creation != 1:
        raise ValueError("Temporary files must be created exclusively")
    handle = _open(path, access, creation, reserve=reserve, temporary=temporary)
    try:
        return msvcrt.open_osfhandle(handle, flags & (os.O_RDWR | os.O_WRONLY) | os.O_BINARY | os.O_NOINHERIT)
    except BaseException:
        _close(handle)
        raise


@lru_cache(maxsize=1)
def _sid():
    handle = HANDLE()
    if not _token(HANDLE(-1), 8, c.byref(handle)):  # TOKEN_QUERY
        raise c.WinError(c.get_last_error())
    try:
        length = DWORD()
        _tokeninfo(handle, 1, None, 0, c.byref(length))
        user = c.create_string_buffer(length.value)
        if not _tokeninfo(handle, 1, user, length, c.byref(length)):
            raise c.WinError(c.get_last_error())
        addr = P.from_buffer(user)
        return c.string_at(addr, _size(addr))
    finally:
        _close(handle)


def user_id():
    # SQLite role ownership needs an integer. File checks compare the full SID.
    return int.from_bytes(hashlib.sha256(_sid()).digest()[:8], "little") >> 1


@contextmanager
def _handle(path):
    if isinstance(path, int):
        yield msvcrt.get_osfhandle(path)
        return
    handle = _open(path, 0x20080, 3, directory=True)  # READ_CONTROL | FILE_READ_ATTRIBUTES
    try:
        yield handle
    finally:
        _close(handle)


def check_owner(path, private):
    with _handle(path) as handle:
        owner, acl, descriptor = P(), P(), P()
        result = _security_info(
            handle,
            1,
            5 if private else 1,
            c.byref(owner),
            None,
            c.byref(acl) if private else None,
            None,
            c.byref(descriptor),
        )
    if result:
        raise c.WinError(result)
    try:
        if not owner.value or c.string_at(owner, _size(owner)) != _sid():
            return False
        if not private:
            return True
        if not acl.value:
            return False
        # A private file may grant the owner, LOCAL_SYSTEM and Administrators
        # access. Reject unfamiliar allow-ACE layouts rather than guessing.
        count = c.c_ushort.from_address(acl.value + 4).value
        for i in range(count):
            ptr = P()
            if not _ace(acl, i, c.byref(ptr)):
                return False
            kind, flags = c.string_at(ptr, 2)
            if kind == 1 or flags & 8:  # ACCESS_DENIED_ACE or INHERIT_ONLY
                continue
            if kind != 0:
                return False
            sid = ptr.value + 8
            if not (_known(sid, 22) or _known(sid, 26) or c.string_at(sid, _size(sid)) == _sid()):
                return False
        return True
    finally:
        _free(descriptor)


class _FileBasicInfo(c.Structure):
    _fields_ = [
        ("creation", c.c_int64),
        ("access", c.c_int64),
        ("write", c.c_int64),
        ("change", c.c_int64),
        ("attributes", DWORD),
    ]


def change_time(fd):
    info = _FileBasicInfo()
    if not _info(msvcrt.get_osfhandle(fd), 0, c.byref(info), c.sizeof(info)):  # FileBasicInfo
        raise c.WinError(c.get_last_error())
    return info.change or None


class _FileStandardInfo(c.Structure):
    _fields_ = [
        ("allocated", c.c_int64),
        ("length", c.c_int64),
        ("links", DWORD),
        ("pending", c.c_byte),
        ("directory", c.c_byte),
    ]


def delete_pending(fd):
    info = _FileStandardInfo()
    if not _info(msvcrt.get_osfhandle(fd), 1, c.byref(info), c.sizeof(info)):
        raise c.WinError(c.get_last_error())
    return bool(info.pending) or info.links == 0


def pipe_ready(fd):
    available = DWORD()
    if _peek(msvcrt.get_osfhandle(fd), None, 0, None, c.byref(available), None):
        return bool(available.value)
    code = c.get_last_error()
    if code == 109:  # ERROR_BROKEN_PIPE, let the caller read EOF
        return True
    raise c.WinError(code)


def running(pid):
    handle = _process(0x100000, False, pid)  # SYNCHRONIZE, no termination rights
    if not handle:
        return False
    try:
        return _wait(handle, 0) == 258  # WAIT_TIMEOUT
    finally:
        _close(handle)


def stop_tree(proc):
    # proc retains the handle until reaped. Never search PATH for a system tool.
    directory = c.create_unicode_buffer(32768)
    try:
        if 0 < _system(directory, len(directory)) < len(directory):
            subprocess.run(
                [os.path.join(directory.value, "taskkill.exe"), "/T", "/F", "/PID", str(proc.pid)],
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                creationflags=subprocess.CREATE_NO_WINDOW,
                timeout=10,
            )
    except (OSError, subprocess.TimeoutExpired):
        pass
    if proc.poll() is None:
        proc.kill()


def process_tree(root):
    """Sample only the selected process tree without starting a PowerShell host."""
    from collections import defaultdict

    class ProcessEntry(c.Structure):
        _fields_ = [
            ("size", DWORD),
            ("usage", DWORD),
            ("pid", DWORD),
            ("heap", P),
            ("module", DWORD),
            ("threads", DWORD),
            ("parent", DWORD),
            ("priority", c.c_long),
            ("flags", DWORD),
            ("name", c.c_wchar * 260),
        ]

    class Memory(c.Structure):
        _fields_ = [
            ("size", DWORD),
            ("faults", DWORD),
            ("peak", c.c_size_t),
            ("rss", c.c_size_t),
            ("remaining", c.c_size_t * 6),
        ]

    snapshot = _api(_kernel, "CreateToolhelp32Snapshot", HANDLE, DWORD, DWORD)
    first = _api(_kernel, "Process32FirstW", BOOL, HANDLE, P)
    advance = _api(_kernel, "Process32NextW", BOOL, HANDLE, P)
    times = _api(_kernel, "GetProcessTimes", BOOL, HANDLE, P, P, P, P)
    usage = _api(_kernel, "K32GetProcessMemoryInfo", BOOL, HANDLE, P, DWORD)
    handle = snapshot(2, 0)  # TH32CS_SNAPPROCESS
    if handle == P(-1).value:
        raise c.WinError(c.get_last_error())
    children = defaultdict(list)
    try:
        record = ProcessEntry(size=c.sizeof(ProcessEntry))
        ok = first(handle, c.byref(record))
        while ok:
            children[record.parent].append(record.pid)
            ok = advance(handle, c.byref(record))
    finally:
        _close(handle)

    tree, remaining, visited = {}, [root], set()
    while remaining:
        pid = remaining.pop()
        if pid in visited:
            continue
        visited.add(pid)
        remaining.extend(children[pid])
        handle = _process(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not handle:
            continue
        try:
            memory = Memory(size=c.sizeof(Memory))
            creation, exit_, kernel, user = (c.c_uint64() for _ in range(4))
            if usage(handle, c.byref(memory), memory.size) and times(
                handle, c.byref(creation), c.byref(exit_), c.byref(kernel), c.byref(user)
            ):
                tree[pid] = memory.rss // 1024, (kernel.value + user.value) / 10_000_000
        finally:
            _close(handle)
    return tree


def document_command(command, env, folder, seconds, limit_mb):
    """Keep document utilities out of the project and do not inherit secrets."""
    import sys

    root = os.environ["SystemRoot"]
    env.update(
        SystemRoot=root,
        TEMP=str(folder),
        TMP=str(folder),
        USERPROFILE=str(folder),
        PATH=os.pathsep.join((os.path.dirname(command[0]), os.path.join(root, "System32"))),
    )
    return [sys.executable, "-I", "-B", __file__, str(seconds), str(limit_mb), *command]


def _run_document(seconds, limit_mb, command):
    """Isolated wrapper. Children inherit the job limits, never its handle."""
    import sys

    class Limits(c.Structure):
        # JOBOBJECT_EXTENDED_LIMIT_INFORMATION
        _fields_ = [
            ("process_time", c.c_int64),
            ("job_time", c.c_int64),
            ("flags", DWORD),
            ("min_set", c.c_size_t),
            ("max_set", c.c_size_t),
            ("active", DWORD),
            ("affinity", c.c_size_t),
            ("priority", DWORD),
            ("schedule", DWORD),
            ("io", c.c_uint64 * 6),
            ("process_memory", c.c_size_t),
            ("job_memory", c.c_size_t),
            ("peak_process", c.c_size_t),
            ("peak_job", c.c_size_t),
        ]

    create = _api(_kernel, "CreateJobObjectW", HANDLE, P, LPCWSTR)
    configure = _api(_kernel, "SetInformationJobObject", BOOL, HANDLE, DWORD, P, DWORD)
    assign = _api(_kernel, "AssignProcessToJobObject", BOOL, HANDLE, HANDLE)
    # Job time, job memory, kill-on-close. The last handle belongs to this
    # wrapper, so a timeout also terminates the converter and its children.
    limits = Limits(job_time=seconds * 10_000_000, flags=0x2204, job_memory=768 << 20)
    job = create(None, None)
    if not job or not configure(job, 9, c.byref(limits), c.sizeof(limits)) or not assign(job, HANDLE(-1)):
        return 1
    # There is no RLIMIT_FSIZE. Bound PDF text streamed to the parent, and
    # monitor files created by the fixed TeX template in its own empty cwd.
    if command[-1] == "-":
        with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            from threading import Thread

            def drain_errors():
                sys.stderr.buffer.write(proc.stderr.read(4096))
                while proc.stderr.read(4096):
                    pass

            thread = Thread(target=drain_errors)
            thread.start()
            output = proc.stdout.read((limit_mb << 20) + 1)
            if len(output) > limit_mb << 20:
                proc.kill()
            thread.join()
            sys.stdout.buffer.write(output)
            return proc.wait()
    with subprocess.Popen(command) as proc:
        while True:
            try:
                return proc.wait(timeout=0.1)
            except subprocess.TimeoutExpired:
                if sum(i.stat().st_size for i in os.scandir(".") if i.is_file()) > limit_mb << 20:
                    proc.kill()
                    return 1


if __name__ == "__main__":
    import sys

    sys.exit(_run_document(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3:]))
