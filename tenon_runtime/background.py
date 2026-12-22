"""Detached, finite core tasks. Ownership and recovery stay in the caller's journal."""

from contextlib import contextmanager
import fcntl
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import threading

from .state import RunError


def spawn(entry, payload, *, pass_fds=()):
    """Hand off an approved JSON request and any already-held locks, never a client command."""
    if not entry.__module__.startswith("tenon_runtime.") or entry.__name__ != entry.__qualname__:
        raise ValueError("Expected a top-level Tenon worker")
    root = Path(__file__).resolve().parents[1]
    code = (
        "import json,sys; sys.path.insert(0,sys.argv[1]); "
        f"from {entry.__module__} import {entry.__name__} as work; work(json.load(sys.stdin.buffer))"
    )
    # Do not expose input (including file contents) in argv, logs or named files.
    # A regular descriptor also avoids a pipe write blocking inside a transaction.
    with tempfile.TemporaryFile() as request:
        request.write(json.dumps(payload, ensure_ascii=False).encode())
        request.seek(0)
        proc = subprocess.Popen(
            [sys.executable, "-I", "-B", "-c", code, str(root)],
            cwd=root,
            env={
                k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH")
            },
            stdin=request,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            pass_fds=pass_fds,
            start_new_session=True,
        )
    # Long-lived callers reap the child. Short-lived clients can exit immediately.
    threading.Thread(target=proc.wait, name="reap-" + entry.__name__, daemon=True).start()
    return proc.pid


@contextmanager
def lease(path):
    """A short reservation may be inherited by one worker, as for Journal.lock()."""
    fd = os.open(path, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or st.st_uid != os.getuid():
            raise RunError("任务锁不可用")
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            yield None
        else:
            yield fd
    finally:
        os.close(fd)


def publish(fd, state):
    """Replace a bounded newline-delimited snapshot in one positioned write."""
    os.pwrite(fd, json.dumps(state, ensure_ascii=False).encode() + b"\n", 0)


def preview(path):
    """Only a snapshot owned by a live exclusive lease can be displayed."""
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    except FileNotFoundError:
        return {}
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            line = os.pread(fd, 128 * 1024, 0).partition(b"\n")[0]
        else:
            return {}
    finally:
        os.close(fd)
    try:
        return json.loads(line) if line else {}
    except ValueError:
        return {}
