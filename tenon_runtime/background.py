"""Detached, finite core tasks. Ownership and recovery stay in the caller's journal."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import threading

from tenon.portable import handoff, lease_fd, open_local, owned, private

from .codex import worker_environment
from .session_keys import worker_input
from .state import RunError


def spawn(entry, payload, *, pass_fds=(), key_home=None):
    """Hand off an approved JSON request and any already-held locks, never a client command."""
    if not entry.__module__.startswith("tenon_runtime.") or entry.__name__ != entry.__qualname__:
        raise ValueError("Expected a top-level Tenon worker")
    root = Path(__file__).resolve().parents[1]
    code = (
        "import json,sys; sys.path.insert(0,sys.argv[1]); "
        "from tenon.portable import received; from tenon_runtime.session_keys import receive; "
        "receive(sys.stdin.buffer); data=json.load(sys.stdin.buffer); "
        "data.update(fd=received(data['fd'])) if len(sys.argv)>2 else None; "
        f"from {entry.__module__} import {entry.__name__} as work; work(data)"
    )
    # Do not expose input (including file contents) in argv, logs or named files.
    # A regular descriptor also avoids a pipe write blocking inside a transaction.
    fd = pass_fds[0] if pass_fds else None
    with tempfile.TemporaryFile() as request, handoff(fd) as (child_fd, options):
        args = [sys.executable, "-I", "-B", "-X", "utf8", "-c", code, str(root)]
        if fd is not None:
            if pass_fds != (fd,) or payload.get("fd") != fd:
                raise ValueError("Invalid worker lease")
            payload = dict(payload, fd=child_fd)
            args.append("lease")
        if os.name == "nt" and not private(request.fileno()):
            raise RunError("临时文件权限不足")
        request.write(b"\n" + json.dumps(payload, ensure_ascii=False).encode())
        request.seek(0)
        with worker_input(key_home, request) as source:
            proc = subprocess.Popen(
                args,
                cwd=root,
                env={
                    k: v
                    for k, v in worker_environment().items()
                    if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH")
                },
                stdin=source,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True,
                creationflags=getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
                | getattr(subprocess, "DETACHED_PROCESS", 0),
                **options,
            )
    # Long-lived callers reap the child. Short-lived clients can exit immediately.
    threading.Thread(target=proc.wait, name="reap-" + entry.__name__, daemon=True).start()
    return proc.pid


@contextmanager
def lease(path):
    """A short reservation may be inherited by one worker, as for Journal.lock()."""
    try:
        fd = lease_fd(path)
    except BlockingIOError:
        yield None
        return
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or not owned(fd, st):
            raise RunError("任务锁不可用")
        yield fd
    finally:
        os.close(fd)


def publish(fd, state):
    """Replace a bounded newline-delimited snapshot in one positioned write."""
    data = json.dumps(state, ensure_ascii=False).encode() + b"\n"
    if os.name == "nt":
        os.lseek(fd, 0, os.SEEK_SET)
        os.write(fd, data)
    else:
        os.pwrite(fd, data, 0)


def preview(path):
    """Only a snapshot owned by a live exclusive lease can be displayed."""
    try:
        os.close(lease_fd(path, probe=True))
    except BlockingIOError:
        try:
            with os.fdopen(open_local(path, os.O_RDONLY), "rb") as f:
                line = f.readline(128 * 1024)
            return json.loads(line) if line.endswith(b"\n") else {}
        except (OSError, ValueError):
            return {}
    except FileNotFoundError:
        pass
    return {}
