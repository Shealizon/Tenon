"""Process-local keys. Only a trusted child running this workspace may inherit its active key."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import shutil
import subprocess
import threading

from .state import RunError

MISSING = "临时密钥已失效，请在模型连接中重新输入"
_keys = {}
_lock = threading.Lock()


def _slot(home, config):
    return (str(Path(home).resolve()), config["id"], config["provider"], config["base_url"], config["key_id"])


def available(home, config):
    with _lock:
        return _slot(home, config) in _keys


def put(home, config, key):
    with _lock:
        _keys[_slot(home, config)] = key


def forget(home, config):
    with _lock:
        _keys.pop(_slot(home, config), None)


def get(home, config):
    from .connections import _read

    slot = _slot(home, config)
    with _lock:
        key = _keys.get(slot)
    # Another process can revoke or rotate the key between admission and dispatch.
    if key and any(
        row.get("storage") == "session" and _slot(home, row) == slot for row in _read(home)["connections"]
    ):
        return key
    forget(home, config)
    raise RunError(MISSING)


@contextmanager
def worker_input(home, request=None):
    """Prefix a worker's stdin with a single grant, never write it to the task file.

    The child consumes stdin before acquiring any locks. Close our read end before
    writing, so a failed child cannot leave its parent blocked on a full pipe.
    """
    from .connections import _read, connection_id

    if _keys and home:
        state = _read(home)
        active = connection_id(state["defaults"].get("model"))
        for row in state["connections"]:
            if row["id"] == active and row.get("storage") == "session" and available(home, row):
                grant = json.dumps([_slot(home, row), get(home, row)]).encode()
                read, write = os.pipe()
                with os.fdopen(write, "wb") as out:
                    with os.fdopen(read, "rb") as source:
                        yield source
                    out.write(grant + b"\n")
                    if request:
                        shutil.copyfileobj(request, out)
                return
    yield request if request else subprocess.DEVNULL


def receive(stream):
    """Only called from a private Tenon worker entry point. EOF/blank means no grant."""
    line = stream.readline(65537)
    if line.strip():
        if len(line) > 65536 or not line.endswith(b"\n"):
            raise RunError(MISSING)
        try:
            slot, key = json.loads(line)
            with _lock:
                _keys[tuple(slot)] = key
        except (TypeError, ValueError):
            raise RunError(MISSING) from None
