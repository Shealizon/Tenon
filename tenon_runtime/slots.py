"""Short-lived model leases shared by interactive tools and proof processes."""

from contextlib import contextmanager, nullcontext
import hashlib
import os
from pathlib import Path
import time
from uuid import uuid4

from tenon import host_resources
from tenon.portable import file_lock, open_local, owned, private_dir
from .state import FINISHED, LIVE, UNPREPARED, RunError, record

MAX_SLOTS = 8


class SlotsChanged(RunError):
    """A lease became ineligible while waiting. Requeue without a debit."""

    def __init__(self, limit):
        super().__init__("模型并发数已调整")
        self.limit = limit


def validate_slots(key, value):
    if key == "lean_slots":
        if type(value) is not int or not 0 <= value <= MAX_SLOTS:
            raise RunError(f"Lean 并发数应为自动或 1 至 {MAX_SLOTS}")
    elif key != "max_agents" or type(value) is not int or not 1 <= value <= MAX_SLOTS:
        raise RunError(f"模型并发数应为 1 至 {MAX_SLOTS}")
    return value


def slot_limit(state, config):
    # Journal.start marks new supervisors. A running old supervisor cannot
    # consume a Lean limit or grow its four-worker pool.
    return 4 if state in LIVE and "lean_slots" not in config else MAX_SLOTS


def configure(db, state, config, changes, *, channel):
    if state in FINISHED + UNPREPARED:
        raise RunError("当前项目无法更改并发数")
    for key, value in changes.items():
        validate_slots(key, value)
    if slot_limit(state, config) < MAX_SLOTS and (
        "lean_slots" in changes or changes.get("max_agents", 0) > 4
    ):
        raise RunError("旧版运行中，请在暂停后调整并发数")
    model, lean = config.get("max_agents", 4), config.get("lean_slots", 0)
    config.update(changes)
    current = config.get("max_agents", 4), config.get("lean_slots", 0)
    if (model, lean) != current:
        record(
            db,
            "concurrency_changed",
            "user",
            channel=channel,
            previous=model,
            max_agents=current[0],
            previous_lean_slots=lean,
            lean_slots=current[1],
        )


def _acquire(file):
    try:
        file_lock(file, blocking=False)
        return True
    except BlockingIOError:
        return False


def _reserved(folder, priority, limit):
    # A killed process releases all its locks. Old queue entries can be discarded.
    reserved = 0
    for ticket in sorted(folder.glob("*.wait")):
        if ticket.name >= priority:
            break
        try:
            with os.fdopen(open_local(ticket, os.O_RDONLY), "rb") as other:
                if not _acquire(other):
                    # A Pilot tied to a one-slot project gets slot 0 next, but
                    # cannot use higher slots. Do not idle those for other runs.
                    width = other.read(1)
                    reserved = max(
                        reserved,
                        int(width) if width.isdigit() and 1 <= int(width) <= MAX_SLOTS else MAX_SLOTS,
                    )
                    if reserved >= limit:
                        break
                else:
                    ticket.unlink(missing_ok=True)
        except FileNotFoundError:
            continue
    return reserved


def gateway_version():
    return 2 if host_resources.ENABLED else 1


def project_scope(run, config):
    # A v1 supervisor still shares the original workspace slots with its
    # interactive tools. Switch scopes only on a normal start or resume.
    if run and host_resources.ENABLED and config.get("model_gateway") == 2:
        return run
    return None


@contextmanager
def model_slot(home, role, *, limit=4, cancelled=None, scope=None):
    """A callable limit can resize the waiting ticket without losing its place."""
    root = Path(home) / ".model-slots"
    private_dir(root, parents=True)
    if root.is_symlink() or not owned(root):
        raise RunError("模型队列不可用")

    # The first lease supplies a *project-local* index for begin_turn
    # and Pilot. The shared host lease below counts every project. An API
    # credential keeps its own independent, connection-wide queue.
    if scope and host_resources.ENABLED and role != "api":
        root = root / ("run-" + hashlib.sha256(scope.encode()).hexdigest())
        private_dir(root)
        if root.is_symlink() or not owned(root):
            raise RunError("模型队列不可用")

    def width():
        return max(1, min(MAX_SLOTS, limit() if callable(limit) else limit))

    current = width()
    priority = {"pilot": 0, "curator": 2}.get(role, 1)
    name = f"{priority}-{time.time_ns()}-{uuid4().hex}.wait"
    path = root / name
    # Lock the ticket before advertising it to other waiters.
    pending = path.with_suffix(".pending")
    with os.fdopen(open_local(pending, os.O_CREAT | os.O_EXCL | os.O_RDWR), "wb") as ticket:
        file_lock(ticket)
        ticket.write(str(current).encode())
        ticket.flush()
        os.replace(pending, path)
        try:
            while True:
                if cancelled and cancelled():
                    raise RunError("已取消模型请求")
                for index in range(_reserved(root, name, current), current):
                    with os.fdopen(open_local(root / str(index), os.O_CREAT | os.O_RDWR), "r+b") as slot:
                        if _acquire(slot):
                            path.unlink(missing_ok=True)
                            path = None
                            # Connection-level API throttling is nested outside
                            # the actual role. Count each request exactly once.
                            if role == "api" or not host_resources.ENABLED:
                                lease = nullcontext()
                            else:
                                try:
                                    lease = host_resources.acquire("model", cancelled=cancelled)
                                except host_resources.Unavailable as exc:
                                    raise RunError(str(exc)) from exc
                            with lease:
                                if role != "api" and host_resources.ENABLED and index >= (latest := width()):
                                    raise SlotsChanged(latest)
                                yield index
                            return
                time.sleep(0.08)
                if current != (updated := width()):
                    # Widths 1–8 fit in one byte, so readers see old or new.
                    ticket.seek(0)
                    ticket.write(str(updated).encode())
                    ticket.flush()
                    current = updated
        finally:
            if path is not None:
                path.unlink(missing_ok=True)
