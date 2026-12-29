"""Serialize project edits and route control requests through the owner's session."""

import json
import sqlite3
import time
from collections import defaultdict
from contextlib import contextmanager
from threading import Lock

from . import budget, slots
from .monitor_data import _can_edit_settings, _journal_entry, _journal_locks, _local_owner, _read
from .state import LIVE, Journal, JournalBusy, RunError, attributed, encode


class ProjectJournal(Journal):
    """Serialize short SQLite transactions with local polling, never whole model turns."""

    @contextmanager
    def connect(self, *, write=False, timeout=15):
        with _journal_entry(self.id):
            lock = _journal_locks[self.id]
            started = None
            if not lock.acquire(blocking=False):
                started = time.monotonic()
                if timeout <= 0 or not lock.acquire(timeout=timeout):
                    raise JournalBusy("local_lock")
            try:
                # A queued reader and SQLite share one busy-wait allowance.
                if started is not None:
                    timeout -= time.monotonic() - started
                    if timeout <= 0:
                        raise JournalBusy("local_lock")
                with super().connect(write=write, timeout=timeout) as db:
                    yield db
            finally:
                lock.release()


_action_locks = defaultdict(Lock)


def _update_project(journal, changes, *, guard=None, archive_batch=None):
    """Display metadata never changes the verification log, plan or file locations."""
    if not isinstance(changes, dict) or len(changes) != 1:
        raise RunError("每次请选择一项设置")
    key, value = next(iter(changes.items()))
    if key == "title":
        if not isinstance(value, str) or not value.strip() or not value.isprintable() or len(value) > 80:
            raise RunError("请使用 1–80 字的项目名")
        value = value.strip()
    elif key == "verify_timeout":
        if type(value) is not int or value not in (0, 1200, 1800, 3600, 7200, 14400):
            raise RunError("请选择有效的核验时限")
    elif key not in ("max_agents", "lean_slots") and (
        key not in ("favorite", "archived") or type(value) is not bool
    ):
        raise RunError("项目设置无效")
    with journal.connect(write=True) as db:
        if not _local_owner(journal.path, db):
            raise RunError("仅项目所有者可操作")
        row = db.execute("SELECT * FROM run WHERE id=?", (journal.id,)).fetchone()
        if row["state"] == "preparing":
            raise RunError("工程准备中，暂不可更改")
        config = json.loads(row["config"])
        if guard:
            guard(row, config)
        if key == "verify_timeout" and not _can_edit_settings(journal.path, db, row):
            raise RunError("当前项目无法更改核验时限")
        if key == "archived" and value and row["state"] in LIVE:
            raise RunError("请先暂停项目再归档")
        if key == "archived":
            # A later manual toggle must never be reverted by an old Pilot receipt.
            config.pop("archive_batch", None)
            if archive_batch:
                config["archive_batch"] = archive_batch
        if key in ("max_agents", "lean_slots"):
            slots.configure(db, row["state"], config, changes, channel="monitor")
        else:
            config[key] = value
        db.execute("UPDATE run SET config=? WHERE id=?", (encode(config), journal.id))
    return {key: value}


def _validate_action(data):
    action = data.get("action")
    fields = {"action", "expected_state"}
    if not isinstance(data.get("expected_state", ""), str):
        raise ValueError
    if action == "chat":
        from .commission import validate_documents

        fields.update(("message", "files"))
        validate_documents(data.get("files", []), chat=True)
        message = data.setdefault("message", "")
        if (
            not isinstance(message, str)
            or len(message) > 20000
            or "\0" in message
            or not (message.strip() or data.get("files"))
        ):
            raise ValueError
        message.encode("utf-8")
    elif action in ("approve", "reject"):
        fields.update(("number", "note"))
        number, note = data.get("number"), data.get("note", "")
        if (
            type(number) is not int
            or not 0 < number <= budget.MAX_INTEGER
            or not isinstance(note, str)
            or len(note) > 4000
            or "\0" in note
        ):
            raise ValueError
        note.encode("utf-8")
    elif action == "resume" and "replan" in data:
        fields.add("replan")
        request = data["replan"]
        if (
            data.get("expected_state") not in ("blocked", "paused")
            or not isinstance(request, dict)
            or set(request) != {"revision", "goal"}
            or type(request["revision"]) is not int
            or not isinstance(request["goal"], str)
        ):
            raise ValueError
    elif action not in ("pause", "drain", "resume", "recheck", "stop"):
        raise ValueError
    if data.keys() - fields:
        raise ValueError


def _matches_state(expected, actual):
    # A launch handoff does not change the target or effect of a live action.
    return expected == actual or (expected == "starting" and actual == "running")


def _execute_action(journal, state, data):
    from .roles import Roles
    from .runtime import Supervisor
    from .session import Session

    roles = Roles(journal)
    actor = roles.authenticate()
    action = data["action"]
    info = journal.info()
    if not _matches_state(state, info["state"]):
        raise RunError("运行状态已变化，请刷新后重试")
    if state == "preparing" and action == "stop":
        journal.control("stop", expected_state=state)
        return dict(ok=True)
    if action == "chat":
        if info["config"].get("owner") != "llm":
            raise RunError("本项目没有委托 LLM Owner")
        with attributed(actor=actor.name, actor_type=actor.kind, role=actor.role, channel="monitor"):
            if state in ("starting", "running"):
                journal.send(data["message"], require_active=True, files=data.get("files"))
                return dict(ok=True, queued=True)
            with journal.lock():
                supervisor = Supervisor(journal)
                if not supervisor.delegated:
                    raise RunError("本项目没有委托 LLM Owner")
                supervisor.chat(data["message"], files=data.get("files"))
        return dict(ok=True, queued=False)
    with Session(roles, actor, channel="monitor") as owner:
        if action in ("approve", "reject"):
            owner.call(
                "decision.resolve",
                number=data["number"],
                note=data.get("note", ""),
                state="approved" if action == "approve" else "rejected",
            )
        else:
            owner.call("run.control", request=action)
    return dict(ok=True)


def _finish_submission(journal):
    """Run only after successful preparation and rechecking ownership and state."""
    from .codex import CodexError
    from .commission import editable
    from .mathlib_warm import prewarm

    try:
        with _read(journal.home, journal.id) as (folder, db, row):
            # A pause or replacement can land between the two owner locks.
            # Replacing a prepared input advances all setting versions.
            config = json.loads(row["config"])
            if (
                folder != journal.path
                or not _local_owner(folder, db)
                or row["request"] != "run"
                or config.get("models_version")
                or not editable(db, row, config)
            ):
                return
        _execute_action(ProjectJournal(folder, home=journal.home), "paused", {"action": "resume"})
    except (RunError, CodexError, OSError, sqlite3.Error, KeyError, ValueError, RuntimeError):
        # The paused project can be started manually. Never auto-retry a launch.
        with journal.connect(write=True) as db:
            db.execute("UPDATE run SET detail=? WHERE state='paused'", ("工程已就绪，请手动启动",))
    finally:
        if journal.info()["config"].get("system_env") == "mathlib":
            prewarm(journal.home)
