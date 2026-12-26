"""Local deletion previews. Only the exact records reviewed in this server can be removed."""

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import secrets
import sqlite3
import threading
import time

from . import feedback, pilot, pilot_images
from .monitor_data import _alive, _local_owner, _read, _read_folder, _visible
from .project_actions import _action_locks
from .purge_queue import Cleanup, identity as _identity
from .state import Journal, LIVE, RUN_ID, RunError, encode, run_ids


_EXPIRED = "删除预览已失效，请重新确认"
_CHANGED = "项目或对话已更改，请重新确认"
_INVALID = "删除范围无效"
_THREAD = re.compile("[0-9a-f]{32}")


def _stamp(data):
    return sha256(encode(data).encode()).digest()


@dataclass(frozen=True)
class _Target:
    item: dict
    threads: tuple
    version: bytes


def _threads(db, run, *, archived=False):
    rows = db.execute(
        """SELECT t.id,t.title,t.pending,t.archived,t.legacy,t.updated,t.favorite,
                  COUNT(m.id) AS messages, MAX(m.id) AS last
             FROM threads t LEFT JOIN messages m ON m.thread=t.id
            WHERE t.run=? GROUP BY t.id ORDER BY t.id""",
        (run,),
    )
    return {row["id"]: dict(row) for row in rows if not archived or (row["archived"] and row["messages"])}


def _chat(row):
    item = dict(
        id=row["id"],
        title=_visible(row["title"], 80, boundary=None),
        messages=row["messages"],
        legacy=bool(row["legacy"]),
    )
    if row["pending"]:
        item["blocked"] = "busy"
    return _Target(item, (row["id"],), _stamp(row))


def _chat_scope(home, run):
    if not run:
        return ()
    with _read(home, run) as (folder, db, _):
        if not _local_owner(folder, db):
            raise RunError("仅项目所有者可操作")
        return _identity(folder), _identity(folder / "runtime.sqlite3")


def _project_target(home, db, key, folder, journal, row):
    config = json.loads(row["config"])
    if not _local_owner(folder, journal):
        raise RunError("仅项目所有者可操作")
    external = folder.parent != home / "runs"
    path = home / "runs" / (key + ".location") if external else folder
    threads = _threads(db, key)
    item = dict(
        id=key,
        title=_visible(config.get("title") or row["goal"] or key, 80, boundary=None),
        chats=len(threads),
        messages=sum(t["messages"] for t in threads.values()),
        external=external,
    )
    # Display snapshots may label a disconnected worker as interrupted.
    # Never let a missing heartbeat authorize deleting a running journal.
    state = journal.execute("SELECT state FROM run WHERE id=?", (key,)).fetchone()[0]
    if state in LIVE + ("preparing",) or _alive(folder):
        item["blocked"] = "running"
    elif any(t["pending"] for t in threads.values()):
        item["blocked"] = "busy"
    identity = _identity(path)
    version = _stamp(
        (
            identity,
            _identity(folder),
            _identity(folder / "runtime.sqlite3"),
            row["updated"],
            row["config"],
            state,
            threads,
            journal.execute("SELECT MAX(id) FROM events").fetchone()[0],
        )
    )
    return _Target(item, tuple(threads), version), path, identity


def _project(home, db, key, *, archived, remove=None):
    """Read under the local journal mutex. The action lock also guards the rename."""
    with _read(home, key) as (folder, journal, row):
        if archived and json.loads(row["config"]).get("archived") is not True:
            return None
        target, path, identity = _project_target(home, db, key, folder, journal, row)
        if remove is None:
            return target
        expected, moves = remove
        if target != expected or "blocked" in target.item:
            raise RunError(_CHANGED)
        if target.item["external"]:
            # Only the registration file belongs to us at a custom location.
            moves.stage(path, identity)
            return target
        with Journal(folder, home=home).lock():
            if os.name != "nt":
                moves.stage(path, identity)
                return target
        # Windows refuses to rename a directory containing any open file,
        # including our own lease and SQLite reader. Keep the local mutex.
        journal.close()
        try:
            hidden = moves.stage(path, identity)
        except PermissionError as exc:
            raise RunError("项目文件被占用或权限不足，请关闭相关程序后重试") from exc
        # Recheck at the detached path before committing. A writer that won
        # the gap either prevented the rename or changed the snapshot.
        with _read_folder(hidden, key) as data:
            if _project_target(home, db, key, *data)[0] != expected:
                raise RunError(_CHANGED)
        return target


def _images(rows):
    for row in rows:
        for value in row:
            if value and '"image"' in value:
                yield from re.findall(r'"image"\s*:\s*"([0-9a-f]{64})"', value)


def _remove_threads(home, db, ids, projects, moves):
    # Model usage counts remain accurate after the association with a chat is removed.
    images = set()
    for key in ids:
        row = db.execute("SELECT run,legacy FROM threads WHERE id=?", (key,)).fetchone()
        if row["legacy"] and row["run"] not in projects:
            # A legacy transcript is imported from an immutable run journal.
            db.execute("CREATE TABLE IF NOT EXISTS removed_legacy (run TEXT PRIMARY KEY)")
            db.execute("INSERT OR IGNORE INTO removed_legacy VALUES(?)", (row["run"],))
        images.update(_images(db.execute("SELECT names,card FROM messages WHERE thread=?", (key,))))
        db.execute("DELETE FROM messages WHERE thread=?", (key,))
        db.execute("DELETE FROM threads WHERE id=?", (key,))
    # The usage ledger has no thread index. Avoid scanning it once per chat.
    for start in range(0, len(ids), 500):
        batch = ids[start : start + 500]
        marks = ",".join("?" for _ in batch)
        db.execute(f"UPDATE usage SET thread='',session=NULL WHERE thread IN ({marks})", batch)
    if projects and db.execute("SELECT 1 FROM sqlite_master WHERE name='removed_legacy'").fetchone():
        db.executemany("DELETE FROM removed_legacy WHERE run=?", ((key,) for key in projects))
    if not images:
        return
    # Branches copy message references, and submitted feedback has its own image ledger.
    images.difference_update(_images(db.execute("SELECT names,card FROM messages")))
    with feedback._store(home, table="images", local=True) as reports:
        if reports:
            # Other workspaces publish independent files under feedback/images.
            rows = reports.execute(
                """SELECT digest FROM images LEFT JOIN reports ON reports.id=images.feedback_id
                   WHERE reports.run IS NULL OR instr(reports.run, ':')=0"""
            )
            images.difference_update(row[0] for row in rows)
    for digest in images:
        path = home / "pilot" / "images" / (digest + ".png")
        if not path.exists():
            continue
        identity = _identity(path)
        pilot_images.read(home, digest)
        moves.stage(path, identity)


class Purge:
    """Single-use five-minute tickets held only by this interactive server instance."""

    def __init__(self, home, *, background=True):
        self.home = Path(home).resolve()
        self.lock = threading.Lock()
        self.tickets = {}
        self.cleanup = Cleanup(self.home, background)

    def dispatch(self, data):
        if data == {"action": "status"}:
            return self.cleanup.status()
        if set(data) == {"action", "job"} and data["action"] == "retry":
            return self.cleanup.retry(data["job"])
        if data.get("action") == "preview":
            return self.preview(data)
        if (
            set(data) != {"action", "token"}
            or data["action"] not in ("cancel", "confirm")
            or not isinstance(data["token"], str)
        ):
            raise RunError(_INVALID)
        with self.lock:
            ticket = self.tickets.pop(data["token"], None)
        if data["action"] == "cancel":
            return dict(ok=True)
        if not ticket or time.monotonic() >= ticket[0]:
            raise RunError(_EXPIRED)
        return self.confirm(*ticket[1:])

    def preview(self, data):
        kind, run = data.get("kind"), data.get("run", "")
        if kind not in ("project", "chat") or not isinstance(run, str):
            raise RunError(_INVALID)
        fields = {"action", "kind"}
        if kind == "chat":
            fields.add("run")
        batch = data.get("allArchived") is True
        key = data.get("id")
        selected = data.get("ids")
        if kind == "project" and set(data) == fields | {"ids"}:
            if (
                not isinstance(selected, list)
                or not selected
                or not all(isinstance(k, str) and RUN_ID.fullmatch(k) for k in selected)
                or len(set(selected)) != len(selected)
            ):
                raise RunError(_INVALID)
        elif set(data) != fields | {"allArchived" if batch else "id"} or (
            not batch
            and (not isinstance(key, str) or not (_THREAD if kind == "chat" else RUN_ID).fullmatch(key))
        ):
            raise RunError(_INVALID)
        targets, skipped, context = [], [], ()
        with pilot._store(self.home) as db:
            if kind == "chat":
                context = _chat_scope(self.home, run)
                rows = _threads(db, run, archived=True)
                if not batch and key not in rows:
                    raise RunError(_CHANGED)
                ids = rows if batch else (key,)
            else:
                ids = run_ids(self.home) if batch else selected or (key,)
            for key in ids:
                try:
                    target = (
                        _chat(rows[key]) if kind == "chat" else _project(self.home, db, key, archived=batch)
                    )
                except (RunError, OSError, sqlite3.Error, ValueError, TypeError, AttributeError):
                    if not batch and not selected:
                        raise RunError(_CHANGED) from None
                    skipped.append(dict(id=key, title=key, blocked="unavailable"))
                    continue
                if target is not None:
                    if target.item.get("blocked"):
                        skipped.append(target.item)
                    else:
                        targets.append(target)
        token = None
        if targets:
            token = secrets.token_urlsafe(32)
            with self.lock:
                now = time.monotonic()
                self.tickets = {k: v for k, v in self.tickets.items() if v[0] > now}
                if len(self.tickets) >= 24:
                    self.tickets.pop(next(iter(self.tickets)))
                self.tickets[token] = now + 300, kind, run, context, targets
        return dict(token=token, items=[t.item for t in targets], skipped=skipped)

    def confirm(self, kind, run, context, targets):
        projects = [t.item["id"] for t in targets] if kind == "project" else []
        threads = [key for t in targets for key in t.threads]
        with self.cleanup.transaction(kind, len(targets)) as (db, moves, progress):
            if kind == "chat":
                if context != _chat_scope(self.home, run):
                    raise RunError(_CHANGED)
                rows = _threads(db, run, archived=True)
                for i, target in enumerate(targets, 1):
                    key = target.item["id"]
                    if key not in rows or _chat(rows[key]) != target:
                        raise RunError(_CHANGED)
                    progress(i)
            else:
                for i, target in enumerate(targets, 1):
                    key = target.item["id"]
                    lock = _action_locks[key]
                    if not lock.acquire(blocking=False):
                        raise RunError(_CHANGED)
                    try:
                        _project(self.home, db, key, archived=False, remove=(target, moves))
                    finally:
                        lock.release()
                    progress(i)
            _remove_threads(self.home, db, threads, projects, moves)
        return dict(projects=projects, threads=threads, warnings=[])
