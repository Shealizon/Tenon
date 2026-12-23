"""Conservative migration of legacy Tenon threads. Only app-server mutates history."""

from collections import Counter
from contextlib import closing
import hashlib
import json
import os
from pathlib import Path
import re
import sqlite3
import time
import uuid

from tenon.portable import open_local, private_dir
from .background import lease
from .codex import Codex, CodexError, originator, profile_path
from .startup import codex_path
from .state import FINISHED, LIVE, RUN_ID, RunError


def _read(path):
    db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    return closing(db)


def _state(run):
    if not run.exists():
        return "removed"
    try:
        with _read(run / "runtime.sqlite3") as db:
            row = db.execute("SELECT state FROM run WHERE id=?", (run.name,)).fetchone()
            return row and row[0]
    except sqlite3.Error:
        return None


def _category(cwd, states):
    parent = cwd.parent
    if parent.name == "pilot":
        return "pilot"
    if parent.name == "sessions" and parent.parent.parent.name == "runs":
        run = parent.parent
        if RUN_ID.fullmatch(run.name):
            if run not in states:
                states[run] = _state(run)
            return states[run] or "unknown"
    if cwd.name.startswith(("tmp", "tenon-")):
        return "temporary" if not cwd.exists() else "unknown"
    return None


def _rows(db):
    # Reject modified, pinned, attached, spawned or user-owned threads even
    # when a title or working directory happens to match a proof task.
    return db.execute("""
        SELECT id, cwd, originator, updated_at, archived, thread_section_id, rollout_path
        FROM threads WHERE originator GLOB 'tenon_*' AND source='vscode'
        AND has_user_event=0 AND name IS NULL AND is_pinned=0 AND project_id IS NULL
        AND attached_thread_parent_id IS NULL AND id NOT IN (
            SELECT attached_thread_parent_id FROM threads WHERE attached_thread_parent_id IS NOT NULL
            UNION SELECT parent_thread_id FROM thread_spawn_edges
            UNION SELECT child_thread_id FROM thread_spawn_edges
        ) ORDER BY updated_at DESC, id
    """).fetchall()


def _plan(db, personal, previous, limit):
    states, work = {}, {}
    cutoff = time.time() - 3600
    for row in _rows(db):
        key, cwd = row["id"], row["cwd"]
        if not cwd or not Path(cwd).is_absolute() or row["originator"] != originator(cwd):
            continue
        archived, section = row["archived"], row["thread_section_id"]
        if previous is not None:
            action = previous.get(key)
            if action == "archive" and archived and section is None:
                work[key] = "unarchive"
            elif (
                action in ("group", "history")
                and not archived
                and section
                and section == previous["sections"].get(action)
            ):
                work[key] = "ungroup"
        elif not archived and section is None and row["updated_at"] < cutoff:
            category = _category(Path(cwd), states)
            if category in (*FINISHED, "temporary", "removed"):
                # Paginated histories may have no rollout. Some app versions
                # can archive those but cannot undo it. Group them instead.
                log = Path(row["rollout_path"] or "")
                if log.is_file() and not log.is_symlink() and log.name.endswith(key + ".jsonl"):
                    work[key] = "archive"
                elif personal:
                    work[key] = "history"
            elif personal and category and category not in LIVE:
                work[key] = "group"
        if limit and len(work) >= limit:
            break
    return work


def _rpc(client, method, **params):
    client._connect()
    return client._rpc(method, params)


def _section(client, name):
    cursor = None
    while True:
        page = _rpc(client, "threadSection/list", cursor=cursor)
        for item in page["data"]:
            if item["name"] == name:
                return item["id"]
        cursor = page.get("nextCursor")
        if not cursor:
            return _rpc(client, "threadSection/create", name=name)["section"]["id"]


def _restore(path, scope):
    if not path.is_file() or path.is_symlink():
        raise RunError("未找到归档批次")
    with path.open(encoding="utf-8") as reader:
        header = json.loads(next(reader, "{}"))
        if header.get("scope") != scope:
            raise RunError("请在原来的 Codex 目录撤销此批次")
        result = {"sections": header.get("sections", {})}
        for line in reader:
            if line.endswith("\n"):
                key, action = json.loads(line)
                result[key] = action
        return result


def _apply(db, client, work, previous, folder, scope, undo):
    sections = {
        action: _section(client, name)
        for action, name in (("group", "Tenon"), ("history", "Tenon · 历史"))
        if action in work.values()
    }
    batch = uuid.uuid4().hex
    path = folder / (batch + ".jsonl")
    counts = Counter()
    with os.fdopen(open_local(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY), "w", encoding="utf-8") as log:
        print(json.dumps(dict(scope=scope, sections=sections, undo=undo)), file=log, flush=True)
        for key, action in work.items():
            current = db.execute(
                """SELECT archived,thread_section_id,is_pinned,name,project_id
                FROM threads WHERE id=? AND has_user_event=0 AND attached_thread_parent_id IS NULL
                AND (updated_at < ? OR ?)""",
                (key, time.time() - 3600, bool(undo)),
            ).fetchone()
            expected = previous["sections"][previous[key]] if action == "ungroup" else None
            if not current or tuple(current) != (action == "unarchive", expected, 0, None, None):
                counts["skipped"] += 1
                continue
            try:
                if action in ("archive", "unarchive"):
                    _rpc(client, "thread/" + action, threadId=key)
                else:
                    _rpc(client, "thread/section/move", threadId=key, sectionId=sections.get(action))
            except CodexError:
                counts["failed"] += 1
                if counts["failed"] >= 3:
                    counts["remaining"] = len(work) - sum(counts.values())
                    break
                continue
            print(json.dumps([key, action]), file=log, flush=True)
            counts[action] += 1
        os.fsync(log.fileno())
    return dict(batch=batch, path=str(path), **counts)


def organize(home, *, personal=False, apply=False, undo=None, limit=None):
    if limit is not None and limit < 1:
        raise RunError("数量必须大于零")
    if undo is not None and (not re.fullmatch("[0-9a-f]{32}", undo) or limit is not None):
        raise RunError("撤销需要完整批次编号，不支持 --limit")
    profile = Path.home() / ".codex" if personal else profile_path(home)
    scope = hashlib.sha256(os.fsencode(profile)).hexdigest()
    folder = home / "codex-history"
    if profile.resolve() != profile or folder.is_symlink():
        raise RunError("请使用真实的 Codex 和归档记录目录")
    index = profile / "state_5.sqlite"
    if not undo and not index.exists() and not any(profile.glob("state_*.sqlite")):
        return dict(preview=not apply, personal=personal, planned={})
    if not index.is_file() or index.is_symlink():
        raise RunError("没有可读取的 Codex 历史索引")
    previous = _restore(folder / (undo + ".jsonl"), scope) if undo else None
    with _read(index) as db:
        work = _plan(db, personal, previous, limit)
        result = dict(preview=not (apply or undo), personal=personal, planned=dict(Counter(work.values())))
        if result["preview"] or not work:
            return result
        private_dir(folder, parents=True)
        with lease(folder / "lock") as acquired:
            if acquired is None:
                raise RunError("已有对话整理任务")
            with Codex(
                profile.parent, executable=codex_path(None), login_profile=profile, timeout=30
            ) as client:
                result.update(_apply(db, client, work, previous, folder, scope, undo))
                return result
