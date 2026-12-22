"""Pilot project archive cards. Only a local, reviewed subset may be applied."""

from collections import Counter, defaultdict
from contextlib import closing
import json
import sqlite3
from uuid import uuid4

from .monitor_data import _delivery, _local_owner, _read, _visible
from .monitor_library import _bytes, _digest, _document_hash, _stamp, delivery_current
from .monitor_report import _environment_key, _layout
from .state import LIVE, RUN_ID, RunError, encode, run_ids


def _key(value):
    return _digest(json.dumps(value, sort_keys=True).encode())


def _inputs(folder, config):
    """Compare the original commission, not a shared display name or generated solution."""
    doc = (config.get("document") or {}).get("sha256")
    if doc or config.get("files") or config.get("input") == "paper":
        path = folder / "input/paper.tex"
        if not doc or _document_hash(path, _stamp(path, limit=None)) != doc:
            return None
    # Include later additions, without migrating or parsing the bibliography.
    library = folder / "references.sqlite3"
    refs = []
    if library.exists():
        if not _stamp(library, limit=None) or any(
            (folder / ("references.sqlite3" + ext)).is_symlink() for ext in ("-wal", "-shm", "-journal")
        ):
            return None
        with closing(sqlite3.connect(library.as_uri() + "?mode=ro", uri=True, timeout=0.3)) as ref:
            ref.execute("PRAGMA trusted_schema=OFF")
            refs = ref.execute("SELECT DISTINCT raw,digest FROM files ORDER BY raw,digest").fetchall()
    if config.get("reference_files") and not refs:
        return None
    meta, _, roots = _layout(folder, config)
    env = _environment_key(roots)
    # Before the very first Lean operation a pristine basic project has no ledger.
    if not env and not meta.get("targets") and set(roots) == {"main"}:
        root = roots["main"]
        files = ("lakefile.toml", "lean-toolchain")
        if {p.name for p in root.iterdir()} == set(files):
            data = [_bytes(root / f) for f in files]
            if all(data):
                env = _key([_digest(d) for d in data])
    if not env:
        return None
    settings = {
        k: config.get(k)
        for k in (
            "mode",
            "strategy",
            "max_agents",
            "model",
            "role_models",
            "role_efforts",
            "prover_effort",
            "max_api_cents",
            "max_turns",
            "max_tokens",
            "max_responses",
            "min_remaining_percent",
            "evaluate_on_completion",
            "system_env",
            "mathlib_revision",
            "preset",
            "reuse",
            "input",
            "revision",
            "retained",
            "attempts",
            "timeout",
            "lean_timeout",
            "management",
            "context_scope",
            "owner",
            "fixed",
        )
    }
    settings["lean_slots"] = config.get("lean_slots", 0)
    return _key([doc, refs, env, settings])


def _version(row):
    return _key([row[k] for k in ("id", "state", "created", "updated", "config")])


def _item(home, key, run, archived, auto):
    with _read(home, key) as (folder, db, row):
        config = json.loads(row["config"])
        if bool(config.get("archived")) == archived or not _local_owner(folder, db):
            return None
        request = config.get("request") or ""
        title = _visible(config.get("title") or request or row["statement"], 80, boundary=None)
        state = db.execute("SELECT state FROM run WHERE id=?", (key,)).fetchone()[0]
        active = state in LIVE or state == "preparing"
        reason = (
            "暂不可选" if active else "当前项目" if key == run else "已收藏" if config.get("favorite") else ""
        )
        item = dict(
            id=key,
            title=title,
            state=row["state"],
            created=row["created"],
            mode=config.get("mode"),
            disabled=active,
            reason=reason,
            checked=not auto and not reason,
            version=_version(row),
        )
        if auto:
            question = request or (config.get("document") or {}).get("sha256")
            item["question"] = _key(question) if question else key
            item["verified"] = False
            item["trial"] = None
            if not active and question:
                try:
                    item["trial"] = _inputs(folder, config)
                    if state == "completed":
                        scope = db.execute(
                            "SELECT data FROM events WHERE kind='commission' ORDER BY id DESC LIMIT 1"
                        ).fetchone()
                        item["verified"] = (_delivery(folder, row, scope) or {}).get(
                            "accepted"
                        ) is True and delivery_current(folder, config, _layout(folder, config)[0])
                except (RunError, OSError, sqlite3.Error, ValueError, KeyError, TypeError):
                    item["trial"] = None
        return item


def _duplicates(rows):
    titles = Counter(r["title"] for r in rows)
    questions = Counter(r["question"] for r in rows)
    groups = defaultdict(list)
    for r in rows:
        if questions[r["question"]] > 1 or titles[r["title"]] > 1:
            groups[r["question"], r["trial"]].append(r)
    for (_, trial), group in groups.items():
        group.sort(key=lambda r: (r["verified"], r["created"]), reverse=True)
        for i, r in enumerate(group):
            if not r["reason"]:
                if questions[r["question"]] == 1:
                    r["reason"] = "仅同名"
                elif not trial:
                    r["reason"] = "资料待核"
                elif len(group) == 1:
                    r["reason"] = "不同试验"
                elif not i:
                    r["reason"] = "保留已验收" if r["verified"] else "保留最新"
                elif r["state"] == "completed" and not r["verified"]:
                    r["reason"] = "验收待核"
                else:
                    r.update(reason="重复", checked=True, keep=group[0]["id"])
            del r["question"], r["verified"]
            yield r


def propose(home, run, op):
    ids, archived = op.get("ids"), op.get("archived")
    if (
        type(archived) is not bool
        or not isinstance(ids, list)
        or not (ids or archived)
        or any(not isinstance(k, str) or not RUN_ID.fullmatch(k) for k in ids)
    ):
        raise RunError("请指定要归档或恢复的项目")
    rows = []
    for key in dict.fromkeys(ids) if ids else run_ids(home):
        try:
            item = _item(home, key, run, archived, not ids)
            if item:
                rows.append(item)
        except (RunError, OSError, ValueError, TypeError, KeyError, AttributeError, sqlite3.Error):
            continue
    params = dict(
        archived=archived,
        auto=not ids,
        skipped=len(set(ids)) - len(rows) if ids else 0,
        rows=rows if ids else list(_duplicates(rows)),
    )
    return dict(type="action", action="archive_projects", proposal=uuid4().hex, run=run, params=params)


def _matches(folder, row, config, item):
    return _version(row) == item["version"] and (
        not item.get("trial") or _inputs(folder, config) == item["trial"]
    )


def _apply(home, item, proposal, target, undo):
    from .project_actions import _action_locks, ProjectJournal, _update_project

    lock = _action_locks[item["id"]]
    if not lock.acquire(blocking=False):
        raise RunError("项目忙碌")
    try:
        with _read(home, item["id"]) as (folder, db, row):
            if not _local_owner(folder, db):
                raise RunError("权限不足")
            config = json.loads(row["config"])
            # A panel restart may have interrupted only the final conversation write.
            if config.get("archive_batch") == proposal and bool(config.get("archived")) == target:
                return

        def guard(row, config):
            valid = config.get("archive_batch") == proposal if undo else _matches(folder, row, config, item)
            if not valid or row["state"] in LIVE or bool(config.get("archived")) == target:
                raise RunError("项目已变化")

        _update_project(
            ProjectJournal(folder, home=home), {"archived": target}, guard=guard, archive_batch=proposal
        )
    finally:
        lock.release()


def confirm(home, db, row, data):
    from .pilot import _at

    if db.execute("SELECT access FROM preferences WHERE id=1").fetchone()[0] != "confirm":
        raise RunError("Pilot 当前为只读")
    message = _at(db, row, data.get("at"), ("pilot",))
    card = json.loads(message["card"] or "{}")
    if (
        card.get("action") != "archive_projects"
        or card.get("run") != row["run"]
        or card["proposal"] != data.get("proposal")
        or row["pending"]
    ):
        raise RunError("归档预览已变化，请重新确认")
    undo = data["action"] == "undo_archive"
    if not undo and "undoErrors" in card:
        # Once a batch starts rolling back, a late reply must never reapply it.
        return card
    params = card["params"]
    items = {r["id"]: r for r in params["rows"] if not r["disabled"]}
    failures = card.get("undoErrors" if undo else "errors")
    changed = card.get("restored" if undo else "changed", [])
    if failures is not None:
        # Plain resends return the saved receipt. An explicit retry only acts
        # on failed members of the original selection, never client-supplied IDs.
        if not failures or data.get("retry") is not True:
            return card
        ids = list(failures)
    elif data.get("retry") is True:
        raise RunError("没有可重试的项目")
    else:
        ids = card.get("changed") if undo else data.get("ids")
    if not isinstance(ids, list) or not ids or any(not isinstance(k, str) or k not in items for k in ids):
        raise RunError("请选择预览中的可用项目")
    target = params["archived"] != undo
    reviewed = set(ids).union(changed)
    errors = {}
    for key in dict.fromkeys(ids):
        try:
            item = items[key]
            if not undo and item.get("keep") and item["keep"] not in reviewed:
                with _read(home, item["keep"]) as (folder, source, kept):
                    if not _local_owner(folder, source) or not _matches(
                        folder, kept, json.loads(kept["config"]), items[item["keep"]]
                    ):
                        raise RunError("保留项已变化")
            _apply(home, item, card["proposal"], target, undo)
            changed.append(key)
        except RunError as exc:
            errors[key] = _visible(str(exc), 60)
        except (OSError, ValueError, TypeError, KeyError, AttributeError, sqlite3.Error):
            errors[key] = "项目不可用"
    if undo:
        card.update(undone=not errors, restored=changed, undoErrors=errors)
    else:
        card.update(applied=bool(changed), changed=changed, errors=errors)
    db.execute("UPDATE messages SET card=? WHERE id=?", (encode(card), message["id"]))
    return card
