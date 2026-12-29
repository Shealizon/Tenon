"""Durable batches next to the target bibliography. No resident scheduler."""

import json
import os
from pathlib import Path
import re
import sqlite3
from uuid import uuid4

from tenon.portable import alive
from . import background, references as refs
from .codex import CredentialError
from .state import RunError, encode, now

_ALLOWED = {"recognize", "import", "upload", "copy", "parse", "deep"}
_ERRORS = (RunError, sqlite3.Error, OSError, TypeError, KeyError, ValueError, AttributeError, RuntimeError)


def _folder(home, run):
    if run == "@library":
        from .reference_library import _area

        return _area(home)
    from .pilot import _project

    if not run:
        raise RunError("请先选择项目")
    return _project(home, run)[0]


def _active(db):
    return [
        (op, key)
        for op, key, pid in db.execute("SELECT op,doc,pid FROM batches WHERE pid IS NOT NULL AND op!='links'")
        if alive(pid)
    ]


def progress(folder, view):
    # Reopening a client should reflect work already accepted by another one.
    if not (folder / "references.sqlite3").is_file():
        return view
    with refs._store(folder) as db:
        active = _active(db)
    if active:
        keys = {k for op, k in active if op in ("parse", "deep")}
        for card in view.get("items", [view]):
            if card["id"] in keys:
                card["parsing"] = True
        if "items" in view and any(op in ("upload", "import", "copy") for op, _ in active):
            view["importing"] = True
    return view


def _status(db, job):
    rows = db.execute(
        "SELECT pos,op,doc,state,result,error,pid FROM batches WHERE job=? ORDER BY pos", (job,)
    )
    items, state = [], "completed"
    for r in rows:
        if state == "completed" and r["state"] in ("pending", "running"):
            state = "running" if alive(r["pid"]) else "interrupted"
        result = json.loads(r["result"]) if r["result"] else None
        if result and r["op"] == "copy":
            result.pop("_copy", None)
        items.append(
            dict(
                index=r["pos"],
                action=r["op"],
                id=r["doc"],
                state=r["state"],
                result=result,
                error=r["error"],
            )
        )
    if not items:
        raise RunError("未找到文献批次")
    return dict(job=job, state=state, items=items)


def dispatch(home, data, language):
    run, action = data.get("run"), data["action"]
    folder = _folder(home, run)
    job = data.get("job")
    if action == "stage":
        # File transport can require multiple requests. No import runs until
        # every staged file has been bound to the approved batch in one commit.
        file = data.get("file")
        if not isinstance(file, dict) or not isinstance(file.get("content"), str):
            raise RunError("文件格式无效")
        token = uuid4().hex
        with refs._store(folder) as db:
            db.execute(
                "DELETE FROM batches WHERE op='stage' AND julianday(created)<julianday('now','-1 day')"
            )
            db.execute(
                "INSERT INTO batches(job,pos,op,payload,created) VALUES(?,0,'stage',?,?)",
                (":file:" + token, encode(file), now()),
            )
        return {"staged": token}
    if action == "batch":
        job = data.get("request_id", uuid4().hex)
        items = data.get("items")
        if not isinstance(items, list) or not 1 <= len(items) <= 4096:
            raise RunError("请选择 1 至 4096 项资料")
        for item in items:
            if (
                not isinstance(item, dict)
                or "run" in item
                or not isinstance(item.get("action"), str)
                or item["action"] not in _ALLOWED
                or not isinstance(item.get("id", ""), str)
            ):
                raise RunError("文献批次操作无效")
        digest = refs._hash(json.dumps(items, ensure_ascii=False, sort_keys=True))
    elif action == "batch_status" and job is None:
        with refs._store(folder) as db:
            rows = db.execute(
                """SELECT job,MAX(created) AS created,COUNT(*) AS total,
                   SUM(state='failed') AS failed,SUM(state='done') AS done,MAX(pid) AS pid
                   FROM batches WHERE op NOT IN ('links','stage') GROUP BY job ORDER BY created DESC LIMIT 50"""
            )
            return dict(
                jobs=[
                    dict(
                        job=r["job"],
                        created=r["created"],
                        total=r["total"],
                        done=r["done"],
                        failed=r["failed"],
                        state="completed"
                        if r["done"] + r["failed"] == r["total"]
                        else "running"
                        if alive(r["pid"])
                        else "interrupted",
                    )
                    for r in rows
                ]
            )
    if not isinstance(job, str) or not re.fullmatch(r"[a-zA-Z0-9_-]{1,96}", job):
        raise RunError("无效的文献批次编号")
    with refs._store(folder) as db:
        if action == "batch_status":
            return _status(db, job)
        db.execute("BEGIN IMMEDIATE")
        old = db.execute("SELECT digest FROM batches WHERE job=? LIMIT 1", (job,)).fetchone()
        if action == "batch":
            if old:
                if old[0] != digest:
                    raise RunError("文献批次编号已用于其他请求")
                return _status(db, job)
            db.executemany(
                """INSERT INTO batches(job,pos,op,doc,digest,payload,created)
                   VALUES(?,?,?,?,?,?,?)""",
                (
                    (job, i, r["action"], r.get("id", ""), digest, _payload(db, r), now())
                    for i, r in enumerate(items)
                ),
            )
        else:
            status = _status(db, job)
            if status["state"] == "running" or all(i["state"] == "done" for i in status["items"]):
                return status
        _start(db, home, run, job, language)
        return _status(db, job)


def _payload(db, item):
    if item["action"] == "upload" and "staged" in item:
        ticket = ":file:" + refs._plain(item["staged"], 32)
        row = db.execute("SELECT payload FROM batches WHERE job=? AND op='stage'", (ticket,)).fetchone()
        if not row:
            raise RunError("文件暂存已过期，请重新上传")
        db.execute("DELETE FROM batches WHERE job=?", (ticket,))
        item = dict(item, file=json.loads(row[0]))
    return encode(item)


def _start(db, home, run, job, language):
    # Spawn with a write transaction open. The child claims work only after
    # the pid is committed. Closing this client never cancels a submission.
    if job != ":links":
        busy = {k for op, k in _active(db) if op in ("parse", "deep")}
        for (key,) in db.execute(
            "SELECT doc FROM batches WHERE job=? AND op IN ('parse','deep') AND state!='done'", (job,)
        ):
            if key in busy:
                raise RunError("资料正在解析，请勿重复提交")
            busy.add(key)
    needs_model = (
        job != ":links"
        and db.execute(
            """SELECT 1 FROM batches WHERE job=? AND state!='done'
           AND (op='deep' OR (op='import' AND json_extract(payload,'$.analyze')=1)) LIMIT 1""",
            (job,),
        ).fetchone()
    )
    # On Windows the venv launcher and the interpreter can have different
    # PIDs. Bind this launch to the private worker input, even on PID reuse.
    db.execute("CREATE TABLE IF NOT EXISTS batch_launch (job TEXT PRIMARY KEY, token TEXT, pid INTEGER)")
    token = uuid4().hex
    pid = background.spawn(
        _work,
        dict(home=str(home), run=run, job=job, language=language, launch=token),
        key_home=home if needs_model else None,
    )
    db.execute("INSERT OR REPLACE INTO batch_launch(job,token,pid) VALUES(?,?,?)", (job, token, pid))
    db.execute(
        """UPDATE batches SET pid=?, state='pending', error=''
           WHERE job=? AND state!='done'""",
        (pid, job),
    )


def _work(payload):
    home, run, job = Path(payload["home"]), payload["run"], payload["job"]
    folder = _folder(home, run)
    # Consume once under the same writer lock as retry. A delayed worker
    # must never take a newer launch, including the shared links queue.
    with refs._store(folder) as db:
        db.execute("BEGIN IMMEDIATE")
        launch = db.execute(
            "SELECT pid FROM batch_launch WHERE job=? AND token=?", (job, payload["launch"])
        ).fetchone()
        if not launch or launch[0] not in (os.getpid(), os.getppid()):
            return
        db.execute("DELETE FROM batch_launch WHERE job=?", (job,))
        if launch[0] != os.getpid():
            db.execute(
                "UPDATE batches SET pid=? WHERE job=? AND pid=? AND state='pending'",
                (os.getpid(), job, launch[0]),
            )
    credential_issue = None
    while True:
        with refs._store(folder) as db:
            db.execute("BEGIN IMMEDIATE")
            row = db.execute(
                """SELECT doc,pos,op,payload FROM batches WHERE job=? AND pid=? AND state='pending'
                   ORDER BY pos LIMIT 1""",
                (job, os.getpid()),
            ).fetchone()
            if not row:
                return
            key = (job, row["pos"], os.getpid())
            db.execute("UPDATE batches SET state='running' WHERE job=? AND pos=? AND pid=?", key)
        if job == ":links":
            from .reference_enrich import _resolve

            try:
                with refs._store(_folder(home, run)) as db:
                    doc = refs._detail(db, row["doc"])
                _resolve(home, folder, doc)
            except _ERRORS:
                pass  # Any unresolved entries are retained and can be retried.
            with refs._store(folder) as db:
                db.execute("DELETE FROM batches WHERE job=? AND pos=? AND pid=?", key)
            continue
        result, error = None, ""
        try:
            item = json.loads(row["payload"])
            op = item["action"]
            if op not in _ALLOWED or op != row["op"]:
                raise RunError("文献批次操作无效")
            if op == "import" and item.get("analyze") is True:
                doc = refs.dispatch(home, dict(item, run=run), language=payload.get("language"))
                item = dict(action="deep", id=doc["id"])
            # Continue local imports and parsing. Retry denied Pilot work only on batch_retry.
            if item["action"] == "deep" and credential_issue:
                raise RunError(credential_issue)
            copied = {} if op == "copy" else None
            doc = refs.dispatch(home, dict(item, run=run), language=payload.get("language"), copied=copied)
            if op == "recognize":
                if not doc["items"]:
                    raise RunError("未匹配到文献")
                result = doc
            else:
                fields = ("id", "status", "parsed", "resolving", "existing", "newFile", "bibfiles")
                result = {k: doc[k] for k in fields if k in doc}
                if copied:
                    result["_copy"] = copied
                if op in ("parse", "deep") and result.get("status") == "failed":
                    raise RunError("解析失败" if doc.get("parsed") else "未提取到正文")
        except _ERRORS as exc:
            error = str(exc) if isinstance(exc, RunError) else "文献处理失败，请重试"
            if isinstance(exc.__cause__, CredentialError):
                credential_issue = exc.__cause__.message
        with refs._store(folder) as db:
            db.execute(
                """UPDATE batches SET state=?, result=?, error=?, pid=NULL,
                   payload=CASE WHEN ?='' THEN NULL ELSE payload END
                   WHERE job=? AND pos=? AND pid=?""",
                ("failed" if error else "done", encode(result), error, error, *key),
            )
            if (
                row["op"] == "copy"
                and not db.execute(
                    "SELECT 1 FROM batches WHERE job=? AND op='copy' AND state='pending'", (job,)
                ).fetchone()
            ):
                from .reference_library import restore_matches

                restore_matches(db, job)


def resolving(db, key):
    row = db.execute("SELECT pid FROM batches WHERE job=':links' AND doc=?", (key,)).fetchone()
    return bool(row and alive(row[0]))


def schedule_links(home, folder, key):
    # Public links are low priority. One worker per shelf drains only this
    # private queue. A new schedule also recovers any interrupted lookups.
    run = "@library" if folder == home / "library" else folder.name
    try:
        if _folder(home, run) != folder:
            return False
        with refs._store(folder) as db:
            db.execute("BEGIN IMMEDIATE")
            old = db.execute("SELECT pid,MAX(pos) FROM batches WHERE job=':links'").fetchone()
            if resolving(db, key):
                return True
            db.execute("DELETE FROM batches WHERE job=':links' AND doc=?", (key,))
            db.execute(
                "INSERT INTO batches(job,pos,op,doc,pid,created) VALUES(':links',?,'links',?,?,?)",
                ((old[1] or 0) + 1, key, old[0], now()),
            )
            if not alive(old[0]):
                _start(db, home, run, ":links", None)
        return True
    except _ERRORS:
        return False  # Optional enrichment must never fail an already committed import.
