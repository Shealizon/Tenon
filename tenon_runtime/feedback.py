"""Private, cross-project feedback. Only the host writes automatic reports."""

from contextlib import closing, contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import secrets
import sqlite3
import stat
import sys
import unicodedata

from tenon.portable import file_lock, open_local, owned, private, private_dir, write_private
from . import pilot_images
from .state import RUN_ID, RunError, check_database, default_home, encode, home_path, now


SOURCES = ("doctor", "assessment", "manual", "pilot")
CATEGORIES = ("bug", "performance", "cost", "quality", "workflow", "ux", "feature")
PRIORITIES = tuple(f"P{i}" for i in range(6))
STATUSES = {
    "unread": "未读",
    "read": "已读",
    "accepted": "已采纳",
    "in_progress": "处理中",
    "implemented": "已实现",
    "closed": "已关闭",
    "resolved": "已解决",
    "dismissed": "不处理",
    "open": "未读",
}
# A previous release, or a worker still running it, records new items as open.
UNREAD = ("unread", "open")


def _status(value):
    return next((key for key, label in STATUSES.items() if label == value), value)


def configure():
    """Opt real CLI/desktop processes into user feedback, including detached workers."""
    if "TENON_FEEDBACK_HOME" not in os.environ:
        # No user profile in embedded or isolated test environments.
        known = any(os.environ.get(k) for k in ("HOME", "USERPROFILE", "XDG_STATE_HOME"))
        os.environ["TENON_FEEDBACK_HOME"] = str(default_home().expanduser().resolve()) if known else "local"


def _root(home):
    root = os.environ.get("TENON_FEEDBACK_HOME")
    if not root or root == "local" or os.environ.get("TENON_PRACTICE") == "1":
        return home_path(home)
    path = Path(root).expanduser()
    if not path.is_absolute():
        raise RunError("TENON_FEEDBACK_HOME 需为绝对目录或 local")
    return path.resolve()


def _scope(home):
    # Preserve the primary database and its IDs. Other workspaces may have
    # identical run IDs, even for different projects restored from a snapshot.
    path = home_path(home)
    if path == _root(home):
        return ""
    return sha256(os.fsencode(os.path.normcase(path))).hexdigest()


def _key(home, run):
    _run(run)
    return f"{scope}:{run}" if (scope := _scope(home)) else run


def _panel_id(home, *, create):
    """Only the public fingerprint leaves the workspace."""
    path = home_path(home)
    if create:
        private_dir(path, parents=True)
    try:
        flags = os.O_RDWR | os.O_CREAT if create else os.O_RDONLY
        fd = open_local(path / ".feedback-key", flags)
        with os.fdopen(fd, "r+b" if create else "rb", buffering=0) as f:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or not private(fd):
                raise RunError("反馈身份文件权限异常")
            file_lock(fd, shared=not create)
            data = f.read(33)
            if create and not data:
                data = secrets.token_bytes(32)
                f.write(data)
            if len(data) != 32:
                raise RunError("反馈身份文件损坏")
    except OSError as exc:
        raise RunError("无法读取反馈身份，请检查工作区的 .feedback-key") from exc
    return sha256(data + os.fsencode(os.path.normcase(path))).hexdigest()


class _Ledger(sqlite3.Connection):
    """Preserve legacy run keys and IDs. Bind each scope on its first write."""

    def bind(self, home, scope, write):
        self.scope = scope
        if write:
            self.execute("CREATE TABLE IF NOT EXISTS panels (scope TEXT PRIMARY KEY, panel_id TEXT UNIQUE)")
        self.identities = {}
        if (
            write
            or self.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='panels'").fetchone()
        ):
            self.identities = dict(self.execute("SELECT scope,panel_id FROM panels"))
        if scope in self.identities:
            if self.identities[scope] != _panel_id(home, create=False):
                raise RunError("反馈身份不匹配，请使用原工作区")
        elif write:
            self.identities[scope] = _panel_id(home, create=True)
            self.execute("INSERT INTO panels VALUES(?,?)", (scope, self.identities[scope]))


def _public(db, row):
    result = dict(row)
    scope, _, result["run"] = result["run"].rpartition(":")
    if scope:
        result["workspace"] = scope
    result["panel_id"] = db.identities.get(scope)
    return result


@contextmanager
def _store(home, *, write=False, table="reports", local=False):
    # No dependency on a healthy run journal or a mounted project workspace.
    folder = (home_path(home) if local else _root(home)) / "feedback"
    if write:
        private_dir(folder, parents=True)
    if folder.resolve() != folder or folder.exists() and (not folder.is_dir() or not owned(folder)):
        raise RunError("反馈目录不可用")
    path = folder / "history.sqlite3"
    if not check_database(path, "反馈日志不可用", create=write):
        yield None
        return
    uri = path.as_uri() + ("?mode=rw" if write else "?mode=ro")
    with closing(sqlite3.connect(uri, uri=True, timeout=5, factory=_Ledger)) as db, db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA trusted_schema=OFF")
        if write:
            db.execute("BEGIN IMMEDIATE")
            db.execute("""CREATE TABLE IF NOT EXISTS reports (
                id INTEGER PRIMARY KEY, run TEXT NOT NULL, goal TEXT NOT NULL, source TEXT NOT NULL,
                category TEXT NOT NULL, priority TEXT NOT NULL, status TEXT NOT NULL,
                title TEXT NOT NULL, detail TEXT NOT NULL, evidence TEXT NOT NULL,
                suggestion TEXT NOT NULL, fingerprint TEXT NOT NULL, created TEXT NOT NULL,
                updated TEXT NOT NULL, UNIQUE (run,source,goal,fingerprint))""")
            db.execute("""CREATE TABLE IF NOT EXISTS events (
                id INTEGER PRIMARY KEY, feedback_id INTEGER NOT NULL, time TEXT NOT NULL,
                actor TEXT NOT NULL, previous_status TEXT, status TEXT NOT NULL,
                previous_priority TEXT, priority TEXT NOT NULL, note TEXT NOT NULL)""")
            if "discussion" not in {c[1] for c in db.execute("PRAGMA table_info(events)")}:
                db.execute("ALTER TABLE events ADD COLUMN discussion TEXT")
            db.execute("CREATE INDEX IF NOT EXISTS issue_history ON events(feedback_id,id)")
            db.execute("""CREATE TABLE IF NOT EXISTS assessments (
                run TEXT PRIMARY KEY, data TEXT NOT NULL)""")
            db.execute("""CREATE TABLE IF NOT EXISTS images (
                feedback_id INTEGER NOT NULL, digest TEXT NOT NULL, PRIMARY KEY(feedback_id,digest))""")
        elif not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)).fetchone():
            # Concurrent first submission is not committed yet.
            yield None
            return
        db.bind(home, "" if local else _scope(home), write)
        yield db


def _text(value, label, limit=32768, *, optional=False):
    if (
        not isinstance(value, str)
        or (not optional and not value.strip())
        or len(value) > limit
        or "\0" in value
    ):
        raise RunError(f"{label}需为{'0' if optional else '1'} 至 {limit} 字的文本")
    return value.strip()


def _run(value):
    if value != "global" and (not isinstance(value, str) or not RUN_ID.fullmatch(value)):
        raise RunError("请用 --run 指定有效的运行 ID")
    return value


def save_assessment(home, run, data):
    """Keep the latest Doctor assessment for each run, even if it produced no findings."""
    run = _key(home, run)
    if not (
        isinstance(data, dict)
        and isinstance(data.get("metrics"), dict)
        and isinstance(data.get("feedback_ids"), list)
    ):
        raise RunError("缺少评估指标或反馈编号列表")
    payload = json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(",", ":"))
    with _store(home, write=True) as db:
        db.execute(
            """INSERT INTO assessments(run,data) VALUES (?,?)
                      ON CONFLICT(run) DO UPDATE SET data=excluded.data""",
            (run, payload),
        )


def read_assessment(home, run):
    run = _key(home, run)
    with _store(home, table="assessments") as db:
        row = db.execute("SELECT data FROM assessments WHERE run=?", (run,)).fetchone() if db else None
        return json.loads(row["data"]) if row else None


def _discussion(event):
    return json.loads(event["discussion"]) if "discussion" in event.keys() and event["discussion"] else {}


def _check_links(db, links):
    for link in links:
        if link.startswith("issue:"):
            _get(db, int(link[6:]))


def _terms(items, *, links=False):
    if not isinstance(items, list) or len(items) > 32:
        raise RunError("每次最多 32 个标签或关联")
    result = []
    for item in items:
        value = _text(item, "关联" if links else "标签", 300 if links else 50)
        if links and not re.fullmatch(
            r"(?:issue:[1-9][0-9]{0,18}|(?:event|entity|commit|branch|diff|fix):\S+)", value
        ):
            raise RunError(
                "请用 issue:编号、event:编号、entity:名称、commit:哈希、branch:分支、diff:范围 或 fix:记录"
            )
        if value not in result:
            result.append(value)
    return result


# A drive-letter matcher sees the "s:/" inside https://. Partition links before
# path redaction, keeping punctuation and prose outside each destination.
_ADDRESS = re.compile(r"(?:(?:[a-z][a-z0-9+.-]{0,24}:)?//|(?:file|mailto):)", re.I | re.ASCII)
_EMAIL = re.compile(r"(?<![\w.+-])[\w.+-]{1,64}@[\w.-]{1,254}", re.ASCII)
_END = frozenset("<>\"'«»「」《》、，。；！？：（）【】\x60")
_PUBLIC_DOC = re.compile(
    r"https://(?:www\.w3\.org/TR/|developer\.mozilla\.org/[a-z-]{2,12}/docs/"
    r"|docs\.python\.org/[0-9.]+/|lean-lang\.org/doc/)"
    r"(?:[a-z0-9_-][a-z0-9_.-]*/)*(?:[a-z0-9_-][a-z0-9_.-]*)?(?:#[a-z0-9_-]+)?",
    re.I | re.ASCII,
)


def _feedback_text(value, limit=32768):
    from .monitor_data import _visible

    if not isinstance(value, str):
        return _visible(value, limit, boundary=None)
    def plain(text):
        return _EMAIL.sub("…", _visible(text, limit, boundary=None))

    parts = []
    start = 0
    while (match := _ADDRESS.search(value, start)) and match.start() < limit:
        parts.append(plain(value[start : match.start()]))
        end = match.end()
        depth = {"(": 0, "[": 0, "{": 0}
        closing = {")": "(", "]": "[", "}": "{"}
        while end < len(value):
            char = value[end]
            if char.isspace() or char in _END:
                break
            if char in depth:
                depth[char] += 1
            elif char in closing:
                if not depth[closing[char]]:
                    break
                depth[closing[char]] -= 1
            end += 1
        url = value[match.start() : end].rstrip(".,;!")
        visible = match.start() + len(url) <= limit and _PUBLIC_DOC.fullmatch(url)
        parts.append(url if visible else "链接已隐藏")
        start = match.start() + len(url)
    parts.append(plain(value[start:]))
    result = "".join(parts)
    return result[: limit - 1] + "…" if len(result) > limit else result


def _timeline(db, number):
    if not hasattr(db, "has_events"):
        db.has_events = bool(
            db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='events'").fetchone()
        )
    if not db.has_events:
        return dict(revision=0, tags=[], links=[], updates=[])
    tags, links, updates = [], [], []
    revision = 0
    for e in db.execute("SELECT * FROM events WHERE feedback_id=? ORDER BY id", (number,)):
        revision = e["id"]
        entry = _discussion(e)
        public = e["note"].startswith("公开说明：")
        if (
            not entry
            and not public
            and e["previous_status"] == e["status"]
            and e["previous_priority"] == e["priority"]
        ):
            continue
        tags = entry.get("tags", tags)
        links = entry.get("links", links)
        updates.append(
            dict(
                id=revision,
                time=e["time"],
                channel=entry.get("channel", e["actor"]),
                author=entry.get("author", ""),
                identity=entry.get("identity", "default"),
                status="unread" if e["status"] in UNREAD else e["status"],
                previous_status=e["previous_status"],
                priority=e["priority"],
                previous_priority=e["previous_priority"],
                note=_feedback_text(entry.get("message", e["note"][5:] if public else ""), 8192),
                quote=entry.get("quote"),
                changes=entry.get("changes", {}),
            )
        )
    return dict(revision=revision, tags=tags, links=links, updates=updates[::-1])


class PanelImage:
    """Bytes verified at the local HTTP boundary, never a path or a chat reference."""

    __slots__ = ("png", "digest")

    def __init__(self, encoded):
        self.png = pilot_images._png(encoded)
        self.digest = sha256(self.png).hexdigest()


def collaborate(home, data, *, channel, verified_actor=None, attachment=None):
    """Public workspace issue API. Only the trusted host can attest an identity."""
    if channel not in ("panel", "cli", "workspace", "model") or not isinstance(data, dict):
        raise RunError("未知反馈渠道")
    allowed = {"author", "tags", "links", "title", "detail", "evidence", "priority"}
    creating = "id" not in data
    if attachment is not None and (not creating or channel != "panel" or not isinstance(attachment, PanelImage)):
        raise RunError("请在新建反馈中确认截图")
    if (
        data.keys()
        - allowed
        - (
            {"run", "category", "request_id"}
            if creating
            else {"id", "revision", "status", "message", "quote"}
        )
    ):
        raise RunError("未知反馈字段")
    author = _text(verified_actor or data.get("author", ""), "署名", 80, optional=True)
    entry = dict(
        channel=channel,
        author=author,
        identity="verified" if verified_actor else "declared" if author else "default",
    )
    for name in ("tags", "links"):
        if name in data:
            entry[name] = _terms(data[name], links=name == "links")
    if creating:
        # A retry of the same form is idempotent. Independent reports may have identical text.
        nonce = _text(data.get("request_id", secrets.token_hex(16)), "请求标识", 128)
        try:
            fields = [entry, nonce, data]
            if attachment:
                fields.append(attachment.digest)
            payload = json.dumps(fields, sort_keys=True, allow_nan=False)
        except (TypeError, ValueError) as exc:
            raise RunError("反馈数据无效") from exc
        return submit(
            home,
            fingerprint="issue:" + sha256(payload.encode()).hexdigest(),
            run=data.get("run", "global"),
            source="manual",
            category=data.get("category", "workflow"),
            title=data.get("title"),
            detail=data.get("detail"),
            evidence=data.get("evidence") or data.get("detail"),
            priority=data.get("priority", "P3"),
            discussion=entry,
            attachment=attachment,
        )
    with _store(home, write=True) as db:
        number = data["id"]
        old = _get(db, number)
        timeline = _timeline(db, number)
        if type(data.get("revision")) is not int or data["revision"] != timeline["revision"]:
            raise RunError("反馈已有更新，请重新打开后确认")
        if "quote" in data:
            if type(data["quote"]) is not int or not any(
                e["id"] == data["quote"] for e in timeline["updates"]
            ):
                raise RunError("引用的回复不可用")
            entry["quote"] = data["quote"]
        entry["message"] = _text(data.get("message", ""), "回复", 8192, optional=True)
        status = _status(_text(data.get("status", old["status"]), "状态", 24))
        priority = data.get("priority", old["priority"])
        if status not in STATUSES or priority not in PRIORITIES:
            raise RunError("反馈状态或优先级无效")
        _check_links(db, entry.get("links", []))
        fields = {
            key: _text(
                data.get(key, old[key]), key, 256 if key == "title" else 32768, optional=key == "evidence"
            )
            for key in ("title", "detail", "evidence")
        }
        # The default evidence repeats the description. Keep it in sync until explicitly replaced.
        if not fields["evidence"] or (old["detail"] == old["evidence"] and "evidence" not in data):
            fields["evidence"] = fields["detail"]
        before = {**old, "tags": timeline["tags"], "links": timeline["links"]}
        entry["changes"] = {
            k: [before[k], v]
            for k, v in {**fields, **entry}.items()
            if k in ("title", "detail", "evidence", "links", "tags") and before[k] != v
        }
        if (
            not entry["message"]
            and not entry["changes"]
            and (status, priority) == (old["status"], old["priority"])
        ):
            raise RunError("请填写回复或修改内容")
        db.execute(
            "UPDATE reports SET title=?,detail=?,evidence=?,status=?,priority=?,updated=? WHERE id=?",
            (fields["title"], fields["detail"], fields["evidence"], status, priority, now(), number),
        )
        row = _get(db, number)
        _event(db, row, channel, old, discussion=entry)
        return row


def inbox(home, number=None, *, image=None, query=""):
    """Public settings view. The workspace, never the request, selects the owner."""
    def label(value):
        return "unread" if value in UNREAD else _status(value)

    if not isinstance(query, str):
        raise RunError("搜索词需为文本")

    def norm(value):
        return unicodedata.normalize("NFKC", value).casefold()

    with _store(home) as db:
        if db:
            db.execute("BEGIN")
        if number is None:
            if not db:
                return []
            where, args = _scope_filter(db)
            matches = None
            if query:
                term = norm(_text(query, "搜索", 256))
                exact = re.fullmatch(r"#\s*([0-9]+)", term)
                matches = {}
                for report in db.execute("SELECT * FROM reports r WHERE " + where, args):
                    key = report["id"]
                    if exact:
                        if str(key) == exact[1]:
                            matches[key] = 0
                        continue
                    words = [
                        report[x] for x in ("title", "detail", "evidence", "suggestion", "goal", "status")
                    ]
                    info = _timeline(db, key)
                    words.extend(info["tags"] + info["links"])
                    for event in info["updates"]:
                        words.extend((event["author"], event["channel"], event["note"]))
                    words.extend([str(key), report["run"].rpartition(":")[2]])
                    haystack = norm(" ".join(_feedback_text(word) for word in words))
                    if all(word in haystack for word in term.split()):
                        matches[key] = 0 if term == str(key) else 1 if term in haystack else 2
            rows = [
                dict(
                    id=r["id"],
                    run=r["run"].rpartition(":")[2],
                    source=r["source"],
                    title=_feedback_text(r["title"], 256),
                    status=label(r["status"]),
                    created=r["created"],
                    updated=r["updated"],
                )
                for r in db.execute(
                    "SELECT id,run,source,title,status,created,updated FROM reports r WHERE "
                    + where
                    + " ORDER BY id DESC",
                    args,
                )
                if matches is None or r["id"] in matches
            ]
            if matches is not None:
                rows.sort(key=lambda r: matches[r["id"]])
            return rows
        row = _get(db, number)
        images = []
        if (
            row["source"] in ("pilot", "manual")
            and db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='images'").fetchone()
        ):
            images = [
                r[0]
                for r in db.execute("SELECT digest FROM images WHERE feedback_id=? ORDER BY rowid", (number,))
            ]
        if image is not None:
            if type(image) is not int or not 0 <= image < len(images):
                raise RunError("未找到截图")
            section = "pilot" if row["source"] == "pilot" and not db.scope else "feedback"
            return pilot_images.read_bytes(_root(home), images[image], section=section)

        def public(value):
            if isinstance(value, dict):
                return {k: public(v) for k, v in value.items()}
            if isinstance(value, list):
                return [public(v) for v in value]
            return _feedback_text(value) if isinstance(value, str) else value

        result = dict(
            **{k: _feedback_text(row[k]) for k in ("detail", "evidence", "suggestion")},
            status=label(row["status"]),
            **public(_timeline(db, number)),
            id=row["id"],
            title=_feedback_text(row["title"], 256),
            priority=row["priority"],
            images=len(images),
        )
    # A journal can be offline. Never enter it from a feedback transaction and
    # never derive the report's disposition from a later decision on a parent.
    if _can_follow(home, row):
        later = [
            dict(event=e["event"], kind=e["kind"], parent="goal" in e)
            for e in _followup(home, row)
            if type(e["event"]) is int and 0 < e["event"] < 2**53
        ]
        if later:
            result["followup"] = later
    return result


def _can_follow(home, row):
    return (
        row["source"] == "doctor"
        and row["goal"]
        and row["fingerprint"].startswith("stop:")
        and row.get("workspace", "") == _scope(home)
    )


def _scope_filter(db):
    return ("r.run GLOB ?", [db.scope + ":*"]) if db.scope else ("instr(r.run, ':')=0", [])


def _get(db, number, run=None, *, aggregate=False):
    if type(number) is not int or not 0 < number < 2**63:
        raise RunError("反馈编号无效")
    row = db.execute("SELECT * FROM reports WHERE id=?", (number,)).fetchone() if db else None
    if (
        not row
        or (run is not None and row["run"] != run)
        or (not aggregate and row["run"].rpartition(":")[0] != db.scope)
    ):
        raise RunError("未找到对应反馈")
    return _public(db, row)


def _event(db, row, actor, before=None, note="", *, discussion=None):
    old = before or {}
    db.execute(
        """INSERT INTO events
        (feedback_id,time,actor,previous_status,status,previous_priority,priority,note,discussion)
        VALUES (?,?,?,?,?,?,?,?,?)""",
        (
            row["id"],
            row["updated"],
            actor,
            old.get("status"),
            row["status"],
            old.get("priority"),
            row["priority"],
            note,
            encode(discussion) if discussion else None,
        ),
    )


def _save_images(db, home, number, images, *, files=(), section="pilot", attachment=None):
    if not images and not files and not attachment:
        return
    root = _root(home)
    local = home_path(home)
    manual = {}
    if attachment:
        manual[attachment.digest] = attachment.png
        images = list(manual)
    elif files:
        # Manual reports can only attach explicitly selected files. They never
        # resolve an image reference into the workspace's private chat store.
        for path in files:
            data = pilot_images.read_png_file(path)
            manual[sha256(data).hexdigest()] = data
        images = list(manual)
    if manual or root != local:
        # Publish only the images approved with this report. Never open the
        # primary workspace's Pilot store or retain links into another workspace.
        for key in images:
            data = manual[key] if manual else pilot_images.read_bytes(local, key, section=section)
            path = pilot_images.image_path(root, key, section="feedback", create=True)
            if path.exists() or path.is_symlink():
                pilot_images.read_bytes(root, key, section="feedback")
            else:
                write_private(path, data)
    db.executemany("INSERT INTO images VALUES(?,?)", ((number, key) for key in images))


def submit(
    home,
    *,
    run,
    source,
    category,
    priority,
    title,
    detail,
    evidence,
    suggestion="",
    goal="",
    fingerprint="",
    images=(),
    image_files=(),
    discussion=None,
    attachment=None,
):
    """Return the original report on a retry, preserving operator decisions."""
    run = _key(home, run)
    if source not in SOURCES or category not in CATEGORIES or priority not in PRIORITIES:
        raise RunError("反馈来源、类别或优先级无效")
    title = _text(title, "标题", 256)
    goal = _text(goal, "目标", 512, optional=True)
    detail = _text(detail, "问题描述")
    evidence = _text(evidence, "证据")
    suggestion = _text(suggestion, "建议", optional=True)
    fingerprint = _text(fingerprint, "去重标识", 512, optional=True)
    if source == "pilot" and not fingerprint.startswith("pilot:"):
        raise RunError("缺少已确认的反馈草案")
    if attachment is not None and (
        source != "manual" or image_files or images or not isinstance(attachment, PanelImage)
    ):
        raise RunError("无效的面板截图")
    if image_files and (source != "manual" or len(image_files) > 4):
        raise RunError("仅手工反馈可指定截图文件，每条最多 4 张")
    if images and (
        source != "pilot"
        or any(not isinstance(k, str) or len(k) != 64 or set(k) - set("abcdef0123456789") for k in images)
    ):
        raise RunError("无效的截图引用")
    if not fingerprint:
        fingerprint = sha256(encode([category, title, detail, evidence, suggestion]).encode()).hexdigest()
    with _store(home, write=True) as db:
        time = now()
        result = db.execute(
            """INSERT INTO reports
            (run,goal,source,category,priority,status,title,detail,evidence,suggestion,fingerprint,created,updated)
            VALUES (?,?,?,?,?,'unread',?,?,?,?,?,?,?)
            ON CONFLICT(run,source,goal,fingerprint) DO NOTHING""",
            (
                run,
                goal,
                source,
                category,
                priority,
                title,
                detail,
                evidence,
                suggestion,
                fingerprint,
                time,
                time,
            ),
        )
        if not result.rowcount:
            return _public(
                db,
                db.execute(
                    """SELECT * FROM reports
                WHERE run=? AND source=? AND goal=? AND fingerprint=?""",
                    (run, source, goal, fingerprint),
                ).fetchone(),
            )
        row = _get(db, result.lastrowid)
        _save_images(db, home, row["id"], images, files=image_files, attachment=attachment)
        if discussion:
            _check_links(db, discussion.get("links", []))
        _event(db, row, source, discussion=discussion)
        return row


def _change(db, old, status, priority, note=""):
    if status in UNREAD and old["status"] in UNREAD:
        status = old["status"]
    if not note and (status, priority) == (old["status"], old["priority"]):
        return old
    db.execute(
        "UPDATE reports SET updated=?,status=?,priority=? WHERE id=?", (now(), status, priority, old["id"])
    )
    row = _get(db, old["id"])
    _event(db, row, "local", old, note)
    return row


def update(home, number, *, run=None, status=None, priority=None, note=""):
    note = _text(note, "处理备注", optional=True)
    if status is None and priority is None and not note:
        raise RunError("请指定 --status、--priority 或 --note")
    if (status is not None and status not in STATUSES) or (
        priority is not None and priority not in PRIORITIES
    ):
        raise RunError("反馈状态或优先级无效")
    with _store(home, write=True) as db:
        old = _get(db, number, _key(home, run) if run is not None else None)
        return _change(db, old, status or old["status"], priority or old["priority"], note)


def import_history(home):
    """Copy a legacy workspace ledger once, without editing its receipts or projects."""
    if home_path(home) == _root(home):
        raise RunError("当前工作区已使用本地反馈库，无需导入")
    ids, added, assessments = {}, 0, 0
    event_ids, threads = {}, {}
    with _store(home, local=True) as src:
        if src is None:
            raise RunError("当前工作区没有旧反馈库")
        src.execute("BEGIN")
        tables = {r[0] for r in src.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        with _store(home, write=True) as dest:
            # Only legacy run IDs belong to this workspace. Never re-import
            # another workspace's reports from a former shared center.
            for row in src.execute("SELECT * FROM reports WHERE instr(run, ':')=0 ORDER BY id"):
                key = _key(home, row["run"])
                existing = dest.execute(
                    "SELECT id FROM reports WHERE run=? AND source=? AND goal=? AND fingerprint=?",
                    (key, row["source"], row["goal"], row["fingerprint"]),
                ).fetchone()
                old = row["id"]
                if existing:
                    ids[old] = existing[0]
                    continue
                ids[old] = dest.execute(
                    """INSERT INTO reports
                    (run,goal,source,category,priority,status,title,detail,evidence,suggestion,fingerprint,created,updated)
                    VALUES (:run,:goal,:source,:category,:priority,:status,:title,:detail,:evidence,
                            :suggestion,:fingerprint,:created,:updated)""",
                    dict(row, run=key),
                ).lastrowid
                added += 1
                if "events" in tables:
                    for event in src.execute("SELECT * FROM events WHERE feedback_id=? ORDER BY id", (old,)):
                        target = dest.execute(
                            """INSERT INTO events
                            (feedback_id,time,actor,previous_status,status,previous_priority,priority,note)
                            VALUES (:feedback_id,:time,:actor,:previous_status,:status,:previous_priority,:priority,:note)""",
                            dict(event, feedback_id=ids[old]),
                        ).lastrowid
                        event_ids[event["id"]] = target
                        if entry := _discussion(event):
                            threads[target] = entry
                if "images" in tables and (
                    row["source"] == "manual"
                    or (row["source"] == "pilot" and row["fingerprint"].startswith("pilot:"))
                ):
                    images = src.execute(
                        "SELECT digest FROM images WHERE feedback_id=? ORDER BY rowid", (old,)
                    )
                    section = "feedback" if row["source"] == "manual" else "pilot"
                    _save_images(dest, home, ids[old], [r[0] for r in images], section=section)

            def relink(values):
                return [f"issue:{ids[int(x[6:])]}" if x.startswith("issue:") else x for x in values]

            for target, entry in threads.items():
                if "quote" in entry:
                    entry["quote"] = event_ids[entry["quote"]]
                if "links" in entry:
                    entry["links"] = relink(entry["links"])
                if "links" in entry.get("changes", {}):
                    entry["changes"]["links"] = [relink(values) for values in entry["changes"]["links"]]
                dest.execute("UPDATE events SET discussion=? WHERE id=?", (encode(entry), target))
            if "assessments" in tables:
                for row in src.execute("SELECT run,data FROM assessments WHERE instr(run, ':')=0"):
                    data = json.loads(row["data"])
                    data["feedback_ids"] = [ids[number] for number in data["feedback_ids"]]
                    assessments += dest.execute(
                        "INSERT OR IGNORE INTO assessments VALUES(?,?)",
                        (_key(home, row["run"]), encode(data)),
                    ).rowcount
    return dict(added=added, existing=len(ids) - added, ids=ids, assessments=assessments)


def add_commands(parent, base):
    commands = parent.add_subparsers(dest="feedback_action", required=True)

    def add(name, label):
        return commands.add_parser(name, parents=[base], help=label, description=label)

    add("import", "从当前工作区旧反馈库导入用户反馈中心，保留原库")
    issue = add("issue", "查看协作时间线，或使用 --write 从标准输入提交 JSON")
    issue.add_argument("number", type=int, nargs="?")
    issue.add_argument("--write", action="store_true")
    issue.add_argument("--search", default="")
    create = add("add", "为 --run 指定的项目登记反馈")
    create.add_argument("--category", choices=CATEGORIES, required=True)
    create.add_argument("--priority", type=str.upper, choices=PRIORITIES, required=True)
    create.add_argument("--goal", default="", help="关联的目标 ID")
    create.add_argument("--title", required=True, help="标题")
    create.add_argument("--detail", required=True, help="现象、影响和复现条件")
    create.add_argument("--evidence", required=True, help="事件编号或测量数据")
    create.add_argument(
        "--image",
        type=Path,
        action="append",
        default=[],
        metavar="PNG",
        help="附加本机 PNG 截图，可重复，最多 4 张，每张不超过 4 MiB",
    )
    create.add_argument("--suggestion", default="", help="建议措施")
    create.add_argument("--fingerprint", default="", help="相同项目、来源、目标内的去重标识")
    show = add("show", "查看详情并标为已读，JSON 输出默认只读")
    show.add_argument("number", type=int, metavar="ID")
    reading = show.add_mutually_exclusive_group()
    reading.add_argument("--peek", dest="mark_read", action="store_false", help="保留未读状态")
    reading.add_argument("--mark-read", dest="mark_read", action="store_true", help="同时将未读反馈标为已读")
    show.set_defaults(mark_read=None)
    add("report", "读取指定项目 --run 的最近一次评估")
    change = add("set", "更改反馈状态、优先级或添加备注")
    change.add_argument("number", type=int, metavar="ID")
    status_help = "未读、已读、已采纳、处理中、已实现、已关闭，也支持英文状态码"
    change.add_argument("--status", type=_status, choices=STATUSES, help=status_help)
    change.add_argument("--priority", type=str.upper, choices=PRIORITIES)
    change.add_argument("--note", default="")
    listing = add("list", "按优先级列出项目反馈")
    listing.add_argument("--latest", type=int, metavar="N", help="按首次登记顺序列出最新的 N 条")
    listing.add_argument(
        "--include-local", action="append", type=Path, help="汇总时同时读取指定独立工作区的本地反馈库"
    )
    log = add("log", "查看登记和处理日志")
    log.add_argument("number", type=int, metavar="ID", nargs="?")
    log.add_argument("--after", type=int, default=0, help="仅查看此序号之后的日志")
    for query in (listing, log, show):
        query.add_argument("--all-workspaces", action="store_true", help="在主反馈库只读汇总本机工作区")
    for query in (listing, log):
        query.add_argument("--goal")
        query.add_argument("--source", choices=SOURCES)
        query.add_argument("--category", choices=CATEGORIES)
        query.add_argument("--status", type=_status, choices=STATUSES, help=status_help)
        query.add_argument("--priority", type=str.upper, choices=PRIORITIES)


def _local_workspaces(home):
    """Only the primary CLI lists sibling installations, never a panel or a practice run."""
    if (
        home_path(home) != default_home().resolve()
        or os.getenv("TENON_FEEDBACK_HOME") == "local"
        or os.getenv("TENON_PRACTICE") == "1"
    ):
        return
    base = Path.home().resolve() / ".local/share/tenon"
    for profile in sorted(base.glob("*")):
        folder = profile / "workspace"
        try:
            if (
                folder.is_dir()
                and folder.resolve() == folder
                and private(profile)
                and private(folder)
                and (folder / "feedback/history.sqlite3").is_file()
            ):
                yield folder
        except (OSError, RuntimeError):
            print("已跳过无法检查的独立工作区", file=sys.stderr)


def _rows(db, args, home, *, aggregate=False, imported=None):
    log = args.feedback_action == "log"
    latest = getattr(args, "latest", None)
    where, values = [], []
    run = _key(home, args.run) if args.run is not None else None
    if latest is not None and not 0 < latest < 2**63:
        raise RunError("--latest 需为正整数")
    if log:
        if not 0 <= args.after < 2**63:
            raise RunError("请使用有效的日志序号")
        if args.number is not None:
            _get(db, args.number, run, aggregate=aggregate)
            where.append("r.id=?")
            values.append(args.number)
        where.append("e.id>?")
        values.append(args.after)
    if not db:
        return []
    if not aggregate and run is None:
        condition, scope_values = _scope_filter(db)
        where.append(condition)
        values.extend(scope_values)
    for key in ("run", "goal", "source", "category", "priority", "status"):
        value = run if key == "run" else getattr(args, key)
        if value is not None:
            prefix = "e" if log and key in ("priority", "status") else "r"
            if key == "status" and value in UNREAD:
                where.append(f"{prefix}.status IN (?,?)")
                values.extend(UNREAD)
            else:
                where.append(f"{prefix}.{key}=?")
                values.append(value)
    if log:
        sql = """SELECT e.*,r.run,r.goal,r.source,r.category,r.title
                 FROM events e JOIN reports r ON e.feedback_id=r.id"""
    else:
        extra = ",fingerprint" if imported else ""
        sql = (
            f"SELECT id,run,goal,source,category,priority,status,title,created,updated{extra} FROM reports r"
        )
    if where:
        sql += " WHERE " + " AND ".join(where)
    if log:
        sql += " ORDER BY e.id"
    elif latest is not None:
        sql += " ORDER BY r.created DESC, r.id DESC"
        if not imported:
            sql += " LIMIT ?"
            values.append(latest)
    else:
        sql += " ORDER BY priority,updated DESC,id DESC"
    rows = []
    for record in db.execute(sql, values):
        row = _public(db, record)
        if imported and (row["run"], row["source"], row["goal"], row.pop("fingerprint")) in imported:
            continue
        rows.append(row)
        if latest and len(rows) == latest:
            break
    return rows


def _include_local(db, rows, args, home):
    explicit = dict.fromkeys(home_path(p) for p in args.include_local or [])
    folders = dict.fromkeys([*explicit, *_local_workspaces(home)])
    folders.pop(home_path(home), None)
    if not folders:
        return
    for folder in folders:
        origin = sha256(os.fsencode(os.path.normcase(folder))).hexdigest()
        try:
            with _store(folder, local=True) as other:
                if not other or (folder not in explicit and "" not in other.identities):
                    raise RunError("独立工作区没有可读取的反馈库")
                # Match import_history's unique key even when the primary status has since changed.
                imported = set()
                if db and origin in db.identities and db.identities[origin] == other.identities.get(""):
                    imported = {
                        (run.partition(":")[2], source, goal, fingerprint)
                        for run, source, goal, fingerprint in db.execute(
                            "SELECT run,source,goal,fingerprint FROM reports WHERE run GLOB ?",
                            (origin + ":*",),
                        )
                    }
                local = _rows(other, args, folder, imported=imported)
                rows.extend(dict(r, workspace=origin, local=True) for r in local)
        except (OSError, RunError, sqlite3.Error):
            if folder in explicit:
                raise
            print(f"已跳过不可读取的独立反馈库 {origin[:12]}", file=sys.stderr)
    rows.sort(key=lambda r: r["created"] if args.latest else r["updated"], reverse=True)
    if args.latest:
        del rows[args.latest :]
    else:
        rows.sort(key=lambda r: r["priority"])


def _origin(row):
    local = "独立/" if row.get("local") else ""
    return local + (row["workspace"][:12] + "/" if "workspace" in row else "") + row["run"]


def _summary(row):
    return (
        f"#{row['id']}  {row['priority']}  {STATUSES[row['status']]}  {row['category']}  "
        f"{row['source']}  {_origin(row)}  {row['goal'] or '-'}  {row['title']}"
    )


def _line(event):
    status = f"{event['priority']} {STATUSES[event['status']]}"
    if event["previous_status"]:
        status = f"{event['previous_priority']} {STATUSES[event['previous_status']]} → {status}"
    return (
        f"{event['id']}  {event['time']}  #{event['feedback_id']}  {event['actor']}  "
        f"{_origin(event)}  {status}  {event['title']}  {event['note']}"
    ).rstrip()


def _terminal(value, multiline=False):
    # Model output and diagnostic excerpts must never control the user's terminal.
    return "".join(c if c.isprintable() or (multiline and c == "\n") else " " for c in value)


def render_assessment(run, data):
    m = data["metrics"]

    def show(key, unit="", scale=1, fields=m):
        n = fields.get(key)
        if n is None:
            return "—"
        if type(n) in (int, float):
            if 0 < n / scale < 0.01:
                return "<0.01" + unit
            text = f"{n:,}" if type(n) is int and scale == 1 else f"{n / scale:,.2f}"
            return text + unit
        return str(n)

    refs = "、".join(f"#{i}" for i in data["feedback_ids"]) or "无"
    verdict = {True: "已验收", False: "未验收"}.get(m.get("accepted"), "未记录")
    partial = "（部分记录）" if m.get("partial") and m.get("calls") != 0 else ""
    when = f"  {data['evaluated_at']}" if data.get("evaluated_at") else ""
    lines = [
        f"Doctor 评估  {run}{when}",
        f"项目  {show('state')}  模式 {show('mode')}  策略 {show('strategy')}  核验 {show('validation')}",
        f"交付  {verdict}  目标 {show('targets')}  已证明 {show('proved')}  已证伪 {show('refuted')}  "
        f"待证明 {show('pending')}  受阻 {show('blocked')}",
        f"耗时  总跨度 {show('elapsed_s', ' 秒')}  活跃 {show('active_s', ' 秒')}  "
        f"模型槽位占用 {show('occupancy_pct', '%')}  峰值并发 {show('peak_agents')}/{show('max_agents')}",
        f"模型  调用 {show('calls')}  失败 {show('failed_calls')}  中断 {show('interrupted_calls')}  "
        f"会话 {show('threads')}  累计 {show('model_s', ' 秒')}",
        f"用量{partial}  {show('tokens')} Token  未缓存输入 {show('uncached_input')}  "
        f"缓存输入 {show('cached_input')}  输出 {show('output')}",
        f"成本  输入缓存命中率 {show('cache_hit_pct', '%')}  估算标准积分 {show('standard_credits')}",
        f"Lean 累计  占用 {show('lean_s', ' 秒')}  等待 {show('lean_wait_s', ' 秒')}  "
        f"排队 {show('lean_queue_s', ' 秒')}  核验 {show('verify_s', ' 秒')}",
        f"Lean 复用  检查 {show('lean_checks')} 次  会话复用 {show('lean_reused')} 次  "
        f"背景构建 {show('background_builds')} 次  缓存命中 {show('background_hits')} 次  "
        f"构建累计 {show('background_s', ' 秒')}",
    ]
    if m.get("lean_by_tool"):
        from .assessment import release_summary

        for name, row in m["lean_by_tool"].items():
            causes = release_summary(row.get("release_reasons", {}))
            reuse = f"{row['reused']}/{row['checks']}" if row.get("checks") else "—"
            lines.append(
                f"  {name}  复用 {reuse}  排队 {show('queue_s', ' 秒', fields=row)}  "
                f"P95 {show('queue_p95_s', ' 秒', fields=row)}  长排队 {row['long_queues']} 次"
                + (f"  释放后重启  {causes}" if causes else "")
            )
    lines.append(
        f"资源  峰值 RSS {show('peak_rss_bytes', ' MiB', 2**20)}  CPU {show('cpu_s', ' 秒')}  "
        f"采样 {show('samples', ' 次')}"
    )
    lines.append(f"关联反馈  {refs}")
    if m.get("resource_note"):
        lines.append(f"采样说明  {m['resource_note']}")
    return _terminal("\n".join(lines), multiline=True)


def _replacement_events(db, goal, stop, abandoned, labels):
    """A parent result belongs to the replacement only until its next route change."""
    from .monitor_data import _json

    state = _json(abandoned["data"])
    parents = state.get("parents")
    names = [state.get("parent"), *(parents if isinstance(parents, list) else [])]
    direct = {p for p in names if isinstance(p, str) and p and p != goal}
    # A single route can retire a whole subtree. A time coincidence or a
    # parent ID alone is not evidence. Require an explicit detached set.
    candidates = set(direct)
    for item in db.execute(
        "SELECT data FROM events WHERE id>? AND id<? AND kind='route'", (stop, abandoned["id"])
    ):
        change = _json(item["data"])
        detached = change.get("detached")
        parent = change.get("goal")
        if (isinstance(parent, str) and parent and parent != goal and isinstance(detached, list)
                and goal in detached and any(p in detached for p in direct)):
            candidates.add(parent)
    for parent in sorted(candidates):
        route = db.execute(
            """SELECT id,kind,data FROM events WHERE id>? AND id<?
            AND kind IN ('route','replanned','split') AND json_extract(data,'$.goal')=?
            ORDER BY id DESC LIMIT 1""",
            (stop, abandoned["id"], parent),
        ).fetchone()
        if not route or route["kind"] != "route":
            continue
        data = _json(route["data"])
        if (
            not all(
                isinstance(data.get(k), list) and all(isinstance(v, str) for v in data[k])
                for k in ("previous", "removed", "children")
            )
            or goal in data["children"]
        ):
            continue
        removed = set(data["removed"])
        if not removed or not removed <= set(data["previous"]) or removed.intersection(data["children"]):
            continue
        if parent not in direct or goal not in removed:
            detached = data.get("detached")
            if (not isinstance(detached, list) or not all(isinstance(k, str) for k in detached)
                    or goal not in detached or not direct.intersection(detached)
                    or not removed.intersection(detached) or set(detached).intersection(data["children"])):
                continue
            removed.intersection_update(detached)
        prefix = f"上级 {parent} "
        yield dict(event=route["id"], kind="route", goal=parent, label=prefix + "已改线")
        for event in db.execute(
            """SELECT id,kind,data FROM events WHERE id>?
                AND kind IN ('route','replanned','split','conditional','accepted','invalidated','refuted','issue_handled')
                AND json_extract(data,'$.goal')=? ORDER BY id""",
            (route["id"], parent),
        ):
            kind = event["kind"]
            if kind in ("route", "replanned", "split"):
                break
            if kind == "issue_handled":
                handled = _json(event["data"])
                if (event["id"] >= abandoned["id"] or handled.get("action") != "route"
                        or not isinstance(handled.get("source"), str) or handled["source"] not in removed
                        or not isinstance(data.get("task_id"), str) or not data["task_id"]
                        or handled.get("task_id") != data["task_id"]):
                    continue
                label = "已处理退回"
            else:
                label = labels[kind]
            yield dict(event=event["id"], kind=kind, goal=parent, label=prefix + label)


def _followup(home, row):
    """Read later evidence on demand, without changing the operator's disposition."""
    from .monitor_data import _read

    labels = {
        "branch_reopened": "已恢复调度",
        "route": "已规划路线",
        "doctor_reopened": "已重开",
        "reference_reopened": "资料已补齐",
        "conditional": "条件核验通过",
        "assigned": "已派工",
        "delivered": "候选已提交",
        "superseded": "已交回",
        "accepted": "已核验",
        "invalidated": "核验失效",
        "refuted": "已证伪",
        "replanned": "已调整路线",
        "manager_state": "已脱离主线",
        "doctor_applied": "再次受阻",
        "issue_opened": "待重新规划",
        "issue_handled": "问题来源",
        "issue_resolved": "问题来源",
    }
    try:
        with _read(home_path(home), row["run"]) as (_, db, _):
            stop = db.execute(
                """SELECT min(id) FROM events WHERE kind='doctor_applied'
                AND json_extract(data,'$.goal')=? AND json_extract(data,'$.decision')='stop'
                AND json_extract(data,'$.fingerprint')=?""",
                (row["goal"], row["fingerprint"][5:]),
            ).fetchone()[0]
            if stop is None:
                return []
            events = db.execute(
                """SELECT id,kind,data,json_extract(data,'$.source') AS source
                FROM events WHERE id>?
                AND kind IN ("""
                + ",".join("?" for _ in labels)
                + """)
                AND json_extract(data,'$.goal')=?
                AND (kind!='manager_state' OR json_extract(data,'$.status')='abandoned')
                AND (kind!='doctor_applied' OR json_extract(data,'$.decision')='stop')
                AND (kind!='issue_opened' OR json_extract(data,'$.reopened')=1)
                AND (kind NOT IN ('issue_handled','issue_resolved') OR (json_extract(data,'$.action')='stop'
                     AND json_type(data,'$.source')='text' AND source NOT IN ('',?)
                     AND NOT EXISTS (SELECT 1 FROM events boundary WHERE boundary.id>? AND boundary.id<events.id
                        AND boundary.kind IN ('doctor_applied','task_finished','issue_opened')
                        AND json_extract(boundary.data,'$.goal')=?)))
                ORDER BY id DESC LIMIT 8""",
                (stop, *labels, row["goal"], row["goal"], stop, row["goal"]),
            ).fetchall()
            result = {}
            for e in events:
                kind = e["kind"]
                item = dict(event=e["id"], kind=kind, label=labels[kind])
                if kind in ("issue_handled", "issue_resolved"):
                    item.update(source=e["source"], label=f"{labels[kind]} {e['source']}")
                elif kind == "manager_state":
                    for change in _replacement_events(db, row["goal"], stop, e, labels):
                        result[change["event"]] = change
                result[e["id"]] = item
            return [result[k] for k in sorted(result)[-8:]]
    except (RunError, OSError, sqlite3.Error):
        return []


def command(home, args):
    action = args.feedback_action
    if action == "issue":
        import sys

        if (
            args.run
            or (args.write and (args.number is not None or args.search))
            or (args.number is not None and args.search)
        ):
            raise RunError("请选择查询编号、--search 或 --write，在 JSON 中指定项目和反馈编号")
        if args.write:
            try:
                body = json.loads(sys.stdin.read(262145))
            except ValueError as exc:
                raise RunError("需要有效的反馈 JSON") from exc
            data = inbox(home, collaborate(home, body, channel="cli")["id"])
        else:
            data = inbox(home, args.number, query=args.search)
        return data, _terminal(encode(data), multiline=True)
    if action == "import":
        if args.run is not None:
            raise RunError("按整个工作区导入，请省略 --run")
        data = import_history(home)
        return (
            data,
            f"导入反馈 {data['added']} 条，跳过已有 {data['existing']} 条，导入评估 {data['assessments']} 份",
        )
    if action == "report":
        data = read_assessment(home, args.run)
        if data is None:
            raise RunError(f"暂无评估，请运行 tenon doctor --evaluate --run {args.run}")
        return data, render_assessment(args.run, data)
    if action == "add":
        row = submit(
            home,
            run=args.run,
            source="manual",
            goal=args.goal,
            title=args.title,
            category=args.category,
            priority=args.priority,
            detail=args.detail,
            evidence=args.evidence,
            suggestion=args.suggestion,
            fingerprint=args.fingerprint,
            image_files=args.image,
        )
    elif action == "set":
        row = update(
            home, args.number, run=args.run, priority=args.priority, status=args.status, note=args.note
        )
    else:
        mark_read = getattr(args, "mark_read", None)
        aggregate = getattr(args, "all_workspaces", False)
        extra = getattr(args, "include_local", None) or []
        if extra and not aggregate:
            raise RunError("请在主反馈库结合 --all-workspaces 使用 --include-local")
        if aggregate:
            if home_path(home) != _root(home) or args.run is not None or mark_read:
                raise RunError("跨工作区汇总仅限主反馈库只读使用，请省略 --run 和 --mark-read")
            mark_read = False
        if mark_read is None:
            mark_read = action == "show" and not getattr(args, "json", True)
        with _store(home, write=mark_read) as db:
            if action in ("list", "log"):
                rows = _rows(db, args, home, aggregate=aggregate)
                if aggregate and action == "list":
                    _include_local(db, rows, args, home)
                render = _summary if action == "list" else _line
                return rows, "\n".join(_terminal(render(r)) for r in rows) or "暂无反馈记录"
            run = _key(home, args.run) if args.run is not None else None
            row = _get(db, args.number, run, aggregate=aggregate)
            if mark_read and row["status"] in UNREAD:
                row = _change(db, row, "read", row["priority"])
            if (
                row["source"] in ("pilot", "manual")
                and db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='images'").fetchone()
            ):
                section = "pilot" if row["source"] == "pilot" and "workspace" not in row else "feedback"
                paths = [
                    str(pilot_images.image_path(_root(home), img[0], section=section))
                    for img in db.execute(
                        "SELECT digest FROM images WHERE feedback_id=? ORDER BY rowid", (row["id"],)
                    )
                ]
                if paths or row["source"] == "pilot":
                    row["images"] = paths
    text = _summary(row)
    if action == "show":
        text += f"\n登记  {row['created']}\n更新  {row['updated']}\n描述  {row['detail']}\n证据  {row['evidence']}"
        if row["suggestion"]:
            text += "\n建议  " + row["suggestion"]
        for image in row.get("images", []):
            text += "\n截图  " + image
        if _can_follow(home, row):
            if later := _followup(home, row):
                row["followup"] = later
                text += "\n后续  " + " → ".join(f"#{e['event']} {e['label']}" for e in later)
    return row, _terminal(text, multiline=action == "show")
