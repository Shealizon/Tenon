"""Private, cross-project feedback. Only the host writes automatic reports."""

from contextlib import closing, contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import sqlite3

from tenon.portable import owned, private_dir, write_private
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


def _public(row):
    result = dict(row)
    scope, _, result["run"] = result["run"].rpartition(":")
    if scope:
        result["workspace"] = scope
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
    with closing(sqlite3.connect(uri, uri=True, timeout=5)) as db, db:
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
            db.execute("""CREATE TABLE IF NOT EXISTS assessments (
                run TEXT PRIMARY KEY, data TEXT NOT NULL)""")
            db.execute("""CREATE TABLE IF NOT EXISTS images (
                feedback_id INTEGER NOT NULL, digest TEXT NOT NULL, PRIMARY KEY(feedback_id,digest))""")
        elif not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name=?", (table,)).fetchone():
            # Concurrent first submission is not committed yet.
            yield None
            return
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


def _get(db, number, run=None):
    if type(number) is not int or not 0 < number < 2**63:
        raise RunError("反馈编号无效")
    row = db.execute("SELECT * FROM reports WHERE id=?", (number,)).fetchone() if db else None
    if not row or (run is not None and row["run"] != run):
        raise RunError("未找到对应反馈")
    return _public(row)


def _event(db, row, actor, before=None, note=""):
    old = before or {}
    db.execute(
        """INSERT INTO events
        (feedback_id,time,actor,previous_status,status,previous_priority,priority,note)
        VALUES (?,?,?,?,?,?,?,?)""",
        (
            row["id"],
            row["updated"],
            actor,
            old.get("status"),
            row["status"],
            old.get("priority"),
            row["priority"],
            note,
        ),
    )


def _save_images(db, home, number, images):
    if not images:
        return
    root = _root(home)
    local = home_path(home)
    if root != local:
        # Publish only the images approved with this report. Never open the
        # primary workspace's Pilot store or retain links into another workspace.
        for key in images:
            data = pilot_images.read_bytes(local, key)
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
                db.execute(
                    """SELECT * FROM reports
                WHERE run=? AND source=? AND goal=? AND fingerprint=?""",
                    (run, source, goal, fingerprint),
                ).fetchone()
            )
        row = _get(db, result.lastrowid)
        _save_images(db, home, row["id"], images)
        _event(db, row, source)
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
                    dest.executemany(
                        """INSERT INTO events
                        (feedback_id,time,actor,previous_status,status,previous_priority,priority,note)
                        VALUES (?,?,?,?,?,?,?,?)""",
                        src.execute(
                            """SELECT ?,time,actor,previous_status,status,previous_priority,priority,note
                            FROM events WHERE feedback_id=? ORDER BY id""",
                            (ids[old], old),
                        ),
                    )
                if (
                    "images" in tables
                    and row["source"] == "pilot"
                    and row["fingerprint"].startswith("pilot:")
                ):
                    images = src.execute("SELECT digest FROM images WHERE feedback_id=?", (old,))
                    _save_images(dest, home, ids[old], [r[0] for r in images])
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
    create = add("add", "为 --run 指定的项目登记反馈")
    create.add_argument("--category", choices=CATEGORIES, required=True)
    create.add_argument("--priority", type=str.upper, choices=PRIORITIES, required=True)
    create.add_argument("--goal", default="", help="关联的目标 ID")
    create.add_argument("--title", required=True, help="标题")
    create.add_argument("--detail", required=True, help="现象、影响和复现条件")
    create.add_argument("--evidence", required=True, help="事件编号或测量数据")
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
    log = add("log", "查看登记和处理日志")
    log.add_argument("number", type=int, metavar="ID", nargs="?")
    log.add_argument("--after", type=int, default=0, help="仅查看此序号之后的日志")
    for query in (listing, log):
        query.add_argument("--goal")
        query.add_argument("--source", choices=SOURCES)
        query.add_argument("--category", choices=CATEGORIES)
        query.add_argument("--status", type=_status, choices=STATUSES, help=status_help)
        query.add_argument("--priority", type=str.upper, choices=PRIORITIES)


def _rows(db, args, home):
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
            _get(db, args.number, run)
            where.append("r.id=?")
            values.append(args.number)
        where.append("e.id>?")
        values.append(args.after)
    if not db:
        return []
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
        sql = """SELECT id,run,goal,source,category,priority,status,title,created,updated FROM reports r"""
    if where:
        sql += " WHERE " + " AND ".join(where)
    if log:
        sql += " ORDER BY e.id"
    elif latest is not None:
        sql += " ORDER BY r.id DESC LIMIT ?"
        values.append(latest)
    else:
        sql += " ORDER BY priority,updated DESC,id DESC"
    return [_public(row) for row in db.execute(sql, values)]


def _origin(row):
    return (row["workspace"][:12] + "/" if "workspace" in row else "") + row["run"]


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
    for parent in dict.fromkeys(p for p in names if isinstance(p, str) and p and p != goal):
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
            or goal not in data["previous"]
            or goal not in data["removed"]
            or goal in data["children"]
        ):
            continue
        prefix = f"上级 {parent} "
        yield dict(event=route["id"], kind="route", goal=parent, label=prefix + "已改线")
        for event in db.execute(
            """SELECT id,kind FROM events WHERE id>?
                AND kind IN ('route','replanned','split','conditional','accepted','invalidated','refuted')
                AND json_extract(data,'$.goal')=? ORDER BY id""",
            (route["id"], parent),
        ):
            kind = event["kind"]
            if kind in ("route", "replanned", "split"):
                break
            yield dict(event=event["id"], kind=kind, goal=parent, label=prefix + labels[kind])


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
        )
    elif action == "set":
        row = update(
            home, args.number, run=args.run, priority=args.priority, status=args.status, note=args.note
        )
    else:
        mark_read = getattr(args, "mark_read", None)
        if mark_read is None:
            mark_read = action == "show" and not getattr(args, "json", True)
        with _store(home, write=mark_read) as db:
            if action in ("list", "log"):
                rows = _rows(db, args, home)
                render = _summary if action == "list" else _line
                return rows, "\n".join(_terminal(render(r)) for r in rows) or "暂无反馈记录"
            row = _get(db, args.number, _key(home, args.run) if args.run is not None else None)
            if mark_read and row["status"] in UNREAD:
                row = _change(db, row, "read", row["priority"])
            if row["source"] == "pilot":
                row["images"] = [
                    str(
                        pilot_images.image_path(
                            _root(home), img[0], section="feedback" if "workspace" in row else "pilot"
                        )
                    )
                    for img in db.execute("SELECT digest FROM images WHERE feedback_id=?", (row["id"],))
                ]
    text = _summary(row)
    if action == "show":
        text += f"\n登记  {row['created']}\n更新  {row['updated']}\n描述  {row['detail']}\n证据  {row['evidence']}"
        if row["suggestion"]:
            text += "\n建议  " + row["suggestion"]
        for image in row.get("images", []):
            text += "\n截图  " + image
        if (
            row["source"] == "doctor"
            and row["goal"]
            and row["fingerprint"].startswith("stop:")
            and row.get("workspace", "") == _scope(home)
        ):
            if later := _followup(home, row):
                row["followup"] = later
                text += "\n后续  " + " → ".join(f"#{e['event']} {e['label']}" for e in later)
    return row, _terminal(text, multiline=action == "show")
