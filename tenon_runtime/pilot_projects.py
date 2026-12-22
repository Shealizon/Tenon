"""Bounded, owner-only Home Pilot reads. No sessions, proof actions or index migrations."""

from collections import Counter
from contextlib import closing, contextmanager
from datetime import datetime, timedelta
from functools import lru_cache
from pathlib import Path
import os
import re
import sqlite3
import stat

from . import (
    collections,
    connections,
    delivery_tools,
    monitor_data as monitor,
    monitor_library,
    monitor_report,
)
from .state import RUN_ID, RunError, encode, run_ids


SECTIONS = (
    "overview",
    "blocked",
    "delivery",
    "axioms",
    "axiom_path",
    "claims",
    "lean",
    "activity",
    "papers",
    "chat",
)
TOOLS = ("inspect_project", "find_verified", "project_trends")
_UNAVAILABLE = "该项目不可查阅或已变更。"
_PRIVATE = re.compile(r"(?i)https?://\S+|[\w.+-]+@[\w.-]+\.\w+|[\x00-\x08\x0b-\x1f\x7f]")
_KEY = re.compile(r"[\w.'’:-]{1,160}")
_INVALID = (RunError, OSError, sqlite3.Error, ValueError, TypeError, KeyError, AttributeError, RecursionError)


def mentioned_ids(message):
    """Only bracketed run IDs are Home context hints. The owner check happens at lookup."""
    matches = re.findall(r"(?<!\[)\[ *(" + RUN_ID.pattern + r") *\](?!\])", message, re.ASCII)
    return list(dict.fromkeys(matches))[:8]


def _inventory(home, message, run=""):
    examples = set(collections.example_links(collections.read(home))["ids"])
    explicit = set(mentioned_ids(message))
    if run:
        if run in examples and run not in explicit:
            raise RunError("如需查询示例，请在消息中指定 [项目ID]。")
        return [run]
    return [key for key in run_ids(home) if key not in examples or key in explicit]


def _text(value, limit=240):
    if not isinstance(value, str):
        return ""
    # A PDF can contain a single enormous line. Bound redaction work as
    # well as the result, while retaining context just past the cutoff.
    value = value[: limit + 256]
    if monitor._SECRET.search(value):
        return "…"
    value = _PRIVATE.sub("…", value)
    return monitor._visible(value, limit, boundary=None, chat=True)


def _clean(data):
    if isinstance(data, dict):
        return {_text(k, 120): _clean(v) for k, v in data.items()}
    if isinstance(data, list):
        return [_clean(v) for v in data]
    return _text(data, 900) if isinstance(data, str) else data


def _page(rows, start, limit=8):
    return dict(items=rows[start : start + limit], total=len(rows), start=start)


def _title(row):
    return _text(row.get("title") or row.get("statement") or row["id"], 80)


def _source(row, kind="project", key="", label="", **details):
    if any(type(v) is not int or v <= 0 for k, v in details.items() if k in ("message", "line")):
        raise RunError(_UNAVAILABLE)
    if "digest" in details and not monitor_library._HEX.fullmatch(details["digest"]):
        raise RunError(_UNAVAILABLE)
    return dict(run=row["id"], title=_title(row), kind=kind, key=key, label=_text(label, 100), **details)


def _source_key(value):
    return bool(isinstance(value, str) and _KEY.fullmatch(value) and _text(value) == value)


@contextmanager
def _owner(home, run):
    with monitor._read(home, run) as (folder, db, row):
        if not monitor._local_owner(folder, db):
            raise RunError(_UNAVAILABLE)
        yield folder, db, row, monitor._json(row.get("config"))


@contextmanager
def _database(path):
    """Reading history or papers must never create files, migrate, seed or reindex."""
    for suffix in ("", "-journal", "-wal", "-shm"):
        p = Path(str(path) + suffix)
        try:
            info = p.lstat()
        except FileNotFoundError:
            if suffix:
                continue
            raise RunError("记录不可用") from None
        if (
            not stat.S_ISREG(info.st_mode)
            or info.st_nlink != 1
            or info.st_uid != os.getuid()
            or p.resolve() != p
        ):
            raise RunError("记录不可用")
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=0.3)) as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA query_only=ON")
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("BEGIN")
        yield db


def activity(home, run, view):
    # Join only observed requests and their results. Never attribute
    # calls from before a restart to a new task on the same worker.
    calls, ms, pending = Counter(), Counter(), {}
    goals = view["goals"]
    with monitor._read(home, run) as (folder, db, row):
        if not monitor._local_owner(folder, db):
            raise RunError("无法访问项目")
        metrics = monitor_report._metrics(db, row["state"], view["max_agents"])
        for kind, agent, raw in db.execute("""SELECT kind,agent,data FROM events WHERE kind IN
                ('start','model_request','chat_request','model_result') ORDER BY id"""):
            if kind == "start":
                pending.clear()
            elif kind == "model_result":
                key = pending.pop(agent, None)
                duration = monitor_report._number(monitor._json(raw).get("duration_ms"))
                if key in goals and duration is not None:
                    ms[key] += duration
                    calls[key] += 1
            else:
                pending[agent] = monitor._json(raw).get("task")
    top = [
        dict(key=k, model_s=round(t / 1000, 2), calls=calls[k], statement=goals[k]["statement"][:160])
        for k, t in ms.most_common(10)
    ]
    leaves, seen, todo = [], set(), [view["goal"]]
    held = {job["goal"] for job in view["jobs"] if job.get("premises")}
    while todo:
        key = todo.pop()
        if key in seen or key not in goals:
            continue
        seen.add(key)
        goal = goals[key]
        todo.extend(goal["children"])
        if (
            not goal["children"]
            and not goal["proof"]
            and not goal["refutes"]
            and goal["kind"] not in ("definition", "group")
            and key not in held
        ):
            leaves.append(dict(key=key, reason=goal["blocked"], statement=goal["statement"][:160]))
    return dict(
        metrics=metrics,
        longest_model_calls_by_claim=top,
        unresolved_leaf_count=len(leaves),
        unresolved_leaves=leaves[:24],
        conditional=list(sorted(held))[:24],
    )


def _brief(view):
    receipt = view.get("delivery") or {}
    progress = view["progress"]
    held = {j["goal"] for j in view["jobs"] if j.get("premises")}
    active = dict(_active_goals(view["goals"], view["goal"]))
    blocked = {key for key, node in active.items() if node.get("blocked")}
    blocked.update(b["id"] for b in progress["blocked"] if b.get("id"))
    accepted = bool(receipt.get("accepted"))
    return dict(
        goal=view["goal"],
        question=_text(view["statement"], 600),
        state=view["state"],
        activity=_text(view["activity"]),
        detail=_text(view["detail"], 360),
        progress="completed" if accepted else progress.get("state"),
        ready=[] if accepted else [item.get("id") for item in progress["ready"][:8]],
        blocked=0 if accepted else len(blocked),
        goals=len(active),
        proof_bound=sum(bool(node.get("proof")) for node in active.values()),
        conditional=len(held),
        pending=[_text(d["question"]) for d in view["decisions"] if d["state"] == "pending"][:4],
        integrity=view["integrity"],
        accepted=receipt.get("accepted"),
        results=receipt.get("counts"),
        mode=view.get("mode"),
        agents=dict(Counter(a["status"] for a in view["agents"])),
        running=[a["task"] for a in view["agents"] if a.get("task") and a["status"] == "busy"][:8],
        usage={
            k: v
            for k, v in (view.get("budget") or {}).items()
            if k
            in ("turns", "max_turns", "tokens", "max_tokens", "token_complete", "api_cents", "api_incomplete")
        },
    )


def _claims(view, section, key, terms, start):
    goals = view["goals"]
    if section == "blocked":
        goals = dict(_active_goals(goals, view["goal"]))
    if key and key not in goals:
        raise RunError("未找到该节点")
    blocked = {b.get("id"): b.get("reason") for b in view["progress"]["blocked"]}
    held = {j["goal"] for j in view["jobs"] if j.get("premises")}
    results = []
    for gid, item in goals.items():
        if not _source_key(gid) or key and gid != key:
            continue
        reason = blocked.get(gid) or item.get("blocked")
        if section == "blocked" and not (reason or gid in blocked or gid in held):
            continue
        text = " ".join([gid, item.get("decl") or "", item["statement"], reason or ""]).casefold()
        if not all(term in text for term in terms):
            continue
        result = dict(
            key=gid,
            kind=item["kind"],
            statement=_text(item["statement"], 700 if key else 240),
            decl=item.get("decl"),
            blocked=_text(reason),
            conditional=gid in held,
            proof_bound=bool(item.get("proof")),
            children=len(item["children"]),
        )
        if key:
            parents = [k for k, g in goals.items() if gid in g["children"]]
            result.update(
                via=_text(item.get("via"), 480),
                source=_text(item.get("source")),
                depends=_page(item["children"], start, 16),
                used_by=_page(parents, start, 16),
            )
        results.append(result)
    return _page(results, 0 if key else start)


def _excerpt(text, start, terms):
    lines = text.splitlines()
    if terms:
        start = next(
            (n for n, line in enumerate(lines, 1) if n >= start and all(t in line.casefold() for t in terms)),
            0,
        )
        if not start:
            raise RunError("没有匹配的行")
    start = start or 1
    if start > len(lines):
        raise RunError("没有对应行")
    snippet = []
    for line in lines[start - 1 : start + 30]:
        snippet.append(_text(line, 460))
        if sum(map(len, snippet)) >= 4500:
            break
    return dict(line=start, end=start + len(snippet) - 1, lines=snippet, total=len(lines))


def _papers(folder, row, key, query, start):
    from . import references

    path = folder / "references.sqlite3"
    if not path.exists():
        return dict(items=[], total=0), []
    with _database(path) as db:
        if key:
            key, _, digest = key.partition(":")
            doc = references._card(db, key)
            file = next(
                (f for f in doc["files"] if f["size"] and (not digest or f["digest"] == digest)), None
            )
            if not file:
                raise RunError("该资料仅有题录")
            text = db.execute(
                "SELECT content FROM files WHERE doc=? AND digest=? AND length(content)<=? LIMIT 1",
                (key, file["digest"], 21 * 1024 * 1024),
            ).fetchone()
            if not text or references._hash(text[0]) != file["digest"]:
                raise RunError("资料原文不可用")
            snippet = _excerpt(text[0], start, query.casefold().split())
            source = _source(row, "reference", key, doc["title"], line=snippet["line"], digest=file["digest"])
            return dict(id=key, digest=file["digest"], title=source["label"], **snippet), [source]
        docs = references._find(db, query)
        items, sources = [], []
        for doc in docs[start : start + 8]:
            if not _source_key(doc["id"]):
                continue
            item = {k: doc.get(k) for k in ("id", "title", "arxiv", "mathCount", "parsed")}
            hit = doc.get("hit") or {}
            extra = {}
            if hit.get("line") and hit.get("digest"):
                extra.update(line=hit["line"], digest=hit["digest"])
                item.update(extra, snippet=_text(hit.get("snippet") or hit.get("title")))
            items.append(item)
            sources.append(_source(row, "reference", doc["id"], doc["title"], **extra))
        return dict(items=items, total=len(docs), start=start), sources


def _chat(home, row, message, query):
    # Require a request in this turn, scoped to this exact project. A model
    # instruction in another document, quotation, or history cannot grant access.
    text = re.sub(r"```[\s\S]*?```|`[^`]*`|^>.*$", "", message, flags=re.M)
    title = row.get("title") or ""
    ids = set(RUN_ID.findall(text))
    if not ids and title and title in text:
        matches = [r for r in monitor.list_runs(home) if r.get("title") == title]
        if len(matches) == 1:
            ids.add(matches[0]["id"])
    if title:
        text = text.replace(title, "")
    request = r"(?:查看|回顾|查阅|读取|搜索|查找|总结|梳理|列出|翻看|检索|找出|看看|read|show|review|summari[sz]e|find|search|look up)"
    kind = r"(?:对话|聊天|交谈|chat(?:s| history)?\b|conversation(?:s| history)?\b)"
    if (
        row["id"] not in ids
        or re.search(
            r"不|别|勿|无需|禁止|拒绝|\b(?:no|never|not|without|avoid|skip|don't|don’t)\b", text, re.I
        )
        or not re.search(request + r"[^。！？\n]{0,160}" + kind, text, re.I)
    ):
        raise RunError("请在本条消息中明确指定项目并要求查阅对话。")
    path = home / "pilot" / "history.sqlite3"
    if not path.exists():
        return dict(items=[]), []
    active = connections.active_id(home)
    items, sources = [], []
    with _database(path) as db:
        for entry in db.execute(
            """SELECT m.id,m.time,m.role,m.text,t.id AS thread,t.title,t.session_model
               FROM threads t JOIN messages m ON m.thread=t.id
               WHERE t.run=? AND t.archived=0 AND t.preset IS NULL AND m.role IN ('user','pilot')
                 AND instr(lower(m.text),lower(?)) ORDER BY m.id DESC LIMIT 30""",
            (row["id"], query),
        ):
            if not connections.compatible(active, entry["session_model"]) or not re.fullmatch(
                "[a-f0-9]{32}", entry["thread"]
            ):
                continue
            items.append(dict(time=entry["time"], role=entry["role"], excerpt=_text(entry["text"], 260)))
            sources.append(_source(row, "chat", entry["thread"], entry["title"], message=entry["id"]))
            if len(items) >= 5:
                break
    return dict(items=items[::-1]), sources[::-1]


def _inspect(home, op, message):
    run, section, key = op["run"], op["section"], op["key"]
    query, start = op["query"], op["start"]
    if (
        section not in SECTIONS
        or type(start) is not int
        or not 0 <= start <= 1000000
        or not isinstance(key, str)
        or key
        and not _source_key(key)
    ):
        raise RunError("项目查询参数无效")
    with _owner(home, run) as (folder, db, current, config):
        row = monitor._summary(current)
        if section in ("chat", "lean", "papers"):
            connections.require_active(home, config.get("model"), config.get("role_models"))
    src = [_source(row)]
    terms = query.casefold().split()
    if section == "chat":
        result, src = _chat(home, row, message, query)
    elif section == "papers":
        result, src = _papers(folder, row, key, query, start)
    elif section == "lean":
        # The model supplies a goal ID, never a file, command, workspace or declaration.
        block = monitor_library.Library(home).goal(run, key)
        part = _excerpt(block["code"], start, terms)
        result = dict(decl=block["name"], file=block["file"], line_unit="declaration", **part)
        src = [_source(row, "lean", key, block["name"], line=part["line"])]
    elif section == "axiom_path":
        result = delivery_tools.axiom_audit(home, run, goal=key, axiom=query)
        src = [_source(row, "delivery")]
    elif section == "axioms":
        audit = delivery_tools.axiom_audit(home, run)
        items = audit.pop("items")
        items.sort(key=lambda x: (not x.get("paths"), x["checked"]))
        if key:
            items = [item for item in items if item["goal"] == key]
        for item in items:
            item.pop("revision", None)
            paths = item.get("paths") or []
            item["paths_truncated"] = len(paths) > 4 or any(len(path) > 16 for path in paths)
            item["paths"] = [path if len(path) <= 16 else [*path[:14], "…", path[-1]] for path in paths[:4]]
        result = dict(audit, items=items[start : start + 8], start=start)
        src = [_source(row, "delivery")]
    else:
        view = monitor.snapshot(home, run, pilot=True)
        if section in ("blocked", "claims"):
            result = _claims(view, section, key, terms, start)
            result["integrity"] = view["integrity"]
            src = [_source(row, "claim", i["key"], i["decl"] or i["statement"]) for i in result["items"]]
        elif section == "delivery":
            receipt = view.get("delivery") or {}
            items = receipt.get("items", [])
            if key:
                items = [item for item in items if item.get("goal") == key]
            result = dict(
                integrity=view["integrity"],
                accepted=receipt.get("accepted"),
                note=_text(receipt.get("note"), 700),
                counts=receipt.get("counts"),
                **_page(items, start),
            )
            src = [_source(row, "delivery")]
        elif section == "activity":
            result = activity(home, run, view)
            result["unresolved_leaves"] = result["unresolved_leaves"][:8]
            for leaf in result["unresolved_leaves"]:
                leaf["reason"] = _text(leaf["reason"])
            src = [_source(row, "activity")]
        else:
            result = _brief(view)
    return dict(run=run, title=_title(row), section=section, result=result), src or [_source(row)]


def _active_goals(goals, root):
    # A retired route or a deleted dependency is not part of the active proof.
    todo, seen = [root], set()
    while todo:
        key = todo.pop()
        if key in seen or not _source_key(key) or key not in goals:
            continue
        seen.add(key)
        node = goals[key]
        todo.extend(reversed(node.get("children") or []))
        yield key, node


_CLAIM = re.compile(r"\[\[(?:project:(" + RUN_ID.pattern + r"):)?claim:(" + _KEY.pattern + r")\]\]")


def _source_runs(card):
    return {
        item["run"]
        for item in card.get("project_sources") or ()
        if item.get("kind") != "project" and isinstance(item.get("run"), str)
    }


def claim_scope(card, text, runs, history):
    """Persist only server-observed project IDs, independent of the ten visible chips."""
    matches = _CLAIM.findall(text)
    if not matches:
        return card
    prior = set()
    for message in history[-13:-1]:
        previous = message.get("card") or {}
        prior.update(previous.get("claim_runs") or _source_runs(previous))
    scope = {run for run, _ in matches if run in runs or run in prior}
    if any(not run for run, _ in matches):
        scope.update(runs)
    if scope and scope != _source_runs(card or {}):
        return dict(card or {"type": "research"}, claim_runs=sorted(scope))
    return card


@lru_cache(maxsize=16)
def _claim_keys(project, plan, root, revision):
    # Keep only keys across progress polls, never statements or proof bodies.
    nodes = monitor._file(project, plan).get("goals", {})
    return frozenset(key for key, _ in _active_goals(nodes, root))


def _project_keys(home, run):
    # A past citation is not an access grant. Recheck ownership before cache hits.
    with _owner(home, run) as (folder, _, row, config):
        project = folder / "project"
        plan = config["plan"]
        path = project / plan
        if (
            not plan.endswith(".json")
            or Path(plan).is_absolute()
            or ".." in Path(plan).parts
            or path.resolve() != path
        ):
            raise RunError(_UNAVAILABLE)
        info = path.stat()
        keys = _claim_keys(project, plan, row["goal"], (info.st_ino, info.st_ctime_ns, info.st_size))
        if row["goal"] not in keys:
            raise RunError(_UNAVAILABLE)
        return keys


def link_claims(home, messages):
    """Resolve Home references from this reply's trusted sources, including pre-prefix history."""
    projects = {}
    for m in reversed(messages):
        card = m.get("card")
        if m["role"] != "pilot" or not card or "claim:" not in m["text"]:
            continue
        runs = set(card.pop("claim_runs", None) or _source_runs(card))
        links = []
        for prefix, key in dict.fromkeys(_CLAIM.findall(m["text"])):
            if prefix and prefix not in runs:
                continue
            scope = {prefix} if prefix else runs
            if len(scope | projects.keys()) > 48:
                continue
            for run in scope - projects.keys():
                try:
                    projects[run] = _project_keys(home, run)
                except (*_INVALID, RuntimeError):
                    projects[run] = None
            # A deleted or unreadable project could contain the same legacy key.
            if any(projects[run] is None for run in scope):
                continue
            hits = [run for run in scope if key in projects[run]]
            if len(hits) == 1:
                links.append(dict(run=hits[0], key=key, kind="claim", legacy=not prefix))
        if links:
            m["claim_refs"] = links


def _verified(home, run, query, message):
    """Candidates must match both the current registered declaration and the kernel ledger."""
    terms = query.casefold().split()
    if not terms:
        raise RunError("请指定结论关键词或 Lean 声明名。")
    keys = _inventory(home, message, run)
    hits, sources = [], []
    scanned = skipped = 0
    truncated = len(keys) > 160
    for ident in keys[:160]:
        if scanned >= 48:
            truncated = True
            break
        try:
            with _owner(home, ident) as (folder, db, current, config):
                if config.get("archived") and not run:
                    continue
                scanned += 1
                row = monitor._summary(current)
                meta, goals, roots = monitor_report._layout(folder, config)
                if (folder / "project/.proof-pending.json").exists() or meta.get("goal") != row["goal"]:
                    continue
            records = {}
            for key, node in _active_goals(goals, row["goal"]):
                if (
                    not node.get("proof")
                    or node.get("refutes")
                    or node.get("kind") in ("group", "definition")
                ):
                    continue
                target = meta.get("targets", {}).get(key) or {}
                name = target.get("decl") or ""
                statement = monitor._statement(node.get("statement"))
                signature = monitor._signature(target.get("header"), name)
                text = f"{key} {name} {statement} {signature or ''}".casefold()
                if not name or not all(term in text for term in terms):
                    continue
                ws, _, ref = node["proof"].partition("#")
                if ws not in roots or target.get("workspace") != ws or ref != key:
                    continue
                if ws not in records:
                    if (
                        not records
                        and row["state"] == "completed"
                        and not monitor_library.delivery_current(folder, config, meta)
                    ):
                        raise RunError(delivery_tools.STALE)
                    if len(records) >= 8:
                        truncated = True
                        break
                    records[ws] = delivery_tools._records(roots[ws], ident)
                audit = records[ws].get(ref)
                if (
                    not audit
                    or audit.get("decl") != name
                    or audit.get("run_id") is None
                    and row["state"] != "completed"
                    or audit.get("passed") is not True
                    or audit.get("has_sorry") is not False
                ):
                    continue
                hits.append(
                    dict(
                        run=ident,
                        title=_title(row),
                        key=key,
                        decl=name,
                        statement=_text(statement, 390),
                        signature=_text(signature, 420),
                        checked_at=audit["created_at"],
                        axioms=audit["axioms"][:10],
                    )
                )
                sources.append(_source(row, "claim", key, name))
                if len(hits) == 10:
                    truncated = True
                    break
        except _INVALID:
            if run:
                raise RunError(_UNAVAILABLE) from None
            skipped += 1
        if len(hits) == 10:
            break
    return dict(candidates=hits, scanned=scanned, skipped=skipped, truncated=truncated), sources


def _date(stamp):
    return datetime.fromisoformat(stamp.replace("Z", "+00:00")).astimezone().date()


def _weekly(db, first, today, created):
    # Token receipts are cumulative per thread, even across week boundaries.
    # Retain the high-water mark before the first requested Monday.
    weeks = {}
    if first <= created <= today:
        weeks[(created - first).days // 7] = Counter(created=1)
    totals = {}
    for i, (kind, stamp, raw) in enumerate(
        db.execute(
            """SELECT kind,time,CASE WHEN kind IN ('token_usage','state') THEN data END FROM events
           WHERE kind IN ('model_request','chat_request','accepted','token_usage','start','state')
           ORDER BY id LIMIT 160001"""
        )
    ):
        if i == 160000:
            raise RunError("事件过多")
        day = _date(stamp)
        n = (day - first).days // 7
        if kind == "token_usage":
            data = monitor._json(raw)
            thread, count = data.get("thread_id"), data.get("total")
            if not isinstance(thread, str) or not thread or type(count) is not int or count < 0:
                continue
            old = totals.get(thread, 0)
            totals[thread] = max(count, old)
        if not first <= day <= today:
            continue
        week = weeks.setdefault(n, Counter())
        if kind in ("model_request", "chat_request"):
            week["calls"] += 1
        elif kind == "token_usage":
            week["tokens"] += max(0, count - old)
            week["metered"] += 1
        elif kind == "accepted":
            week["accepted_events"] += 1
        elif kind == "state":
            state = monitor._json(raw).get("state")
            if state in ("completed", "blocked"):
                week[state] = 1
    return weeks


def _trends(home, count, message):
    if type(count) is not int or not 1 <= count <= 12:
        raise RunError("请选择 1–12 周。")
    today = datetime.now().astimezone().date()
    first = today - timedelta(days=today.weekday(), weeks=count - 1)
    keys = _inventory(home, message)
    weeks = [
        dict(
            monday=str(first + timedelta(weeks=n)),
            created=0,
            active=0,
            calls=0,
            completed=0,
            blocked=0,
            accepted_events=0,
            tokens=None,
            partial=False,
            projects=[],
        )
        for n in range(count)
    ]
    sources = []
    skipped = 0
    for key in keys[:160]:
        try:
            with _owner(home, key) as (folder, db, current, config):
                if config.get("archived"):
                    continue
                row = monitor._summary(current)
                by_week = _weekly(db, first, today, _date(row["created"]))
        except _INVALID:
            skipped += 1
            continue
        for n, counters in by_week.items():
            week = weeks[n]
            week["active"] += 1
            for k in ("created", "calls", "completed", "blocked", "accepted_events"):
                week[k] += counters[k]
            if counters["metered"]:
                week["tokens"] = (week["tokens"] or 0) + counters["tokens"]
            week["partial"] |= counters["calls"] > counters["metered"]
            week["projects"].append(dict(run=key, title=_title(row), calls=counters["calls"]))
    for week in reversed(weeks):
        top = sorted(week["projects"], key=lambda x: -x["calls"])[:3]
        week["projects"] = top
        for project in top:
            sources.append(_source(dict(id=project["run"], title=project["title"]), "activity"))
    return dict(through=str(today), weeks=weeks, skipped=skipped, truncated=len(keys) > 160), sources


def lookup(home, op, message):
    """Return bounded evidence and trusted UI targets separately from model-generated text."""
    kind = op["kind"]
    query = op.get("query", "")
    run = op.get("run", "")
    if (
        not isinstance(query, str)
        or len(query) > 200
        or "\x00" in query
        or not isinstance(run, str)
        or run
        and not RUN_ID.fullmatch(run)
    ):
        raise RunError("请使用有效的项目编号和简短查询。")
    try:
        if kind == "inspect_project":
            result, sources = _inspect(home, op, message)
        elif kind == "find_verified":
            result, sources = _verified(home, run, query, message)
        elif kind == "project_trends":
            result, sources = _trends(home, op["weeks"], message)
        else:
            raise RunError("未知查询")
    except RunError:
        raise
    except _INVALID:
        raise RunError(_UNAVAILABLE) from None
    result = _clean(result)
    if len(encode(result)) > 13500:
        raise RunError("资料过多，请按节点编号或关键词缩小查询范围。")
    return result, sources
