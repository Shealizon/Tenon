"""Immutable Pilot proposals backed by the existing transcript and project intake."""

from datetime import datetime
from hashlib import sha256
import json
import os
import re
from uuid import uuid4

from . import budget, commission, connections, monitor_data, role_models
from .slots import validate_slots
from .state import RunError, encode, now, run_ids

_ENV = ("environment", "system_env", "preset", "reuse")
_FIELDS = {
    *_ENV,
    "collection",
    "title",
    "problem",
    "files",
    "location",
    "mode",
    "strategy",
    "max_agents",
    "lean_slots",
    "budget",
    "models",
    "efforts",
    "evaluate_on_completion",
}


def reference(file):
    """Bind extracted text and, when present, the exact original-file receipt."""
    ref = dict(name=file["name"], key=sha256((file["name"] + "\0" + file["content"]).encode()).hexdigest())
    if file.get("origin"):
        if not isinstance(file["origin"], str):
            raise RunError("原件凭据无效")
        ref["edition"] = sha256(file["origin"].encode()).hexdigest()
    return ref


def matches(expected, actual):
    # Legacy cards predate edition pins. Their existing text keys remain valid.
    return expected.get("key") == actual["key"] and all(
        expected.get(k, actual.get(k)) == actual.get(k) for k in ("name", "edition")
    )


def materialize(db, thread, refs):
    missing = set(range(len(refs)))
    results = [None] * len(refs)
    if missing:
        for row in db.execute(
            """SELECT files FROM messages WHERE thread=? AND id>(SELECT handoff FROM threads WHERE id=?)
               AND files IS NOT NULL ORDER BY id DESC""",
            (thread, thread),
        ):
            for file in json.loads(row["files"]):
                actual = reference(file)
                for i in tuple(missing):
                    if matches(refs[i], actual):
                        results[i] = file
                        missing.remove(i)
            if not missing:
                break
    if missing:
        raise RunError("草案附件已失效，请重新选择文件")
    return results


def manifest(home, files):
    from .references import _origin

    result = []
    for file in files:
        ref = reference(file)
        if file.get("origin"):
            meta = _origin(home, file["origin"], file["content"])
            ref.update({k: meta[k] for k in ("format", "arxiv", "pages", "id") if meta.get(k)})
        result.append(ref)
    return result


def latest(db, key):
    row = db.execute(
        """SELECT card FROM messages WHERE thread=? AND role='pilot'
                     AND id>(SELECT handoff FROM threads WHERE id=?)
                     AND json_extract(card,'$.action')='create' ORDER BY id DESC LIMIT 1""",
        (key, key),
    ).fetchone()
    if row:
        card = json.loads(row[0])
        if card.get("revision") and not card.get("applied"):
            return card


def _signature(problem, lines):
    topics = (
        "等比|等差|级数|数列|series|progression",
        "代数|多项式|群论|域论|polynomial|algebra",
        "素数|数论|整除|同余|prime|number theory",
        "不等式|分析|导数|积分|微分|极限|integral|derivative",
        "图论|组合|计数|graph|combinatori",
        "概率|期望|随机|probability|random",
        "几何|三角|geometr",
        "自然数|加法|乘法|natural number",
    )
    topic = next((i for i, rx in enumerate(topics) if re.search(rx, problem, re.I)), -1)
    return topic, (0 if not lines else 1 if lines <= 350 else 2 if lines <= 1800 else 3)


def estimate(home, data, files):
    """Local empirical range. Keep unrelated / incomplete runs out, never expose their text."""
    topic, size = _signature(data["problem"], sum(len(f["content"].splitlines()) for f in files))
    # An unknown domain or a custom checkout gives no safe basis for comparison.
    if topic < 0 or data.get("environment") or data.get("reuse"):
        return {"count": 0}
    samples = []
    for key in sorted(run_ids(home), reverse=True)[:80]:
        try:
            with monitor_data._read(home, key) as (folder, db, row):
                if row["state"] != "completed":
                    continue
                cfg = json.loads(row["config"])
                if (
                    cfg.get("strategy") != data["strategy"]
                    or cfg.get("mode") != data["mode"]
                    or cfg.get("max_agents") != data["max_agents"]
                    or cfg.get("lean_slots", 0) != data.get("lean_slots", 0)
                    or not monitor_data._local_owner(folder, db)
                ):
                    continue
                preset = cfg.get("preset") or {}
                if (
                    data.get("system_env") != cfg.get("system_env")
                    or any((data.get("preset") or {}).get(k) != preset.get(k) for k in ("id", "version"))
                    or (data.get("model") and data["model"] != cfg.get("model"))
                    or (data.get("models") or {}) != (cfg.get("role_models") or {})
                ):
                    continue
                meter = cfg.get("meter", {})
                if meter.get("incomplete", True) or not meter.get("tokens") or not cfg.get("charged_turns"):
                    continue
                lines = (cfg.get("document") or {}).get("lines", 0)
                other = _signature(cfg.get("request") or "", lines)
                if other != (topic, size):
                    continue
                start, elapsed = None, 0
                for mark in db.execute("""SELECT time,json_extract(data,'$.state') FROM events
                                           WHERE kind='state' ORDER BY id"""):
                    stamp = datetime.fromisoformat(mark[0].replace("Z", "+00:00"))
                    if mark[1] == "running":
                        start = stamp
                    elif start:
                        elapsed += (stamp - start).total_seconds()
                        start = None
                if elapsed > 0:
                    samples.append((cfg["charged_turns"], meter["tokens"], round(elapsed)))
        except (RunError, ValueError, OSError, TypeError, AttributeError, KeyError):
            continue
        if len(samples) >= 20:
            break
    result = {"count": len(samples)}
    if len(samples) >= 3:
        for field, values in zip(("requests", "tokens", "seconds"), zip(*samples)):
            values = sorted(values)
            trim = len(values) // 5
            result[field] = [values[trim], values[-trim - 1]]
        result["confidence"] = "中" if len(samples) >= 8 else "低"
        # Show a rounded recommendation with 25% headroom. Never raise the limit automatically.
        result["suggested"] = max(10, ((result["requests"][1] + 7) // 8) * 10)
    return result


def options(home):
    from .presets import dispatch

    choices = role_models.snapshot({"owner": "llm"}, editable=True, home=home)
    presets = dispatch(home, dict(action="list"))["presets"]
    return dict(
        models=choices["choices"],
        roles=list(choices["roles"]),
        presets=[{k: p[k] for k in ("id", "version", "name")} for p in presets[:40]],
    )


def describe(previous):
    if not previous:
        return None
    data = previous["params"]
    safe = {k: v for k, v in data.items() if k not in ("files", "environment", "location")}
    safe["files"] = [r["name"] for r in data["files"]]
    return dict(
        safe, local_environment=bool(data.get("environment")), local_location=bool(data.get("location"))
    )


def propose(home, run, op, preferences, previous, files, local=""):
    """A model can refer to enumerated assets only. It cannot supply a path or a file body."""
    data = dict(previous["params"]) if previous else {}
    data.update(
        title=op["title"].strip()[:80],
        problem=op["value"].strip(),
        mode=op["mode"],
        max_agents=op["max_agents"],
    )
    if op.get("collection") is not None:
        from .collections import example_links, read

        if not op["collection"] or op["collection"] != example_links(read(home))["group"]:
            data["collection"] = op["collection"]
    if op.get("lean_slots") is not None:
        data["lean_slots"] = op["lean_slots"]
    if not previous:
        from .preferences import load as run_preferences

        profile = run_preferences(home)
        if profile:
            if type(data["max_agents"]) is int:
                data["max_agents"] = min(data["max_agents"], profile["max_agents"])
            elif data["max_agents"] is None:
                data["max_agents"] = profile["max_agents"]
            data["lean_slots"] = profile["lean_slots"]
            data["mode"] = profile["mode"]
    if preferences.get("mode_explicit") and not previous:
        data["mode"] = preferences.get("mode", "economy")
    system = op.get("environment", "keep")
    if system != "keep" or not previous:
        for field in _ENV:
            data.pop(field, None)
        if system == "local" or system == "keep" and local:
            if not local:
                raise RunError("请先选择本机 Lean 环境")
            data["environment"] = local
        elif system == "keep" and preferences.get("preset"):
            data["preset"] = preferences["preset"]
        elif system == "keep" or system in ("mathlib", "basic"):
            data["system_env"] = preferences.get("system_env", "mathlib") if system == "keep" else system
        elif system.startswith("reuse:"):
            project = system[6:]
            if not project or project != run:
                raise RunError("仅可复用当前已核验工程")
            data["reuse"] = project
        else:
            p = next((p for p in options(home)["presets"] if p["id"] == system), None)
            if not p:
                raise RunError("请选择列出的 Lean 预设")
            data["preset"] = dict(id=system, version=p["version"])
    if op.get("strategy", "keep") != "keep":
        data["strategy"] = op["strategy"]
    if op.get("evaluate_on_completion") is not None:
        data["evaluate_on_completion"] = op["evaluate_on_completion"]
    if op.get("location") == "default":
        data.pop("location", None)
    changes = {c["field"]: c["value"] for c in op.get("budget", [])}
    if changes:
        old_floor = data.get("budget", {}).get("min_remaining_percent")
        data["budget"] = {**data.get("budget", {}), **budget.validate(changes)}
        if old_floor:
            data["budget"]["min_remaining_percent"] = max(
                old_floor, data["budget"].get("min_remaining_percent") or 0
            )
    overrides = {m["role"]: m["model"] or None for m in op.get("models", [])}
    if overrides:
        data["models"] = {**data.get("models", {}), **overrides}
    by_name = {f["name"]: f for f in files}
    selected = op.get("attachments")
    if selected is None and previous:
        selected = [r["name"] for r in data["files"]]
    if selected is None:
        selected = []
    if not isinstance(selected, list) or any(not isinstance(n, str) for n in selected):
        raise RunError("请按附件列表中的完整文件名选择资料")
    if any(sum(f["name"] == name for f in files) > 1 for name in selected):
        raise RunError("附件重名，请先选择具体版本")
    if any(name not in by_name for name in selected):
        raise RunError("请按附件列表中的完整文件名选择资料")
    return make(home, run, data, [by_name[name] for name in selected], preferences, previous)


def make(home, run, params, files, preferences, previous=None):
    from .startup import STRATEGIES
    from .protocol import DEFAULT_TOOLCHAIN

    data = {k: v for k, v in params.items() if k in _FIELDS}
    data.setdefault("strategy", "auto")
    data.setdefault("title", "")
    data.setdefault("problem", "")
    data.setdefault("evaluate_on_completion", False)
    validate_slots("max_agents", data.get("max_agents"))
    validate_slots("lean_slots", data.setdefault("lean_slots", 0))
    if (
        data.get("mode") not in ("fast", "economy")
        or data["strategy"] not in STRATEGIES
        or type(data["evaluate_on_completion"]) is not bool
        or not isinstance(data.get("problem"), str)
        or len(data["problem"].strip()) > 50000
        or (not files and not data["problem"].strip())
        or not isinstance(data.get("title"), str)
        or len(data["title"]) > 80
        or sum(bool(data.get(k)) for k in _ENV) > 1
    ):
        raise RunError("请检查项目名称、委托、环境和运行配置")
    if not any(data.get(k) for k in _ENV):
        data["system_env"] = "mathlib"
    if data.get("system_env") and data["system_env"] not in ("mathlib", "basic"):
        raise RunError("请选择有效的系统环境")
    commission.validate_documents(files)
    data["files"] = manifest(home, files)
    roles = data.get("models", {})
    defaults = connections.defaults(home)
    routes = connections.for_project(
        defaults,
        roles,
        home=home,
        efforts=data.get("efforts"),
        available=role_models.snapshot({"owner": "llm"}, editable=True, home=home),
    )
    data["models"] = roles
    domains = connections.domains(home, routes["model"], routes["role_models"])
    limits = data.get("budget", {})
    if not isinstance(limits, dict):
        raise RunError("预算设置无效")
    limits = dict(budget.validate(limits)) if limits else {}
    floor = max(preferences.get("min_remaining_percent") or 0, preferences.get("project_floor") or 0)
    if floor:
        limits["min_remaining_percent"] = max(floor, limits.get("min_remaining_percent") or 0)
    stats = estimate(home, dict(data, models=routes["role_models"], model=routes["model"]), files)
    from .preferences import load as run_preferences

    configured = run_preferences(home).get("max_turns")
    limits.setdefault("max_turns", configured or 60)
    if configured and not previous and limits.get("max_turns"):
        limits["max_turns"] = min(limits["max_turns"], configured)
    data["budget"] = budget.validate(limits)
    env = data.get("preset")
    name = ""
    if env:
        from . import presets

        if (
            not isinstance(env, dict)
            or set(env) - {"id", "version", "name"}
            or not {"id", "version"} <= env.keys()
        ):
            raise RunError("请选择一个具体的预设版本")
        with presets._db(home) as db:
            match = presets._load(db, env["id"], presets._version(env["version"]))
            if match.get("external"):
                raise RunError("外部源码预设仅支持隔离核验，请选择已整理的预设或内置环境")
            name = match["name"]
            data["preset"] = dict(id=env["id"], version=env["version"])
    label = ""
    if data.get("collection"):
        from .collections import group

        label = group(home, data["collection"])["name"]
    return dict(
        type="action",
        action="create",
        collection_name=label,
        proposal=uuid4().hex,
        run=run,
        params=data,
        domains=domains,
        connection_version=defaults["version"],
        toolchain=DEFAULT_TOOLCHAIN.split(":v")[-1] if data.get("system_env") else "",
        revision=previous["revision"] + 1 if previous else 1,
        estimate=stats,
        presetName=name,
        presetVersion=env["version"] if env else None,
    )


def save(db, thread, previous, card, reply, files=(), *, activity=None, unread=False):
    if previous:
        # Keep the last explicit limits visible even if the new proposal removes them.
        card["priorBudget"] = previous["params"]["budget"]
        db.execute(
            """UPDATE messages SET card=json_set(card,'$.superseded',1)
                      WHERE thread=? AND json_extract(card,'$.proposal')=?""",
            (thread, previous["proposal"]),
        )
    names = [dict(name=f["name"]) for f in files] if files else []
    db.execute(
        "INSERT INTO messages(thread,time,role,text,card,names,files,activity,unread) VALUES(?,?,'pilot',?,?,?,?,?,?)",
        (
            thread,
            now(),
            reply,
            encode(card) if card else None,
            encode(names) if names else None,
            encode(files) if files else None,
            encode(activity) if activity else None,
            unread,
        ),
    )
    db.execute("UPDATE threads SET updated=? WHERE id=?", (now(), thread))


def receipt(db, thread, run, proposal):
    """Recover a confirmed project without reapplying any action, even after a home chat moves."""
    if not isinstance(proposal, str) or not proposal:
        return None
    row = db.execute(
        """SELECT m.card,t.run FROM messages m JOIN threads t ON t.id=m.thread
                        WHERE m.thread=? AND m.role='pilot' AND json_extract(m.card,'$.proposal')=?
                        AND json_extract(m.card,'$.applied')=1""",
        (thread, proposal),
    ).fetchone()
    if row:
        card = json.loads(row["card"])
        if (
            card.get("action") == "create"
            and card.get("project")
            and card.get("run") == run
            and row["run"] == (run if card.get("background") else run or card["project"])
        ):
            result = dict(id=card["project"], applied=True)
            if card.get("background"):
                result["background"] = True
            return result


def _preset_for_editor(card):
    preset = card["params"]["preset"]
    name = card["presetName"]
    if "presetVersion" not in card:
        # Cards created before the version had its own field stored a display label.
        name = name.removesuffix(f" · v{preset['version']}")
    return dict(preset, name=name)


def dispatch(home, thread, run, command, data, config, *, language=None):
    from .pilot import _at, _settings, _store

    if not thread:
        raise RunError("请选择对话")
    with _store(home) as db:
        if command == "confirm_draft":
            done = receipt(db, thread, run, data.get("proposal"))
            if done:
                return done
        row = db.execute("SELECT * FROM threads WHERE id=? AND run=?", (thread, run)).fetchone()
        if not row:
            raise RunError("对话与项目不匹配")
        if command == "commission_file":
            msg = _at(db, row, data.get("at"), ("user", "pilot"))
            if msg["id"] <= row["handoff"]:
                raise RunError("附件不在当前对话范围内")
            files = [f for f in json.loads(msg["files"] or "[]") if f["name"] == data.get("name")]
            if len(files) != 1:
                raise RunError("请选择当前对话中的附件")
            file = files[0]
            pin = manifest(home, files)[0]
            if ("key" in data or "edition" in data) and not matches(data, pin):
                raise RunError("附件版本已变化，请重新选择")
            result = {**file, "pages": pin.get("pages"), "rawDigest": pin.get("id")}
            if pin.get("format") == "pdf":
                result["arxiv"] = pin.get("arxiv")
            return result
        if command in ("preview_file", "download_file"):
            token = data.get("key")
            requested = {k: data[k] for k in ("key", "edition") if k in data}
            item = materialize(db, thread, [requested])[0]
            if command == "preview_file":
                return item
            from . import papers

            for entry in db.execute(
                """SELECT card FROM messages WHERE thread=? AND card IS NOT NULL
                AND id>(SELECT handoff FROM threads WHERE id=?) ORDER BY id DESC""",
                (thread, thread),
            ):
                for paper in json.loads(entry[0]).get("papers", []):
                    for file in paper["files"]:
                        if file["key"] == token and matches(file, reference(item)):
                            return papers.read(home, file["id"], item.get("name"))
            raise RunError("当前对话没有该原件")
        prefs = _settings(db, config, home)
        if prefs["access"] != "confirm":
            raise RunError("助手处于只读模式")
        if row["pending"] or row["archived"] or row["preset"]:
            raise RunError("请在空闲的普通对话中操作")
        current = latest(db, thread)
        if not current or current["proposal"] != data.get("proposal"):
            raise RunError("委托已更新，请查看最新版本")
        if command == "update_draft":
            params = data["draft"]
            if not isinstance(params, dict) or params.keys() - _FIELDS - {"request_id"}:
                raise RunError("无效的委托字段")
            files = params.get("files", [])
            card = make(home, run, params, files, prefs, current)
            original = current["params"]["files"]
            extra = [f for f in files if not any(matches(ref, reference(f)) for ref in original)]
            save(db, thread, current, card, "已更新委托。", extra)
            return dict(ok=True)
        if command == "undo_draft":
            if current["revision"] < 2:
                raise RunError("没有更早的版本")
            rows = db.execute(
                """SELECT card FROM messages WHERE thread=? AND role='pilot'
                               AND json_extract(card,'$.action')='create' ORDER BY id DESC LIMIT 2""",
                (thread,),
            ).fetchall()
            prev = json.loads(rows[1][0])
            for key in ("superseded", "sources", "papers"):
                prev.pop(key, None)
            prev.update(revision=current["revision"] + 1, proposal=uuid4().hex)
            save(db, thread, current, prev, "已恢复上一版委托。")
            return dict(ok=True)
        params = current["params"]
        if params.get("system_env"):
            from .protocol import DEFAULT_TOOLCHAIN

            if command == "confirm_draft" and current.get("toolchain") != DEFAULT_TOOLCHAIN.split(":v")[-1]:
                raise RunError("Lean 版本已更新，请修改并重新确认")
        payload = dict(params, files=materialize(db, thread, params["files"]))
        if (
            any("edition" in f for f in params["files"])
            and manifest(home, payload["files"]) != params["files"]
        ):
            raise RunError("委托附件版本已变化，请重新确认")
        if command == "get_draft":
            if params.get("preset"):
                payload["preset"] = _preset_for_editor(current)
            return payload
        floor = max(prefs.get("min_remaining_percent") or 0, prefs.get("project_floor") or 0)
        if floor > (params["budget"].get("min_remaining_percent") or 0):
            raise RunError("订阅保留下限已提高，请修改并重新确认")
        if command != "confirm_draft":
            raise RunError("无效的委托操作")
        background = data.get("background", False)
        if type(background) is not bool or (background and (data.get("start") or run)):
            raise RunError("后台创建仅支持首页的待启动委托")
        # Reserve this transcript, not the whole Pilot DB, during Lake preparation.
        token = "draft_" + current["proposal"]
        db.execute("UPDATE threads SET pending=?,pid=? WHERE id=?", (token, os.getpid(), thread))

    def record_receipt(key):
        with _store(home) as db:
            current.update(applied=True, project=key)
            if background:
                current["background"] = True
            db.execute(
                "UPDATE messages SET card=? WHERE thread=? AND json_extract(card,'$.proposal')=?",
                (encode(current), thread, current["proposal"]),
            )
            changed = db.execute(
                """UPDATE threads SET run=?,updated=?,pending=NULL,pid=NULL,
                          model_thread=CASE WHEN ? THEN model_thread END WHERE id=? AND pending=?""",
                (run if background else run or key, now(), background, thread, token),
            )
            if not changed.rowcount:
                raise RunError("委托已更新，请查看最新版本")

    try:
        result = commission.create(
            home,
            dict(payload, request_id=token, connection_version=current.get("connection_version", 0)),
            start=data.get("start", False),
            language=language,
            expected_domains=current.get("domains", []),
            _receipt=record_receipt,
            **({"background_setup": True} if background else {}),
        )
        return dict(result, background=True) if background else result
    except Exception:
        with _store(home) as db:
            db.execute("UPDATE threads SET pending=NULL,pid=NULL WHERE id=? AND pending=?", (thread, token))
        raise
