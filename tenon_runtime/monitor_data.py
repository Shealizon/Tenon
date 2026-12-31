"""Read-only project queries shared by local clients.

Use a short SQLite read transaction for each poll. No role session, owner
lock creation, Lean process, new log entry or proof recovery is involved.
The event window is bounded, but counters and job states cover the full run.
"""

from collections import defaultdict
from contextlib import closing, contextmanager
from datetime import datetime
from functools import lru_cache
import json
import os
from pathlib import Path
import re
import sqlite3
import stat
from threading import Lock, local

from tenon.kernel_gate import located_errors
from tenon.portable import lease_fd, open_local, owned, relative_path, user_id
from .activity import Activity, readings
from .declarations import MODULE, source_header
from .report import RunClock
from .scheduling import effective_mode
from .slots import MAX_SLOTS, slot_limit
from .state import FINISHED, JOURNAL_IO_DETAIL, LIVE, UNPREPARED, RUN_ID, RunError, run_ids, run_path


EVENT_LIMIT = 2000
RECENT_EVENTS = 64
# On macOS, overlapping mode=ro and mode=rw SQLite connections in one
# process can fail at BEGIN IMMEDIATE. Only serialize the short DB sections
# of the same project. File reads, response writes and other runs stay free.
_journal_locks = defaultdict(Lock)
_journal_thread = local()
_EVENT_FIELDS = (
    "actor actor_type role channel task goal job job_id workspace tool assignee "
    "author submitter assigned_by verifier duration_ms success ok outcome "
    "error_type revision reused version state request number items text detail "
    "question reason extra_turns recovered batch keep decl task_id parent_task_id priority status model effort "
    "category retry delay_ms checkpoint joint"
).split()
_SECRET = re.compile(
    r"(?i)\b(?:bearer\s+|sk-[a-z\d_-]{8,}|(?:[\w-]*(?:password|token|api[_-]?key|secret))"
    r"[\"']?\s*[:=]|--(?:token|api-key)\s+)"
)
_PATH = re.compile(r"(?:[A-Za-z]:[\\/]|(?<![a-zA-Z0-9_.])~?/)[^\s,，。；;、<>\"'`]+")
_BODY = re.compile(r"(?m)```|:=\s*by\b|^\s*(?:theorem|lemma|def|exact|apply|simp|rw|have|intro)[ \t]+")
_PROOF = re.compile(r"(?m)```|:=\s*by\b|^\s*(?:exact|apply|simp|rw|have|intro)[ \t]+")
_TEX = re.compile(r"^(.+?\.tex)(?:\s+第\s*.+行)?$", re.I)
_CHAT_LINK = re.compile(r"(?P<url>https?://[^\s<>\"'\x60()]+)|" + _PATH.pattern, re.I)


def _redact_link(match):
    token = match[0]
    if match.groupdict().get("url"):
        return token if "@" not in token else "…"
    # A slash after a mathematical numerator often introduces a denominator,
    # e.g. N(c₀/D,w) or (s+1)/((a-b)(a+bs)). Keep absolute paths private.
    previous = match.string[max(match.start() - 1, 0) : match.start()]
    # A typed map in inline math can look like a Windows drive followed
    # by folders. Only admit a complete, narrowly specified TeX signature.
    if (
        re.fullmatch(
            r"[A-Za-z]:\\mathbb\{[A-Z]\}(?:\^\w)?\\(?:to|rightarrow)\\mathbb\{[A-Z]\}(?:\^\w)?\$",
            token,
        )
        and match.string[: match.start()].count("$") % 2
    ):
        return token
    if re.match(r"[a-zA-Z]:\\(?:mathbb|mathcal|mathbf|mathrm|mathfrak)\{", token) and not re.search(
        r"[/\\][\w.-]+[/\\]", token
    ):
        return token
    if (
        previous
        and re.match(r"[)\]}₀-₉⁰¹²³⁴-⁹α-ωΑ-Ω]", previous)
        and (
            re.match(r"/(?:[(\[{]|\d|[a-zA-Zα-ωΑ-Ω](?![\w./\\]))", token)
            # Preserve a measure denominator such as (...)/|K|≤δ^(−η).
            or re.fullmatch(r"/\|[A-Za-zα-ωΑ-Ω]\|(?:[≤≥=≠][A-Za-zα-ωΑ-Ω\d₀-₉^_()+{}−-]+)?\$?", token)
        )
        and not re.search(r"[/\\][\w.-]+[/\\]", token)
    ):
        return token
    # Do not let a redacted token swallow the closing math delimiter and
    # pair the opening dollar with a different equation further down.
    return "…$" if token.endswith("$") and match.string[: match.start()].count("$") % 2 else "…"


def _visible(value, limit=1200, *, boundary=_BODY, chat=False):
    """Retain short status messages, not code dumps, local paths or credentials."""
    if not isinstance(value, str):
        return value if isinstance(value, (int, bool)) else None
    if len(value) > limit:
        value = value[: limit - 1] + "…"
    if _SECRET.search(value):
        return "已隐藏敏感信息"
    code = boundary.search(value) if boundary is not None else None
    if code:
        value = value[: code.start()].rstrip() + " …"
    return (_CHAT_LINK if chat else _PATH).sub(_redact_link, value)


def _statement(value):
    if not isinstance(value, str):
        return ""
    from .scope import validate_math_text

    try:
        validate_math_text(value)
    except RunError:
        return "原文含损坏字符，请对照委托原文和 Lean 声明"
    return _short_statement(value) if len(value) <= 2048 else _visible(value, 20000, boundary=_PROOF)


# Only memoize pure presentation of bounded strings. Never cache a goal,
# a file lookup, a proof verdict, a database snapshot or an access decision.
@lru_cache(maxsize=2048)
def _short_statement(value):
    return _visible(value, 20000, boundary=_PROOF)


def _origin(value):
    if not isinstance(value, str):
        return ""
    tex = _TEX.fullmatch(value)
    if tex:
        value = Path(tex[1].replace("\\", "/")).name + value[tex.end(1) :]
    return _visible(value)


def _instruction(data):
    # Only the short, recorded handoff, never a prompt or a tool payload.
    text = data.get("instruction")
    if not isinstance(text, str):
        return ""
    text = re.split(r"`(?:by|exact|apply|simp|rw|have|intro|refine|theorem|lemma|def)\b", text, 1)[0]
    return _visible(text, 280)


def _diagnosis(text):
    """Keep the target error visible when a long Lake trace precedes it."""
    if not isinstance(text, str) or "error" not in text:
        return {}
    target = re.search(r"(?m)^lake build \+([\w.']+)", text)
    module = target[1].replace(".", "/") + ".lean" if target else ""
    errors = []
    matches = list(located_errors(text))
    for index, hit in enumerate(matches):
        name = hit[2].replace("\\", "/").removeprefix("./")
        if not name.endswith(".lean"):
            continue
        if module and name.endswith("/" + module):
            name = module
        if not re.fullmatch(r"[\w.'/\-]+", name) or name.startswith("/") or ".." in name:
            name = name.rsplit("/", 1)[-1]
        end = matches[index + 1].start() if index + 1 < len(matches) else len(text)
        message = hit[5].removeprefix("error: ")
        if path := _PATH.search(message):
            message = message[: path.start()] + "…"
        lines = [f"{name}:{hit[3]}:{hit[4]}  {message}"]
        for line in text[hit.end() : end].splitlines()[1:]:
            if (
                line.startswith(
                    ("error:", "warning:", "info:", "trace:", "Some required targets", "lake build ")
                )
                or "LEAN_PATH=" in line
                or _SECRET.search(line)
                or _PATH.search(line)
            ):
                break
            lines.append(line)
        errors.append((name != module, _visible("\n".join(lines).rstrip())))
    if not errors:
        return {}
    errors.sort(key=lambda entry: entry[0])
    detail = _visible(errors[0][1].splitlines()[0], 180)
    full = "\n".join(dict.fromkeys(item[1] for item in errors))[:4500]
    return {"detail": detail, **({"diagnostic": full} if full != detail else {})}


def checkpoint_diagnosis(text):
    """The journal is durable. Record just one safe line, never the Lake transcript."""
    detail = _diagnosis(text).get("detail")
    if detail:
        return detail
    # An unlocated failure may be a short Tenon explanation. Do not expose
    # command lines, absolute paths, credentials or the build environment.
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith(("lake ", "lean ", "warning:", "trace:", "info:", "LEAN_PATH=")):
            continue
        if _PATH.search(line) or _SECRET.search(line) or _BODY.search(line):
            continue
        return _visible(line, 180)
    return ""


def _fields(data, names):
    return {k: _visible(data[k]) for k in names if k in data}


def _json(text, kind=dict):
    try:
        value = json.loads(text)
    except (ValueError, TypeError, RecursionError):
        return kind()
    return value if isinstance(value, kind) else kind()


def _file(folder, name, kind=dict):
    if not isinstance(name, str) or not relative_path(name) or ".." in Path(name).parts:
        return kind()
    path = folder / name
    try:
        if (
            path.suffix == ".json"
            and path.is_file()
            and path.resolve() == path
            and path.stat().st_size <= 16 * 1024 * 1024
        ):
            return _json(path.read_bytes(), kind)
    except (OSError, ValueError, RuntimeError):
        pass
    return kind()


def _alive(folder):
    # Journal.owned() opens the file for append. A monitor must never create it.
    lock = folder / "owner.lock"
    if lock.is_symlink() or not lock.is_file():
        return False
    try:
        os.close(lease_fd(lock, probe=True))
    except BlockingIOError:
        return True
    except FileNotFoundError:
        return False
    return False


class SnapshotUnavailable(RunError):
    """The journal exists but cannot currently provide a consistent snapshot."""


class JournalReentryError(RuntimeError):
    """Programming error, not a missing project or transient SQLite failure."""


@contextmanager
def _journal_entry(run_id):
    """Reject recursion before either a timed or an untimed lock acquisition."""
    if not hasattr(_journal_thread, "held"):
        _journal_thread.held = set()
    held = _journal_thread.held
    if run_id in held:
        raise JournalReentryError("同一线程不能重复进入当前项目的日志事务")
    held.add(run_id)
    try:
        yield
    finally:
        held.remove(run_id)


@contextmanager
def _journal_guard(run_id):
    with _journal_entry(run_id), _journal_locks[run_id]:
        yield


@contextmanager
def _read(home, run_id):
    if not isinstance(run_id, str) or not RUN_ID.fullmatch(run_id):
        raise RunError("无效的运行 ID")
    with _journal_guard(run_id), _read_folder(run_path(home, run_id), run_id) as data:
        yield data


@contextmanager
def _read_folder(folder, run_id):
    """Read a resolved or quarantined project under the caller's journal mutex."""
    path = folder / "runtime.sqlite3"
    if (
        folder.parent.is_symlink()
        or folder.is_symlink()
        or not path.is_file()
        or any(Path(str(path) + suffix).is_symlink() for suffix in ("", "-wal", "-shm", "-journal"))
    ):
        raise RunError("找不到运行记录")
    try:
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=0.3)) as db:
            db.row_factory = sqlite3.Row
            db.execute("PRAGMA query_only=ON")
            db.execute("PRAGMA trusted_schema=OFF")
            db.execute("BEGIN")
            record = db.execute("SELECT * FROM run WHERE id=?", (run_id,)).fetchone()
            if not record:
                raise RunError("运行记录与目录不符")
            row = dict(record)
            progress = _json(row.get("progress"))
            if row["state"] in LIVE and not _alive(folder):
                row.update(state="interrupted", detail="后台进程已退出，可以从本项目的记录恢复。")
            if row["state"] == "preparing" and not _alive(folder):
                row.update(state="setup_failed", detail="准备中断，委托与附件已保留")
            row["statement"] = progress.get("statement") or row["goal"]
            row["progress"] = progress
            yield folder, db, row
    except (sqlite3.Error, OSError, KeyError) as exc:
        raise SnapshotUnavailable("暂时无法读取运行记录") from exc


def _stop_kind(data):
    """Classify project state changes independently of proof-task incidents."""
    if data.get("state") not in ("blocked", "paused"):
        return None
    detail = str(data.get("detail") or "")
    if detail.startswith("无法读取有效的订阅剩余额度"):
        return "quota_stops"
    if re.match(r"已收到 [\d,]+ 轮响应", detail) or detail.startswith(
        ("本轮已用完 ", "Token 已用 ", "Token 用量记录不完整", "API 费用", "API 预估费用", "订阅剩余 ")
    ):
        return "budget_stops"
    return "project_blocks" if data.get("state") == "blocked" else None


# A list row must not carry the error text. Only publish a closed set of
# display codes. Preserve the raw event and original run detail for audit.
_FAILURE = (
    ("protocol", re.compile(r"\(unsupported_protocol\)", re.I)),
    (
        "credentials",
        re.compile(
            r"登录(?:状态)?(?:已)?(?:过期|失效)|请.{0,8}登录|身份验证失败|鉴权失败|authentication failed|unauthorized|not logged in|invalid_api_key",
            re.I,
        ),
    ),
    ("quota", re.compile(r"模型服务额度受限|usage_limit|insufficient_quota|额度已用完", re.I)),
    ("client-config", re.compile(r"Codex rejected config/read \(api_error\)|\(client_config\)", re.I)),
    ("model-service", re.compile(r"模型服务异常，已停止新请求|\(api_error\)", re.I)),
    ("environment-import", re.compile(r"Mathlib 导入失败")),
    ("resources", re.compile(r"系统文件或内存资源不足|当前进程文件余量不足|本机资源仍在占用|too many open files|\(resources\)", re.I)),
    ("storage", re.compile(r"磁盘空间不足|no space left on device|ENOSPC", re.I)),
    ("io", re.compile(r"disk i/o error|磁盘读写|读写磁盘失败|无法写入运行记录|磁盘读写错误", re.I)),
    ("check-timeout", re.compile(r"(?:Lean|核验|验证|编译).{0,10}(?:超时|timed out)", re.I)),
    (
        "timeout",
        re.compile(
            r"Codex turn timed out|(?:模型|model|codex)(?:响应|请求|连续两次请求| (?:request|response))?\s*(?:超时|timed out|timeout)",
            re.I,
        ),
    ),
    ("response", re.compile(r"模型回复格式异常|invalid model response", re.I)),
    (
        "connection",
        re.compile(
            r"连接模型服务失败|无法连接.*模型|(?:模型|model service).{0,40}connection (?:refused|reset)|网络连接中断",
            re.I,
        ),
    ),
    ("verification", re.compile(r"核验未通过|核验失败|验证未通过|verification failed", re.I)),
)


def _failure_code(row):
    if row.get("state") not in ("failed", "setup_failed", "interrupted"):
        return None
    text = row.get("detail")
    if isinstance(text, str):
        for code, pattern in _FAILURE:
            if pattern.search(text[:8192]):
                return code
    return {"setup_failed": "setup", "interrupted": "interrupted"}.get(row["state"], "unknown")


def _summary(row):
    fields = _fields(row, ("id", "goal", "statement", "created", "updated", "state"))
    if code := _failure_code(row):
        fields["failure_code"] = code
    if _stop_kind(row) == "budget_stops":
        fields["budget_paused"] = True
    config = _json(row.get("config"))
    title = config.get("title")
    if config.get("language") in ("en", "zh-CN"):
        fields["language"] = config["language"]
    for key in ("favorite", "archived"):
        if config.get(key) is True:
            fields[key] = True
    if isinstance(title, str) and title.strip():
        fields["title"] = _visible(title, 80, boundary=None)
    return fields


def matches_document(home, run, *, language, version, digest):
    """Permit a display translation only for the pinned document it accompanies."""
    with _read(home, run) as (_, _, row):
        config = _json(row.get("config"))
    return (
        config.get("language") == language
        and config.get("display_labels") == version
        and isinstance(config.get("document"), dict)
        and config["document"].get("sha256") == digest
    )


def _budget_near_limit(config):
    """Read the counters already in the catalog row without scanning events."""
    meter = config.get("meter")
    meter = meter if isinstance(meter, dict) else {}
    for key, used in (
        ("max_turns", config.get("charged_turns")),
        ("max_tokens", None if meter.get("incomplete") else meter.get("tokens")),
        ("max_responses", meter.get("responses")),
        ("max_api_cents", None if meter.get("api_incomplete") else meter.get("api_cents")),
    ):
        limit = config.get(key)
        if type(limit) is int and limit > 0 and type(used) is int and used * 10 >= limit * 9:
            return True
    return False


def _catalog_outcome(folder, db, row, config):
    """Opt-in target summary for the shelf. Do not read transcripts or reconstruct a timeline."""
    from collections import Counter
    from .graph import _live, project
    from .monitor_library import _binding_stamp, delivery_current

    review = {"review": True}
    if row["state"] not in ("completed", "paused", "blocked"):
        return None
    commission = _commission(db)
    receipt = _delivery(folder, row, commission)
    if not receipt:
        return review if row["state"] == "completed" else None
    items, counts = receipt["items"], receipt["counts"]
    keys = {item["goal"] for item in items}
    if not keys or len(keys) != len(items):
        return review
    actual = Counter(item["status"] for item in items)
    if set(actual) - {"proved", "refuted", "blocked", "pending"} or any(
        type(counts.get(key, 0)) is not int or counts.get(key, 0) != actual[key]
        for key in actual.keys() | counts.keys()
    ):
        return review
    if row["state"] == "paused" and not receipt.get("refutation_record"):
        return review if "refutation_record" in receipt else None
    if db.execute("SELECT 1 FROM decisions WHERE state='pending' LIMIT 1").fetchone():
        return review
    if row["state"] == "blocked" and _stop_kind(row) != "project_blocks":
        return None
    # Incomplete reports cannot grant acceptance. Only use them to show a verified block.
    if not receipt.get("accepted") and not receipt.get("all_answered"):
        if row["state"] == "blocked" and counts.get("blocked"):
            return {"counts": counts, "total": len(items)}
        return None
    stamp = _binding_stamp(folder / "project", config.get("plan"))
    meta = _file(folder / "project", ".proof-project.json")
    originals = {}
    goals = _goals(folder, config.get("plan"), row["goal"], meta, originals=originals)
    targets = meta.get("targets", {})
    current = _delivery(folder, row, commission, goals=originals, targets=targets)
    if not current or current != receipt:
        return review
    checked = {}
    if not delivery_current(folder, config, meta, commission, checked=checked):
        return review
    inventory = (_json(commission["data"]).get("scope") or {}) if commission else {}
    view = dict(id=row["id"], state=row["state"], goal=row["goal"], scope=inventory,
                goals=goals, delivery=current, integrity=None)
    valid, _, _ = _live(folder, config, meta, view, checked, originals)
    if view.get("reference_scope") == "refresh" or stamp != _binding_stamp(folder / "project", config.get("plan")):
        return review
    project(view, targets, {}, current=valid, numbered=False)
    status = _delivery_status(view, _delivery_boundary(db, row), True)
    items = current["items"]
    if status == "accepted":
        if (keys != _delivery_inventory(view)
                or current.get("reuse_error") or current.get("all_proved") is False
                or any(i["status"] != "proved" or goals[i["goal"]]["proof_status"] != "proved" for i in items)):
            return review
    elif status != "refuted":
        return review
    return dict(counts=current["counts"], total=len(items))


def list_runs(home: Path, *, outcomes=False) -> list[dict]:
    """A broken or concurrently removed run must not hide the other runs."""
    home = Path(home).expanduser().resolve()
    if (home / "runs").is_symlink():
        return []
    runs = []
    for key in (outcomes if isinstance(outcomes, set) else run_ids(home)):
        try:
            with _read(home, key) as (folder, db, row):
                item = _summary(row)
                if row["state"] in ("blocked", "paused"):
                    # A catalog entry has no current proof evidence. Keep the
                    # saved receipt separate from the live project verdict.
                    receipt = _delivery(folder, row, catalog=db)
                    if receipt and receipt.get("all_answered") is True and "refutation_record" in receipt:
                        item["refutation_record"] = receipt["refutation_record"] and _published(
                            receipt, _delivery_boundary(db, row)
                        )
                config = _json(row.get("config"))
                if outcomes:
                    try:
                        summary = _catalog_outcome(folder, db, row, config)
                        if summary:
                            item["outcome"] = summary
                    except (OSError, ValueError, TypeError, KeyError, AttributeError, RecursionError, RunError):
                        item["outcome"] = {"review": True}
                # A restored copy may carry both IDs. The last segment identifies
                # the direct parent without looking up any other project.
                parents = (config.get("duplicated_from"), config.get("restored_from"))
                prefix = config.get("usage_prefix")
                if isinstance(prefix, list) and prefix and isinstance(prefix[-1], dict):
                    source = prefix[-1].get("id")
                else:
                    source = None if all(parents) else parents[0] or parents[1]
                if (
                    isinstance(source, str)
                    and RUN_ID.fullmatch(source)
                    and source in parents
                    and source != key
                ):
                    item["copy_source"] = source
                if row["state"] in ("paused", "running") and _budget_near_limit(config):
                    item["budget_near_limit"] = True
                if row["state"] == "paused":
                    from .commission import editable

                    item["prepared"] = editable(db, row, config)
                item["mode"] = _visible(effective_mode(config.get("mode"), row["state"]))
                if isinstance(config.get("files"), list):
                    item["files"] = [
                        _visible(Path(f).name, 255, boundary=None)
                        for f in config["files"]
                        if isinstance(f, str)
                    ]
                runs.append(item)
        except RunError:
            continue
    return sorted(runs, key=lambda r: r["created"], reverse=True)


def _external_claims(config):
    return (
        config.get("preset")
        or config.get("reuse")
        or (config.get("environment") and not config.get("system_env"))
    )


def _numbering_history(db):
    scope = db.execute(
        "SELECT id,time,data FROM events WHERE kind='commission' ORDER BY id LIMIT 1"
    ).fetchone()
    history = db.execute(
        "SELECT * FROM events WHERE kind IN ('split','replanned','route') "
        "OR (kind='tool_call' AND json_extract(data,'$.tool')='plan.split') ORDER BY id"
    ).fetchall()
    return scope, [_event(dict(e)) for e in history]


def claim_index(home, key, *, include_dependencies=True, include_headers=False):
    """Only the fields needed by the browser's existing Claim numbering, on explicit search."""
    with _read(home, key) as (folder, db, row):
        if not _local_owner(folder, db):
            raise RunError("无法查阅此项目")
        config = _json(row.get("config"))
        plan = config.get("plan")
        scope, events = _numbering_history(db)
    meta = _file(folder / "project", ".proof-project.json")
    goals = _goals(folder, plan, row["goal"], meta)
    fields = ("kind", "statement", "children", "refutes", "decl", "source", "file")
    from .graph import external_blocks, number

    view = dict(
        id=key,
        goal=row["goal"],
        scope=_scope(scope, folder),
        events=events,
        goals=goals,
    )
    refutations = include_dependencies and any(g.get("refutes") for g in goals.values())
    if include_dependencies and (
        refutations
        or config.get("preset_digest")
        or (config.get("prior_proofs") or {}).keys() - {g.get("proof") for g in goals.values()}
    ):
        current = snapshot(home, key)
        if refutations and not current.get("integrity"):
            for k, g in goals.items():
                g["proof_status"] = current["goals"].get(k, {}).get("proof_status")
        prior = current.get("proof_dependencies", {}).get("nodes", {})
        if prior:
            view["proof_dependencies"] = dict(
                nodes={
                    k: _fields(
                        g, (*fields, "workspace", "display_id", "version", "short_name", "verified", "paper")
                    )
                    | ({"preset": g["preset"]} if g.get("preset") else {})
                    for k, g in prior.items()
                }
            )
    counts = number(view)
    external = _external_claims(config)
    if include_dependencies and (external or refutations):
        from .monitor_library import Library, source_blocks

        try:
            blocks = Library(home).read(key)["blocks"] if refutations else source_blocks(home, key)
            view["external_blocks"] = [
                b for b in external_blocks(view, counts, blocks) if external or b.get("refutes")
            ]
        except (OSError, RunError):
            # An unavailable source snapshot must not hide the active goals.
            pass
    if include_headers:
        fields += ("header",)
    view["goals"] = {k: {field: g.get(field) for field in (*fields, "display_id")} for k, g in goals.items()}
    for k, goal in goals.items():
        if goal.get("paper"):
            view["goals"][k]["paper"] = goal["paper"]
        if goal.get("modules"):
            view["goals"][k]["modules"] = [_fields(m, ("file", "decl")) for m in goal["modules"]]
    return view


def _route(data):
    """Only publish the mathematical plan and references, never a model session."""
    item = _fields(data, ("version", "via", "reason"))
    for field in ("children", "steps", "previous", "removed", "affected", "declared"):
        if isinstance(data.get(field), list):
            item[field] = [_visible(k) for k in data[field] if isinstance(k, str)]
    if isinstance(data.get("children_info"), list):
        item["children_info"] = [
            dict(
                _fields(child, ("id", "kind")),
                source=_origin(child.get("source")),
                statement=_statement(child.get("statement")),
            )
            for child in data["children_info"]
            if isinstance(child, dict) and isinstance(child.get("id"), str)
        ]
    return item


def _event(row):
    data = _json(row["data"])
    result = _fields(data, _EVENT_FIELDS)
    if (
        row["kind"] == "state"
        and data.get("state") in ("paused", "blocked", "completed", "failed", "stopped")
        and (metrics := readings(data.get("resource_sample")))
    ):
        result["resource_sample"] = metrics
    if row["kind"] == "state" and (failure := _failure_code(data)):
        result["failure_code"] = failure
    if row["kind"] == "state" and (stop := _stop_kind(data)):
        result["stop"] = stop
    if row["kind"] == "stall_assessed":
        for key in ("work_ms", "attempts", "since_event", "minimum_ms", "minimum_attempts"):
            if type(data.get(key)) is int and data[key] >= 0:
                result[key] = data[key]
        for key in ("eligible", "prolonged", "unavailable"):
            if type(data.get(key)) is bool:
                result[key] = data[key]
    if row["kind"] == "rejected":
        result.update(_diagnosis(data.get("detail")))
    if row["kind"] == "prepared" and isinstance(data.get("previous_usage"), dict):
        result["previous_usage"] = {
            k: n
            for k, n in data["previous_usage"].items()
            if k in ("requests", "tokens", "responses", "api_cents") and type(n) in (int, float) and n >= 0
        }
    if row["kind"] == "token_usage":
        # No raw provider turn or thread identifiers cross the monitor boundary.
        for key in ("charged_tokens", "last"):
            if type(data.get(key)) is int and data[key] >= 0:
                result[key] = data[key]
    if row["kind"] == "request_rejected":
        from .budget import local_denial

        result["local_denial"] = local_denial(data)
    if data.get("tool") == "verify.run" and row["kind"] in ("tool_started", "tool_call"):
        if isinstance(data.get("call_id"), str) and re.fullmatch(r"[\w-]{1,64}", data["call_id"]):
            result["call_id"] = data["call_id"]
    if data.get("operation") == "replan" and (
        row["kind"] in ("brief_status", "resume_failed")
        or (
            row["kind"] == "brief"
            and data.get("approved_by") == "local"
            and data.get("actor") in ("pilot", "local")
        )
    ):
        result["operation"] = "replan"
    if row["kind"] == "intake_stalled" and type(data.get("count")) is int:
        result["count"] = data["count"]
    if row["kind"] == "route_wait":
        result["waiting_for"] = [_visible(k) for k in data.get("waiting_for", []) if isinstance(k, str)]
    if row["kind"] == "refutation_reconnected":
        result.update(_fields(data, ("parent",)))
    if row["kind"] in ("partial_started", "partial_verified", "start"):
        result.update(_fields(data, ("manual", "recheck")))
    if row["kind"] == "verification_progress":
        result.update(
            _fields(
                data,
                (
                    "phase",
                    "partial",
                    "total",
                    "done",
                    "isolated",
                    "batches",
                    "resumed",
                    "fallback",
                    "fallback_reason",
                    "rechecking",
                    "attempt",
                    "workers",
                    "audited",
                    "limit_s",
                ),
            )
        )
    if row["kind"] == "dispatch_wait":
        result.update(_fields(data, ("owner", "pending_job", "conflict", "resource")))
    if row["kind"] in ("reference_requested", "reference_result"):
        # Never project the search query, local citation text or download payload.
        result = _fields(data, ("goal", "task_id", "role", "duration_ms", "status"))
        if row["kind"] == "reference_result":
            if data.get("status") == "ready":
                result["existing"] = data.get("existing") is True
                result["detail"] = _visible(data.get("title") or data.get("arxiv") or "", 180)
            else:
                result["detail"] = _visible(data.get("reason", ""), 180)
    if row["kind"] == "tool_call":
        # Independent stage readings. A slot hold can overlap subprocess time.
        for key in ("lean_queue_ms", "lean_close_ms", "lean_hold_ms", "writer_wait_ms", "engine_ms"):
            if type(data.get(key)) is int and 0 <= data[key] < 2**53:
                result[key] = data[key]
        phase = data.get("diagnostic_stage")
        if phase in ("startup", "diagnostics", "restart", "imports_wait", "imports", "goals", "revalidate"):
            result["diagnostic_stage"] = phase
    if row["kind"] == "tool_call" and data.get("preflight") in ("error", "open", "unknown"):
        result["preflight"] = data["preflight"]
    if row["kind"] == "tool_call" and data.get("role") == "prover" and "origin" in data:
        # Automatic draft reads and interface checks are not Prover lookups.
        result["model_action"] = data["origin"] == "model"
    if row["kind"] == "doctor_requested" and isinstance(data.get("location"), dict):
        loc = data["location"]
        if isinstance(loc.get("decl"), str) and all(
            type(loc.get(k)) is int for k in ("source_line", "source_column")
        ):
            result["detail"] = _visible(f"{loc['decl']}（{loc['source_line']}:{loc['source_column']}）", 150)
        elif isinstance(loc.get("module"), str):
            result["detail"] = _visible("导入 " + loc["module"], 150)
    if row["kind"] in ("model_request", "token_usage"):
        result.update(
            _fields(data, ("model", "effort", "input_last", "cached_last", "output_last", "api_cents"))
        )
    if row["kind"] == "model_retry" and data.get("repair") in ("correct", "rebuild"):
        result["repair"] = data["repair"]
    if row["kind"] == "model_recovery" and data.get("stage") in ("split", "doctor", "retry", "pause"):
        result["stage"] = data["stage"]
    # Earlier releases recorded a name and task, but no role.
    name = row["agent"] if "agent" in row.keys() else None
    if "role" not in result and name and row["kind"] in ("model_request", "model_result", "chat_request"):
        result["role"] = "prover" if name.startswith("worker-") else name.partition(":")[0]
    if row["kind"] == "budget_changed" and isinstance(data.get("changes"), dict):
        names = dict(
            max_api_cents="API 费用上限（分）",
            max_tokens="Token 上限",
            max_responses="响应上限",
            min_remaining_percent="订阅下限",
            max_turns="自动请求上限",
        )
        parts = []
        for key, n in data["changes"].items():
            if key in names and (n is None or type(n) is int):
                val = "关闭" if n is None else f"{n:,}" + ("%" if key == "min_remaining_percent" else "")
                parts.append(names[key] + " " + val)
        result["detail"] = "\n".join(parts)
        for field in ("previous", "changes"):
            if isinstance(data.get(field), dict):
                result[field] = {
                    key: n for key, n in data[field].items() if key in names and (n is None or type(n) is int)
                }
    if row["kind"] == "mode_changed":
        result.update(_fields(data, ("previous", "mode")))
    if row["kind"] == "concurrency_changed":
        result.update(_fields(data, ("previous", "max_agents", "previous_lean_slots", "lean_slots")))
    if row["kind"] == "doctor_decision":
        result.update(_fields(data, ("decision",)))
        if data.get("decision") == "acquire":
            result.pop("detail", None)  # The Doctor's message holds a search query.
        elif not result.get("detail"):
            result["detail"] = _visible(data.get("message", ""))
    if row["kind"] == "model_request" and type(data.get("alternative_job")) is int:
        result["alternative_job"] = data["alternative_job"]
    if row["kind"] == "model_request" and type(data.get("read_warn")) is int and data["read_warn"] > 0:
        result["read_warn"] = data["read_warn"]
    # repair_mathlib requeues a rejected job directly, without another
    # assignment. Expose only the link from that runtime receipt. The
    # journal reader checks the predecessor against its visible goal.
    if row["kind"] == "delivered" and data.get("recovered") is True:
        goal, job, previous = data.get("goal"), data.get("job"), data.get("previous_job")
        if (
            data.get("actor") == "system:runtime"
            and data.get("actor_type") == "system"
            and data.get("role") == "runtime"
            and isinstance(name, str)
            and name.strip()
            and isinstance(goal, str)
            and goal.strip()
            and result.get("goal") == goal
            and data.get("task_id") == result.get("task_id") == "prove:" + goal
            and data.get("task", goal) == goal
            and "job_id" not in data
            and "proposed_by" not in data
            and type(job) is int
            and 0 < job < 2**53
            and type(previous) is int
            and 0 < previous < 2**53
            and previous != job
        ):
            result["previous_job"] = previous
    if row["kind"] == "delivered" and data.get("proposed_by"):
        result.update(_fields(data, ("proposed_by", "source")))
    if row["kind"] == "delivered" and type(data.get("read_streak")) is int and data["read_streak"] > 0:
        result["read_streak"] = data["read_streak"]
    if row["kind"] == "applying" and type(data.get("promoting")) is bool:
        result["promoting"] = data["promoting"]
    if row["kind"] in ("checkpoint_started", "checkpoint_phase", "checkpoint_verified"):
        result.update(
            _fields(
                data,
                (
                    "call_id",
                    "phase",
                    "disposition",
                    "snapshot_ms",
                    "lean_queue_ms",
                    "detached_ms",
                    "writer_wait_ms",
                    "publish_ms",
                ),
            )
        )
        if isinstance(data.get("goals"), list):
            result["goals"] = [_visible(g) for g in data["goals"] if isinstance(g, str)]
    if row["kind"] == "manager_state":
        result.update(_fields(data, ("parent", "level")))
        if isinstance(data.get("parents"), list):
            result["parents"] = [_visible(k) for k in data["parents"] if isinstance(k, str)]
    if row["kind"] in ("issue_opened", "issue_handled", "issue_resolved"):
        result.update(_fields(data, ("source", "action")))
    if row["kind"] == "task_preparing" and data.get("role") == "prover":
        result.update(_fields(data, ("group",)))
    if row["kind"] in ("proof_batch", "batch_checked", "proof_handoff"):
        result.update(_fields(data, ("mode", "previous", "to")))
        for field in ("goals", "failed", "preserved"):
            if isinstance(data.get(field), list):
                result[field] = [_visible(k) for k in data[field] if isinstance(k, str)]
    if data.get("handoff") is True:
        result["handoff"] = True
    if row["kind"] == "route":
        result.update(_route(data))
    if isinstance(data.get("files"), list):
        result["files"] = [_visible(f) for f in data["files"] if isinstance(f, str)]
    if row["kind"] in ("conditional", "conditional_checking", "condition_closed", "replanned"):
        for field in ("premises", "previous", "children"):
            if isinstance(data.get(field), list):
                result[field] = [_visible(k) for k in data[field] if isinstance(k, str)]
    if row["kind"] in ("conflict_detected", "conflict_resolved", "model_recovery") and isinstance(
        data.get("goals"), list
    ):
        result["goals"] = [_visible(g) for g in data["goals"] if isinstance(g, str)]
    if isinstance(data.get("counts"), dict):
        result["counts"] = _fields(data["counts"], ("proved", "refuted", "blocked", "pending"))
    if row["kind"] == "assigned" and data.get("job") and data.get("workspace"):
        result["instruction"] = _instruction(data)
    if row["kind"] == "commission" and isinstance(data.get("scope"), dict):
        result["instruction"] = _instruction(data["scope"])
    if (
        row["kind"] == "split" or (row["kind"] == "tool_call" and data.get("tool") == "plan.split")
    ) and isinstance(data.get("children"), list):
        result["children"] = [c for c in data["children"] if isinstance(c, str)]
    if row["kind"] == "tool_call" and data.get("tool") == "proof.edit" and data.get("outcome") == "waiting":
        # Waiting conveys no write or check. Keep routing metadata but never
        # forward a proposal, its confirmation, or an arbitrary message.
        keys = (
            "actor", "actor_type", "role", "channel", "task", "goal", "job", "job_id", "workspace",
            "tool", "task_id", "parent_task_id", "duration_ms", "outcome", "model_action",
        )
        result = {k: result[k] for k in keys if k in result}
        if data.get("edit_stage") in ("confirm", "readback"):
            result["edit_stage"] = data["edit_stage"]
    return dict(_fields(row, ("id", "time", "agent", "kind")), data=result)


def _activity(events, agents, goal):
    active = [f"{a['name']} / {a['task'] or goal}" for a in agents if a["status"] == "busy"]
    if active:
        return "、".join(active)
    for e in reversed(events):
        data = e["data"]
        if e["kind"] == "tenon":
            return data.get("text") or ""
        if e["kind"] == "tool_started":
            return " / ".join(filter(None, [data.get("actor"), data.get("tool"), data.get("task") or goal]))
        if e["kind"] in ("start", "model_request", "model_result") or (
            e["kind"] == "tool_call"
            and data.get("tool")
            in (
                "verify.run",
                "proof.submit",
                "lean.check",
                "lean.definition",
                "lean.types",
                "lean.goals",
                "lean.search",
            )
        ):
            break
    return ""


def _input(row, config, goals, *, owner_view=False):
    """A case records a template objective, not an invented user message."""
    name = Path(str(row.get("source") or "").replace("\\", "/")).name
    source = goals.get(row["goal"], {}).get("source") or ""
    kind = config.get("input")
    if kind not in ("case", "plan", "paper", "problem"):
        if name.lower().endswith(".tex"):
            kind = "paper"
        elif not name.lower().endswith(".json"):
            kind = "case"
        elif str(row.get("source")).endswith("/" + row["id"] + "/input/plan.json"):
            kind = "problem"
        else:
            kind = "plan"
    tex = _TEX.fullmatch(source)
    if kind == "paper" and not config.get("files"):
        from .commission import paper_name

        name = paper_name(name, config)
    elif kind == "case":
        name = Path(tex[1]).name if tex else "case.json"
    elif kind == "problem":
        name = None
    request = config.get("request")
    explicit = isinstance(request, str) and bool(request.strip())
    text = request if explicit else str(row["statement"]).removeprefix("用户委托范围 · ")
    result = dict(
        kind=kind,
        text=_visible(text, 50000, boundary=None if explicit and owner_view else _PROOF),
        file=_visible(name),
        source=source,
        explicit=explicit,
    )
    if isinstance(config.get("files"), list):
        result["files"] = [
            _visible(Path(f.replace("\\", "/")).name, 255, boundary=None)
            for f in config["files"]
            if isinstance(f, str) and f.strip()
        ]
        if isinstance(config.get("file_ranges"), list):
            result["ranges"] = [
                _fields(r, ("name", "start", "end"))
                for r in config["file_ranges"]
                if isinstance(r, dict) and r.get("name") in result["files"]
            ]
    return result


def _contract_view(contract):
    if isinstance(contract, dict):
        return dict(
            single=contract.get("single") is True,
            sources=[
                _fields(s, ("goal", "decl", "mode", "proof", "version"))
                for s in contract.get("sources", [])
                if isinstance(s, dict)
            ],
        )


def _scope(record, folder=None):
    if not record:
        return None
    data = _json(record["data"]).get("scope")
    if not isinstance(data, dict) or not isinstance(data.get("items"), list):
        return None
    items = []
    for item in data["items"]:
        if isinstance(item, dict) and isinstance(item.get("goal"), str):
            items.append(
                dict(
                    _fields(item, ("goal", "short_name", "start", "end")),
                    source=_origin(item.get("source")),
                    statement=_statement(item.get("statement")),
                )
            )
    if folder:
        from .source import paper_claims

        paper = paper_claims(folder, data.get("document"), items)
        for item in items:
            if item["goal"] in paper:
                item["paper"] = paper[item["goal"]]
    result = dict(
        _fields(data, ("root", "owner", "assumptions")),
        event_id=record["id"],
        time=record["time"],
        items=items,
        instruction=_instruction(data),
    )
    if data.get("revision_contract"):
        result["revision_contract"] = _contract_view(data["revision_contract"])
    return result


def _signature(text, decl):
    if not isinstance(text, str) or not isinstance(decl, str) or not MODULE.fullmatch(decl):
        return None
    if len(text) <= 4096 and len(decl) <= 256:
        return _short_header(text, decl)
    return _public_header(text, decl)


def _public_header(text, decl):
    # Same conservative parser used by the runtime to extract a single interface.
    # Do not use _visible here: redacting a piece of a type changes its meaning.
    head = source_header(text, decl)
    if (
        not head
        or ":" not in head
        or _SECRET.search(head)
        or _PATH.search(head)
        or re.search(r"--|/-|-/|```|\bby\b", head)
    ):
        return None
    return head


_short_header = lru_cache(maxsize=2048)(_public_header)


def _relative(project, workspace, file):
    """Existing regular Lean files only. This path is not an export capability."""
    if (
        not isinstance(workspace, str)
        or not isinstance(file, str)
        or not re.fullmatch(r"[\w-][\w.-]*(?:/[\w-][\w.-]*)*", workspace)
        or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", file)
    ):
        return None
    path = project / workspace / file
    try:
        if path.is_file() and path.resolve() == path:
            return path
    except (OSError, RuntimeError):
        pass
    return None


def _bound(project, binding, cache):
    """Carried-in --plan proofs may have a node but no dynamic target."""
    workspace, _, node = binding.partition("#")
    if workspace not in cache:
        nodes = _file(project, workspace + "/.tenon/nodes.json", list)
        cache[workspace] = {v["id"]: v for v in nodes if isinstance(v, dict) and isinstance(v.get("id"), str)}
    entry = cache[workspace].get(node, {})
    return dict(workspace=workspace, decl=entry.get("lean_decl_name"), file=entry.get("lean_file"))


def _declaration(project, base, workspace, entry, *, carried=False):
    decl, file = entry.get("decl"), entry.get("file")
    path = _relative(base, workspace, file)
    text = entry.get("header")
    if carried and path:
        try:
            if path.stat().st_size <= 2 * 1024 * 1024:
                text = path.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            pass
    return dict(
        decl=_visible(decl),
        file=_visible(file),
        header=_signature(text, decl),
        path=path.relative_to(project).as_posix() if path else None,
    )


def _environments(project, meta):
    """Read only workspace copies. Never follow the original --environment path."""

    def relative(name):
        return (
            isinstance(name, str)
            and "\0" not in name
            and "\\" not in name
            and Path(name).parts
            and relative_path(name)
            and ".." not in Path(name).parts
        )

    def package_name(package):
        value = package.get("name") if isinstance(package, dict) else None
        if isinstance(value, str) and re.fullmatch(r"[\w.'-]{1,128}", value) and not _SECRET.search(value):
            return value

    plan, workspaces = meta.get("plan"), meta.get("workspaces")
    if not isinstance(workspaces, list) or not relative(plan):
        return []
    items = []
    for name in workspaces:
        if not relative(name):
            continue
        folder = project / Path(plan).parent / name
        version = None
        toolchain = folder / "lean-toolchain"
        try:
            if (
                toolchain.is_file()
                and toolchain.resolve() == toolchain
                and toolchain.stat().st_nlink == 1
                and toolchain.stat().st_size <= 160
            ):
                match = re.fullmatch(
                    r"(?:leanprover/lean4:)?v?(\d+(?:\.\d+){1,2}(?:-rc\d+)?|stable|nightly(?:-[\d-]+)?)",
                    toolchain.read_text(encoding="utf-8").strip(),
                )
                version = match[1] if match else None
        except (OSError, UnicodeError, RuntimeError):
            pass
        manifest = _file(folder, "lake-manifest.json")
        packages = manifest.get("packages")
        dependencies = [p for p in map(package_name, packages) if p] if isinstance(packages, list) else None
        items.append(
            dict(
                name=_visible(Path(name).name, 128),
                version=version,
                package=package_name(manifest),
                dependencies=dependencies,
            )
        )
    return items


def _goals(folder, plan_name, root, meta, *, originals=None):
    project = folder / "project"
    plan = _file(project, plan_name)
    nodes = plan.get("goals")
    targets = meta.get("targets")
    if not isinstance(nodes, dict):
        return {}
    if originals is not None:
        # A real Lean call may outlive a removed plan edge. Keep the full
        # identity index private, while projecting only the selected branch.
        originals.update(nodes)
    # --goal may select one branch of a much larger plan.
    reachable, todo = set(), [root]
    while todo:
        key = todo.pop()
        if key in reachable or not isinstance(nodes.get(key), dict):
            continue
        reachable.add(key)
        retired = nodes[key].get("retired")
        if isinstance(retired, dict):
            todo.extend(k for pair in retired.items() for k in pair if isinstance(k, str))
        routes = nodes[key].get("routes")
        for route in [nodes[key], *(routes if isinstance(routes, list) else [])]:
            if isinstance(route, dict) and isinstance(route.get("children"), list):
                todo.extend(k for k in route["children"] if isinstance(k, str))
    base = project / Path(plan_name).parent
    goals, cache = {}, {}
    for key, raw in nodes.items():
        if key not in reachable:
            continue
        target = targets.get(key) if isinstance(targets, dict) else None
        item = dict(
            kind="claim",
            via=None,
            source=_origin(raw.get("source")),
            children=[],
            proof=None,
            blocked=None,
            decl=None,
            file=None,
            workspace=None,
            refutes=None,
        )
        item.update(_fields(raw, ("kind", "blocked")))
        item.update(_route(raw))
        if isinstance(raw.get("routes"), list):
            item["routes"] = [_route(route) for route in raw["routes"] if isinstance(route, dict)]
        item["statement"] = _statement(raw.get("statement"))
        if isinstance(raw.get("proof"), str) and raw["proof"].count("#") == 1:
            item["proof"] = _visible(raw["proof"])
        carried = not isinstance(target, dict)
        if carried:
            target = _bound(base, item["proof"], cache) if item["proof"] else {}
        item.update(_fields(target, ("workspace", "refutes")))
        item.update(_declaration(project, base, item["workspace"], target, carried=carried))
        modules = target.get("modules")
        item["modules"] = (
            [_declaration(project, base, item["workspace"], m) for m in modules if isinstance(m, dict)]
            if isinstance(modules, list)
            else []
        )
        goals[key] = item
    return goals


def _timeline(goals, events, fixed, truncated):
    declared, branches, splits, exact = {}, {}, {}, set()
    for event in events:
        data = event["data"]
        key = data.get("goal")
        if event["kind"] in ("declare", "declare_bundle"):
            # Recovered bindings predate the current journal. Keep them
            # visible in historical cuts instead of making the repair event
            # look like the original declaration time.
            declared.setdefault(key, 0 if data.get("recovered") else event["id"])
        elif event["kind"] == "route":
            for child in data.get("declared", []):
                declared.setdefault(child, event["id"])
        elif event["kind"] == "split":
            branches.setdefault(key, []).append(data)
        elif event["kind"] == "tool_call" and data.get("outcome") == "success":
            task = data.get("task")
            if data.get("tool") in ("proof.declare", "plan.bind"):
                declared.setdefault(task, event["id"])
            elif data.get("tool") == "task.refute":
                declared.setdefault(f"{task}-refutation", event["id"])
            elif data.get("tool") == "plan.split":
                splits[task] = splits.get(task, 0) + 1
                if "children" in data:
                    exact.add(task)
    for key, goal in goals.items():
        goal["declared_event"] = 0 if key in fixed else declared.get(key)
        records = branches.get(key, [])
        # Older split events have no children. Only infer an unambiguous, single
        # split. A later, independent task.refute must not rewrite the past.
        if (
            truncated
            or key in exact
            or len(records) != 1
            or splits.get(key, 0) > 1
            or "children" in records[0]
        ):
            continue
        children = [c for c in goal["children"] if not goals.get(c, {}).get("refutes")]
        if children:
            records[0].update(children=children, children_inferred=True)
    return declared


def earlier_events(home, run_id, before):
    """Read one bounded, immutable page. The exclusive cursor survives concurrent appends."""
    with _read(home, run_id) as (_, db, row):
        # A revision can reuse event IDs. Bind the page to the same read transaction as its rows.
        row = row or {}
        identity = _fields(row, ("id", "created"))
        try:
            config = json.loads(row.get("config"))
        except (ValueError, TypeError, RecursionError):
            config = None
        # Only a valid legacy config defaults to revision 1, as in snapshot().
        revision = config.get("revision", 1) if isinstance(config, dict) else None
        identity["revision"] = revision if type(revision) is int and 0 < revision <= 2**53 - 1 else None
        rows = db.execute(
            "SELECT * FROM events WHERE id<? ORDER BY id DESC LIMIT ?", (before, EVENT_LIMIT)
        ).fetchall()
    events = [_event(dict(row)) for row in reversed(rows)]
    declarations = _timeline({}, events, set(), True)
    return dict(identity, events=events, declarations={k: v for k, v in declarations.items() if isinstance(k, str)})


def _commission(db):
    return db.execute("SELECT data FROM events WHERE kind='commission' ORDER BY id LIMIT 1").fetchone()


def _matches_commission(report, commission):
    """Check the original target inventory even for receipts predating fingerprints."""
    from .scope import delivery_fingerprint

    items = report.get("items")
    checks = report.get("reuse", [])
    if not isinstance(items, list) or not isinstance(checks, list):
        return False
    if report.get("fingerprint"):
        if report["fingerprint"] != delivery_fingerprint(items, checks):
            return False
    if not commission:
        return True
    scope = _json(commission["data"]).get("scope")
    if not isinstance(scope, dict) or not scope.get("items"):
        return True
    expected = scope["items"]
    if "validation" in report and report["validation"] != scope.get("validation"):
        return False
    contract = scope.get("revision_contract")
    if contract and not isinstance(contract, dict):
        return False
    if contract and report.get("accepted"):
        if not report.get("fingerprint") or report.get("reuse_error"):
            return False
        if contract.get("single") and len(items) != 1:
            return False
        sources = contract.get("sources", [])
        if (
            not isinstance(sources, list)
            or len(sources) != len(checks)
            or any(
                not isinstance(c, dict)
                or not isinstance(s, dict)
                or any(c.get(k) != s.get(k) for k in ("goal", "decl", "mode"))
                for c, s in zip(checks, sources)
            )
        ):
            return False
    if not isinstance(expected, list) or len(expected) != len(items):
        return False

    def inventory(rows):
        return {
            i["goal"]: i.get("statement")
            for i in rows
            if isinstance(i, dict) and isinstance(i.get("goal"), str)
        }

    goals = inventory(expected)
    return len(goals) == len(expected) and goals == inventory(items)


def _same_delivery_stop(row, report):
    """Historical exports have no epoch. Never mix a marked and unmarked stop."""
    if row["state"] not in ("blocked", "paused"):
        return True
    progress = row.get("progress")
    if not isinstance(progress, dict):
        progress = _json(progress)
    if "delivery_epoch" not in progress and "delivery_epoch" not in report:
        if row["state"] == "paused":
            return not report.get("accepted") and not any(
                isinstance(item, dict) and item.get("status") == "refuted" for item in report.get("items", ())
            )
        return not report.get("accepted")
    epoch = progress.get("delivery_epoch")
    return (
        isinstance(epoch, str) and re.fullmatch("[0-9a-f]{32}", epoch) is not None
        and report.get("delivery_epoch") == epoch
        and report.get("accepted") is False
    )


def _delivery_boundary(db, row):
    """Only marked stops have a published receipt identity. Older blocks have none."""
    epoch = row["progress"].get("delivery_epoch")
    if not epoch or row["state"] not in ("blocked", "paused"):
        return None
    event = db.execute("SELECT data FROM events WHERE kind='delivery_boundary' ORDER BY id DESC LIMIT 1").fetchone()
    stamp = _json(event["data"]) if event else {}
    return stamp if stamp.get("epoch") == epoch else {}


def _published(receipt, boundary):
    return boundary is None or (
        boundary.get("staged") is True
        and boundary.get("fingerprint") == receipt.get("fingerprint")
        and boundary.get("counts") == receipt.get("counts")
    )


def _delivery_inventory(view):
    # A legacy project without a commission derives its inventory from the root.
    inventory = (view.get("scope") or {}).get("items")
    if inventory:
        expected = {item["goal"] for item in inventory}
    else:
        expected, seen, queue = set(), set(), [view["goal"]]
        while queue:
            key = queue.pop()
            if key in seen:
                continue
            seen.add(key)
            goal = view["goals"].get(key, {})
            if goal.get("kind") == "group":
                queue.extend(goal.get("children") or [])
            elif not goal.get("refutes"):
                expected.add(key)
    return expected


def _delivery_status(view, boundary, source_current):
    """A closed delivery is independent of scheduler state and positive acceptance."""
    receipt = view.get("delivery") or {}
    if view["state"] == "completed":
        return "accepted" if receipt.get("accepted") is True and not view["integrity"] else "review"
    if view["state"] not in ("blocked", "paused"):
        return None
    if not (boundary and boundary.get("staged")) and not (
        receipt.get("all_answered") is True and "refutation_record" in receipt
    ):
        return None
    if (
        receipt.get("refutation_record") is not True
        or not _published(receipt, boundary)
        or not source_current
        or view["integrity"]
        or view.get("reference_scope") == "refresh"
        or any(d.get("state") == "pending" for d in view.get("decisions", ()))
    ):
        return "review"
    if view["state"] == "paused" and boundary is None:
        return "review"
    expected = _delivery_inventory(view)
    if not expected or expected != {item["goal"] for item in receipt["items"]}:
        return "review"
    # graph.project has separately checked the actual positive and negative bindings.
    if any(view["goals"].get(i["goal"], {}).get("proof_status") != i["status"] for i in receipt["items"]):
        return "review"
    return "refuted"


def _refutation_record(report, commission, goals, targets):
    """Match a saved negative receipt. The graph checks current evidence separately."""
    if (
        report.get("state") not in ("blocked", "paused")
        or (report.get("state") == "paused" and not report.get("delivery_epoch"))
        or report.get("all_answered") is not True
        or report.get("accepted") is not False
        or report.get("all_proved") is not False
        or report.get("reuse_error")
        or not report.get("fingerprint")
        or (report.get("scope") and not commission)
        or not _matches_commission(report, commission)
    ):
        return False
    seen, counts = set(), {"proved": 0, "refuted": 0}
    for item in report["items"]:
        key, status, evidence = item.get("goal"), item.get("status"), item.get("evidence")
        if not isinstance(key, str) or not key or key in seen or status not in ("proved", "refuted"):
            return False
        seen.add(key)
        counts[status] += 1
        if not isinstance(evidence, dict) or not all(
            isinstance(evidence.get(k), str) and evidence[k] for k in ("proof", "file", "decl")
        ):
            return False
        source = key
        if status == "refuted":
            source += "-refutation"
            if evidence.get("refutes") != key or not evidence["proof"].endswith("#" + source):
                return False
        if goals is not None:
            original = goals.get(key, {})
            if (
                not item.get("statement") or original.get("statement") != item["statement"]
                or original.get("source", "") != item.get("source", "")
                or (item.get("header") and item["header"] != targets.get(key, {}).get("header"))
            ):
                return False
            if goals.get(source, {}).get("proof") != evidence["proof"]:
                return False
            if status == "refuted":
                target = targets.get(source, {})
                if any(not target.get(k) or target[k] != evidence.get(k) for k in ("refutes", "decl", "file", "header")):
                    return False
    return bool(counts["refuted"]) and all(
        type(n) is int and n == counts.get(k, 0) for k, n in report["counts"].items()
    ) and all(report["counts"].get(k, 0) == n for k, n in counts.items())


def _delivery(folder, row, commission=None, *, catalog=None, goals=None, targets=None):
    if row["state"] in LIVE:
        return None  # The last pause's export is stale once resumed.
    data = _file(folder, "delivery.json")
    if (
        data.get("id") != row["id"]
        or data.get("state") != row["state"]
        or not isinstance(data.get("items"), list)
        or not isinstance(data.get("counts"), dict)
    ):
        return None
    if not _same_delivery_stop(row, data):
        return None
    if (row["state"] in ("completed", "blocked") or data.get("delivery_epoch")) and not _matches_commission(data, commission):
        return None
    from .scope import missing_explanations

    scope = data.get("scope")
    request = scope.get("request") if isinstance(scope, dict) else ""
    fields = ("goal", "status", "reason", "source", "plan_state")
    extra = {}
    if data["counts"].get("refuted") or any(
        isinstance(item, dict) and item.get("status") == "refuted" for item in data["items"]
    ):
        try:
            if catalog is not None:
                commission = _commission(catalog)
            extra["refutation_record"] = _refutation_record(data, commission, goals, targets)
        except (AttributeError, KeyError, TypeError, ValueError, RecursionError):
            extra["refutation_record"] = False
    return dict(
        _fields(data, ("accepted", "all_answered", "all_proved", "note", "fingerprint", "reuse_error")),
        **extra,
        missing_explanations=missing_explanations(request, data.get("note")),
        reuse=[
            _fields(s, ("goal", "decl", "mode", "usage"))
            for s in data.get("reuse", [])
            if isinstance(s, dict)
        ],
        counts=_fields(data["counts"], ("proved", "refuted", "blocked", "pending")),
        items=[
            _fields(item, fields)
            | ({"statement": _statement(item["statement"])} if item.get("statement") else {})
            for item in data["items"]
            if isinstance(item, dict)
        ],
    )


def _task_history(db, before):
    return db.execute(
        """SELECT * FROM events WHERE id<? AND (kind IN
            ('route','split','replanned','task_ready','task_preparing','task_queued','assigned','model_request','model_result','proof_batch',
             'model_retry','task_deferred','model_recovery','reference_requested','reference_result','dispatch_wait',
             'delivered','applying','task_finished','superseded','accepted','alternative_ready','alternative_skipped',
             'start','checkpoint_started','checkpoint_phase','checkpoint_verified',
             'conditional_checking','conditional','condition_closed','invalidated','manager_state','issue_opened','issue_handled','issue_resolved',
             'doctor_requested','doctor_decision','awaiting_review','released','rejected')
             OR (kind='tool_call' AND instr(data,'plan.split')>0)) ORDER BY id""",
        (before,),
    ).fetchall()


def _task_prefix(history):
    """Seed the live view and its display numbering in the same history scan."""
    pending, managers, issues = {}, {}, {}
    checkpoint = []
    order = {}
    for row in history:
        data, kind = _json(row["data"]), row["kind"]
        if kind in ("route", "split", "replanned", "tool_call"):
            if kind == "tool_call" and data.get("tool") != "plan.split":
                continue
            fields = ("previous", "children") if kind in ("route", "replanned") else ("children",)
            for field in fields:
                if isinstance(data.get(field), list):
                    order.update(dict.fromkeys(k for k in data[field] if isinstance(k, str)))
            continue
        goal, source = data.get("goal"), data.get("source")
        # Only one batch can be in the publication gate, even across a restart.
        if kind in ("start", "checkpoint_verified"):
            checkpoint.clear()
            if kind == "start":
                # Dispatch holds belong to one scheduler lifetime.
                for group in pending.values():
                    while group[-1]["kind"] == "dispatch_wait":
                        group.pop()
            continue
        if kind == "checkpoint_started":
            checkpoint = [row]
            continue
        if kind == "checkpoint_phase":
            if checkpoint:
                checkpoint.append(row)
            continue
        if kind == "manager_state" and isinstance(goal, str):
            managers[goal] = row
            continue
        if (
            kind in ("issue_opened", "issue_handled", "issue_resolved")
            and isinstance(goal, str)
            and isinstance(source, str)
        ):
            if kind == "issue_opened":
                issues[goal, source] = row
            else:
                issues.pop((goal, source), None)
            continue
        key = data.get("task_id")
        if not isinstance(key, str):
            continue
        if (
            kind in ("task_ready", "assigned", "doctor_requested")
            or kind == "model_request"
            and data.get("alternative_job")
        ):
            pending[key] = [row]
        elif kind in ("task_preparing", "task_queued"):
            first = [r for i, r in enumerate(pending.get(key, [])) if not i or r["kind"] == "proof_batch"]
            if pending.get(key) and pending[key][-1]["kind"] == "model_retry":
                first.append(pending[key][-1])
            pending[key] = [r for r in first if r["kind"] != kind] + [row]
        elif kind in (
            "dispatch_wait",
            "model_request",
            "model_result",
            "model_retry",
            "task_deferred",
            "model_recovery",
            "delivered",
            "applying",
            "proof_batch",
            "reference_requested",
            "reference_result",
            "conditional_checking",
            "conditional",
            "condition_closed",
        ):
            if key in pending:
                pending[key].append(row)
        else:
            pending.pop(key, None)
    rows = [r for group in pending.values() for r in group]
    rows.extend(checkpoint)
    rows.extend(managers.values())
    rows.extend(issues.values())
    rows.sort(key=lambda r: r["id"])
    return [_event(dict(r)) for r in rows], order


def _local_owner(folder, db):
    """Check the local Owner without creating or migrating role tables on a poll."""
    try:
        path = folder / "runtime.sqlite3"
        file = path.stat()
        if not owned(path, file) or file.st_nlink != 1 or not os.access(path, os.W_OK):
            return False
        if not owned(folder):
            return False
        for name in ("owner.lock", "supervisor.log", "sessions", "project"):
            entry = folder / name
            if entry.is_symlink() or (entry.is_file() and entry.stat().st_nlink != 1):
                return False
        # Runs predating roles belong to the creator of the journal.
        if not db.execute(
            "SELECT 1 FROM sqlite_master WHERE name IN ('role_actors','role_grants')"
        ).fetchone():
            return True
        return (
            db.execute(
                """SELECT 1 FROM role_actors a JOIN role_grants g ON a.name=g.name
                             WHERE a.name='local' AND a.kind='human' AND a.owner_uid=?
                             AND g.role='owner' AND g.task='' AND g.workspace=''""",
                (user_id(),),
            ).fetchone()
            is not None
        )
    except (OSError, sqlite3.Error):
        return False


def _can_edit_settings(folder, db, row):
    return row["state"] not in FINISHED + UNPREPARED and _local_owner(folder, db)


def owner_activity(home, run_id):
    """Small, independent read of the Owner channel without the proof graph or events."""
    with _read(home, run_id) as (folder, db, row):
        config = _json(row.get("config"))
        if config.get("owner") != "llm" or not _local_owner(folder, db):
            return None
        pending = [m[0] for m in db.execute("SELECT id FROM messages WHERE reply IS NULL ORDER BY id")]
        last = db.execute("SELECT MAX(id) FROM messages WHERE reply IS NOT NULL").fetchone()[0]
        view = dict(status="idle", ids=pending, text="", last_reply=last or 0)
        live = row["state"] in ("running", "starting")
        if pending:
            view["status"] = "queued" if live else "paused"
        if not _alive(folder):
            return view
        active = db.execute("SELECT task FROM agents WHERE name='owner' AND status='busy'").fetchone()
        if active:
            preview = _file(folder, "owner-live.json")
            chat = active[0] == "chat"
            ids = preview.get("ids")
            if active[0] == "steering" and not preview:
                ids = pending  # Supervisor predating live previews.
            if chat or (live and isinstance(ids, list) and any(n in pending for n in ids)):
                text = preview.get("text")
                text = _visible(text, 20000, boundary=None, chat=True) if isinstance(text, str) else ""
                return dict(
                    view,
                    status="streaming" if text else "thinking",
                    text=text,
                    ids=[] if chat else [n for n in pending if n in ids],
                )
        return view


def _owner_history(history):
    for m in reversed(history):
        files = _json(m["files"], list) if "files" in m.keys() else []
        yield dict(
            id=m["id"],
            time=m["time"],
            text=_visible(m["text"], 20000, boundary=None, chat=True),
            files=[
                _visible(f["name"], 255, boundary=None)
                for f in files
                if isinstance(f, dict) and isinstance(f.get("name"), str)
            ],
            reply=_visible(m["reply"], 20000, boundary=None, chat=True),
        )


def _actions(folder, db, row, pending, delegated):
    """Same state policy for the displayed controls and the POST handler."""
    state = row["state"]
    if state == "preparing":
        return ["stop"]
    if state in ("starting", "running"):
        actions = ["pause", "drain", "stop"]
    elif state == "pausing":
        return ["pause", "stop"] if row.get("request") == "drain" else ["stop"]
    elif state == "stopping" or _alive(folder):
        return []
    elif state in FINISHED:
        actions = []
    elif state in ("paused", "blocked", "interrupted", "failed", "waiting"):
        actions = ["approve", "reject", "stop"] if pending else ["resume", "stop"]
        from .recovery import can_recheck

        progress = row.get("progress") or {}
        if (
            not pending
            and delegated
            and state in ("blocked", "paused")
            and db.execute("SELECT 1 FROM events WHERE kind='commission' LIMIT 1").fetchone()
            and can_recheck(db, folder, progress)
        ):
            if progress.get("state") == "done":
                actions.remove("resume")
            actions.append("recheck")
    else:
        return []
    if delegated:
        actions.append("chat")
    return actions


def _legacy_failure(folder, row, events):
    """Explain an older supervisor's generic failure without exposing its log."""
    if row["state"] != "failed" or row.get("detail") != "OperationalError，详见本轮 supervisor.log":
        return
    last = next((e for e in reversed(events) if e["kind"] in ("state", "start")), None)
    if last and (last["data"].get("state") != "failed" or last["data"].get("detail") != row["detail"]):
        return
    try:
        # The log is append-only across restarts. The traceback follows the
        # state event and final checkpoint. Ignore earlier or unrelated output.
        when = datetime.fromisoformat(last["time"] if last else row["updated"]).timestamp()
        fd = open_local(folder / "supervisor.log", os.O_RDONLY)
        try:
            info = os.fstat(fd)
            if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or not 0 <= info.st_mtime - when <= 120:
                return
            os.lseek(fd, max(0, info.st_size - 256), os.SEEK_SET)
            tail = os.read(fd, 256)
        finally:
            os.close(fd)
    except (OSError, TypeError, ValueError, OverflowError):
        return
    if tail.rstrip().split(b"\n")[-1] == b"sqlite3.OperationalError: disk I/O error":
        row["detail"] = JOURNAL_IO_DETAIL
        if last:
            last["data"]["detail"] = row["detail"]


def _conditional_results(db):
    """Only the latest attempt can carry an earlier conditional verdict."""
    if not {"updated", "result"} <= {r["name"] for r in db.execute("PRAGMA table_info(jobs)")}:
        return {}
    rows = db.execute("""SELECT id,goal,updated,result FROM jobs
                         WHERE state IN ('conditional','applying','delivered') AND length(result)<=500000
                           AND id IN (SELECT max(id) FROM jobs GROUP BY goal)""")
    results = {}
    for row in rows:
        result = _json(row["result"])
        if result.get("condition_key"):
            results[row["goal"]] = dict(id=row["id"], conditional=result, updated=row["updated"])
    return results


def _current_premises(goal, result, goals, targets, internal=None):
    """A new interface can send the same candidate back for another check."""
    from .proof import condition_key

    ids = result.get("premises")
    if not isinstance(ids, list) or not ids or not all(isinstance(k, str) and k in goals for k in ids):
        return []
    try:
        children = set(goals[goal]["children"])
        todo = list(children)
        while todo:
            item = goals[todo.pop()]
            if item.get("kind") == "group":
                todo.extend(set(item["children"]) - children)
                children.update(item["children"])
        if set(ids) <= children and result["condition_key"] == condition_key(
            targets, goal, ids, internal=internal
        ):
            return ids
    except (KeyError, TypeError, ValueError, AttributeError):
        pass
    return []


def _resources(folder, row):
    """Only publish counters written by the supervisor holding this run's lock."""
    pid = row.get("pid")
    if row["state"] not in LIVE or type(pid) is not int or pid <= 0:
        return None
    data = _file(folder, "resources.json")
    if type(data.get("pid")) is not int or data["pid"] != pid:
        return None
    result = {"pid": pid}
    for name in ("model", "lean"):
        counts = data.get(name)
        keys = ("running", "limit", "waiting")
        if not isinstance(counts, dict) or any(type(counts.get(k)) is not int or counts[k] < 0 for k in keys):
            return None
        # Shrinking a limit never cancels the excess in-flight work.
        if not 1 <= counts["limit"] <= MAX_SLOTS or counts["running"] > MAX_SLOTS:
            return None
        result[name] = {k: counts[k] for k in keys}
        for field in ("running_tasks", "waiting_tasks"):
            tasks = counts.get(field)
            if isinstance(tasks, list):
                result[name][field] = [_visible(t, 120) for t in tasks[:64] if isinstance(t, str)]
        if isinstance(counts.get("reason"), str):
            result[name]["reason"] = _visible(counts["reason"], 120)
        if name == "lean":
            result[name].update(readings(counts))
        sample = counts.get("pressure_checked_at")
        if name == "lean" and type(sample) is int and 0 < sample < 10**13:
            result[name]["pressure_checked_at"] = sample
    return result


def can_revise(config):
    return (
        config.get("owner") == "llm"
        and bool(config.get("inventory"))
        and config.get("input") in ("problem", "paper")
    )


def _budget_view(db, config, home):
    from .budget import snapshot as budget_snapshot

    try:
        return budget_snapshot(db, config, home=home)
    except (RunError, ValueError, TypeError, KeyError, AttributeError, RecursionError):
        # A damaged meter must not hide the proof or imply zero usage.
        return None


def snapshot(home: Path, run_id: str, *, edit_budget=False, interactive=False, after=0, pilot=False) -> dict:
    """Return projected statuses, never a command interface or raw DB dump."""
    if interactive and isinstance(run_id, str) and RUN_ID.fullmatch(run_id):
        base = Path(home).expanduser().resolve()
        if (run_path(base, run_id) / "revision.pending").exists():
            from .state import Journal

            Journal.select(base, run_id)
    with _read(Path(home).expanduser().resolve(), run_id) as (folder, db, row):
        config = _json(row.get("config"))
        # Only legacy journals reconstruct missing counters from events.
        boundary = _delivery_boundary(db, row)
        legacy = "meter" not in config
        if legacy:
            limits = _budget_view(db, config, home)
        owner = (edit_budget or interactive or pilot) and _local_owner(folder, db)
        raw_events = db.execute(
            "SELECT * FROM events ORDER BY id DESC LIMIT ?", (EVENT_LIMIT + 1,)
        ).fetchall()
        truncated = len(raw_events) > EVENT_LIMIT
        segment = Activity(db, run_id, config)
        # A reader with the complete prefix already has all unfinished tasks.
        # Keep a stable overlapping tail for ETag reuse. A long disconnect,
        # restored journal or gap falls back to the normal paginated snapshot.
        recent = (
            truncated
            and after > 0
            and len(raw_events) >= RECENT_EVENTS
            and raw_events[0]["id"] - RECENT_EVENTS <= after <= raw_events[0]["id"]
        )
        commission = next((e for e in raw_events if e["kind"] == "commission"), None)
        started_at = None
        count, calls, states = segment.read(db, raw_events, truncated)
        if truncated and not commission:
            commission = db.execute(
                "SELECT id,time,data FROM events WHERE kind='commission' ORDER BY id LIMIT 1"
            ).fetchone()
        recent = recent and count == raw_events[0]["id"]
        history = _task_history(db, raw_events[EVENT_LIMIT - 1]["id"]) if truncated and not recent else []
        agents = db.execute("SELECT name,status,task,turns,updated FROM agents ORDER BY name").fetchall()
        jobs = db.execute(
            "SELECT id,agent,goal,workspace,state,updated,detail FROM jobs ORDER BY id"
        ).fetchall()
        held = (
            _conditional_results(db)
            if any(j["state"] in ("applying", "delivered", "conditional") for j in jobs)
            else {}
        )
        decisions = db.execute("SELECT id,time,question,state,note FROM decisions ORDER BY id").fetchall()
        controls = {}
        delegated = config.get("owner") == "llm"
        if interactive:
            pending = any(d["state"] == "pending" for d in decisions)
            controls = dict(
                interactive=True,
                messages=[],
                actions=_actions(folder, db, row, pending, delegated) if owner else [],
            )
            if owner:
                from .commission import editable as can_edit_intake

                controls.update(manageable=True, can_edit=can_edit_intake(db, row, config))
                if delegated:
                    messages = db.execute("SELECT * FROM messages ORDER BY id DESC LIMIT 200").fetchall()

    # Release SQLite's shared lock before replaying JSON, redacting chat or
    # reading account files. Every journal row still comes from one snapshot.
    prefix, order = _task_prefix(history) if history else ([], {})
    del history
    if not legacy:
        limits = _budget_view(None, config, home)
    editable = owner and limits is not None and row["state"] not in FINISHED + UNPREPARED
    if interactive and owner:
        from .role_models import snapshot as models_snapshot

        controls["models"] = models_snapshot(
            config, home=home, editable=row["state"] not in FINISHED + UNPREPARED
        )
        if delegated:
            controls["messages"] = list(_owner_history(messages))
    clock = RunClock()
    receipts = {}
    for event in states:
        if event["kind"] in ("start", "state"):
            clock.observe(event)
            segment.observe(event)
        elif event["kind"] in ("brief", "brief_status") and (interactive or pilot) and owner:
            data = _json(event["data"])
            key = data.get("pilot")
            if not isinstance(key, str) or not re.fullmatch(r"[a-f0-9]{32}", key):
                continue
            if event["kind"] == "brief":
                if data.get("approved_by") == "local" and data.get("actor") in ("pilot", "local"):
                    receipts[key] = dict(_fields(data, ("operation", "goal")), status="recorded")
            elif data.get("status") in ("active", "received", "applied", "skipped", "finished"):
                entry = receipts.pop(key, {})
                receipts[key] = dict(entry, **_fields(data, ("status", "count", "goal")))
                if data.get("detail"):
                    receipts[key]["detail"] = _visible(data["detail"], 160)
        if truncated and not started_at and (event["kind"] == "setup" or clock.first):
            started_at = event["time"]
    if raw_events and count != raw_events[0]["id"]:
        clock.valid = False
    if owner and (interactive or pilot) and delegated:
        queued = any(i["status"] == "recorded" and i.get("operation") == "replan" for i in receipts.values())
        controls["planning"] = dict(
            receipts=receipts,
            pending_replan=queued,
            replan=config.get("management") == "layered"
            and not queued
            and not row["progress"].get("ready")
            and bool(row["progress"].get("blocked"))
            and "recheck" in controls.get("actions", []),
        )

    events = [_event(dict(r)) for r in reversed(raw_events[:EVENT_LIMIT])]
    _legacy_failure(folder, row, events)
    last = {
        e["agent"]: e["data"].get("role") for e in events if e["kind"] in ("model_request", "chat_request")
    }
    agents = [_fields(dict(r), r.keys()) for r in agents]
    for agent in agents:
        name = agent["name"]
        agent["role"] = last.get(name) or ("prover" if name.startswith("worker-") else name.partition(":")[0])
        if row["state"] == "interrupted" and agent["status"] == "busy":
            agent.update(status="idle", task=None)
    progress = _fields(row["progress"], ("goal", "state", "statement", "validation"))
    for key in ("ready", "blocked"):
        items = row["progress"].get(key)
        progress[key] = (
            [_fields(v, ("id", "action", "reason")) for v in items if isinstance(v, dict)]
            if isinstance(items, list)
            else []
        )
    activity = _activity(events, agents, row["goal"]) if row["state"] in LIVE else ""
    from .monitor_library import _binding_stamp, delivery_current

    binding = _binding_stamp(folder / "project", config.get("plan"))
    meta = _file(folder / "project", ".proof-project.json")
    # Identity checks must see the original statement, not a redacted or
    # truncated rendering. Keep these local to this read, outside the view.
    originals = {}
    goals = _goals(folder, config.get("plan"), row["goal"], meta, originals=originals)
    jobs = [dict(r) for r in jobs]
    for job in jobs:
        if job["state"] == "rejected":
            job["detail"] = _diagnosis(job["detail"]).get("detail", job["detail"])
        job.update(_fields(job, job))
        saved = held.get(job["goal"])
        if saved and saved["id"] == job["id"] and job["state"] in ("applying", "delivered"):
            job["premises"] = _current_premises(
                job["goal"], saved["conditional"], goals, meta.get("targets", {})
            )
    source = _input(row, config, goals, owner_view=interactive and owner)
    if source["kind"] == "paper" and source["file"] in ("paper.tex", "input") and source.get("files"):
        # Older portable archives removed the local path, even for a single upload.
        from .commission import single_upload

        if name := single_upload(folder, config):
            source["file"] = name
    if interactive and owner:
        from .references import library_version

        if version := library_version(folder, config):
            source["library_version"] = version
    if interactive and owner and config.get("origins"):
        from .commission import paper_pages

        pages = paper_pages(home, config)
        source["pages"] = {
            name: n
            for name, n in pages.items()
            if name in source.get("files", ()) and isinstance(n, int) and 0 < n <= 2000
        }
    fixed = config.get("fixed")
    if not isinstance(fixed, list):
        # Before the fixed inventory field, only case templates supplied targets.
        fixed = [k for k, v in goals.items() if v["decl"]] if source["kind"] == "case" else []
    fixed = [k for k in fixed if isinstance(k, str)]
    _timeline(goals, events, set(fixed), truncated)
    receipt = _delivery(folder, row, commission, goals=originals, targets=meta.get("targets", {}))
    if receipt and receipt.get("note"):
        last_note = next((e for e in raw_events if e["kind"] in ("start", "delivery_note")), None)
        if last_note and last_note["kind"] == "start":
            receipt["note"] = None
            receipt["missing_explanations"] = []
    integrity = None
    checked = {}
    source_current = False
    if receipt and receipt.get("refutation_record") is True:
        source_current = delivery_current(folder, config, meta, commission, checked=checked)
    if row["state"] == "completed":

        if not receipt or not receipt.get("accepted"):
            integrity = "missing"
        elif not delivery_current(folder, config, meta, commission, checked=checked):
            integrity = "changed"
            receipt = None
    view = dict(
        _summary(row),
        **controls,
        revision=config.get("revision", 1),
        can_revise=can_revise(config),
        revision_requests_start=(config.get("revisions") or [{}])[-1].get("requests"),
        revision_contract=None if commission else _contract_view(config.get("revision_contract")),
        detail=_visible(row.get("detail", "")),
        request=row.get("request", "run"),
        activity=activity,
        max_agents=config.get("max_agents", 4),
        strategy=_visible(config.get("strategy", "hierarchical")),
        verify_timeout=config.get("verify_timeout", 0),
        lean_slots=config.get("lean_slots", 0),
        max_agents_limit=slot_limit(row["state"], config),
        resources=_resources(folder, row),
        mode=_visible(effective_mode(config.get("mode"), row["state"])),
        mode_version=config.get("mode_version", 0),
        budget=limits,
        budget_editable=editable,
        max_turns=config.get("max_turns", 60),
        owner=config.get("owner", "human"),
        layered=config.get("management") == "layered",
        fixed=fixed,
        input=source,
        scope=_scope(commission, folder),
        system_env=config.get("system_env") if config.get("system_env") in ("mathlib", "basic") else None,
        preset=(
            _fields(config["preset"], ("id", "name", "version"))
            if isinstance(config.get("preset"), dict)
            else None
        ),
        environments=_environments(folder / "project", meta),
        validation=progress.get("validation", "lean"),
        progress=progress,
        agents=agents,
        jobs=jobs,
        goals=goals,
        claim_prefix=[k for k in order if k in goals],
        decisions=[_fields(dict(r), r.keys()) for r in decisions],
        events=events[-RECENT_EVENTS:] if recent else events,
        event_count=count,
        events_truncated=truncated or bool(events and count != events[-1]["id"]),
        model_calls=calls,
        task_prefix=prefix,
        started_at=_visible(started_at),
        run_clock=clock.snapshot(row["state"]),
        run_segment=segment.snapshot(row["state"], not raw_events or count == raw_events[0]["id"]),
        delivery=receipt,
        integrity=integrity,
    )
    from .graph import add_reuse, project

    # A delta has no split prefix. Its recipient already has the original order.
    current = add_reuse(folder, config, meta, view, checked, originals)
    if binding != _binding_stamp(folder / "project", config.get("plan")):
        current = set()
        view.update(reference_scope="refresh", reference_reason="binding")
        view.pop("reference_partial", None)
        view.pop("proof_dependencies", None)
        view.pop("evidence_scope", None)
    project(view, meta.get("targets", {}), held, current=current, numbered=not recent)
    if status := _delivery_status(view, boundary, source_current):
        view["delivery_status"] = status
        if status == "refuted" and "planning" in view:
            # Keep the blocked positive branch in the plan, not as a proposed next action.
            view["planning"]["replan"] = False
    return view


# The proof reader follows named definitions in this run only. In particular it
# never sends an arbitrary symbol, file name or a query to a running Lean server.
_DEFINITION = re.compile(
    r"^(?:(?:protected|noncomputable|public)\s+)*"
    r"(def|abbrev|structure|class|inductive)\s+([\w.']+)(?=[\s:({\[]|$)"
)
_IMPORT = re.compile(r"(?m)^(?:public\s+)?import\s+(?:all\s+)?([\w.']+)")
_NOTATION = re.compile(r'^local notation "(\w+)"\s*=>\s*(.+)$')
_BINDERS = re.compile(r"(?:[({⦃]|[∀∃]|\b(?:fun|let)\s)\s*([\w' ]+?)(?=\s*(?::|∈|=>|,))")


def _definition_lines(source):
    """Conservative fallback for a local module before .ilean is available."""
    namespace, scopes, comment = [], [], 0
    for i, line in enumerate(source):
        before = comment
        comment = max(0, comment + line.count("/-") - line.count("-/"))
        if before or comment or not line or line[0].isspace():
            continue
        if line.startswith("namespace ") and len(line.split()) > 1:
            namespace.append(line.split()[1])
            scopes.append(True)
        elif re.match(r"^(?:noncomputable )?section\b", line):
            scopes.append(False)
        elif re.match(r"^end\b", line) and scopes:
            if scopes.pop():
                namespace.pop()
        match = _DEFINITION.match(line)
        if match:
            end = i + 1
            while end < len(source) and source[end].startswith((" ", "\t")):
                end += 1
            yield ".".join([*namespace, match[2]]), (i, end - 1, len(source[end - 1]))


def _local_notation(source, start, code):
    """Show only simple, in-scope notation used by this declaration."""
    tokens = set(MODULE.findall(code))
    scopes = [{}]
    for line in source[:start]:
        if re.match(r"^(?:(?:@\[expose\]|public|noncomputable) )*(?:section|namespace)\b", line):
            scopes.append({})
        elif re.match(r"^end\b", line) and len(scopes) > 1:
            scopes.pop()
        else:
            match = _NOTATION.match(line)
            if match and match[1] in tokens and _visible(line) == line:
                scopes[-1][match[1]] = line
    return list({k: v for scope in scopes for k, v in scope.items()}.values())


def _index_refs(index, decl, source, text, *, header=False):
    """Read occurrences from Lean's elaborated reference table, in source order."""
    tokens = set(MODULE.findall(text))
    cutoff = None
    if header:
        # A proof can use a constant with the same spelling as a local binder.
        span = index["decls"][decl]
        for i in range(span[4], min(span[2] + 1, len(source))):
            prefix, sep, _ = source[i].partition(":=")
            if sep:
                cutoff = (i, len(prefix.encode("utf-16-le")) // 2)
                break
        if not cutoff:
            return []
    matches = []
    for key, entry in index.get("references", {}).items():
        ref = _json(key).get("c")
        if not isinstance(ref, dict) or not isinstance(entry, dict):
            continue
        name, module = ref.get("n"), ref.get("m")
        if not name or not module or not MODULE.fullmatch(name) or not MODULE.fullmatch(module):
            continue
        for loc in entry.get("usages", []):
            if len(loc) < 5 or loc[4] != decl:
                continue
            row, start, last, end = loc[:4]
            if row != last or not 0 <= row < len(source) or cutoff and (row, start) >= cutoff:
                continue
            # LSP columns are UTF-16 code units.
            raw = source[row].encode("utf-16-le")
            word = raw[2 * start : 2 * end].decode("utf-16-le", errors="ignore")
            # Accept ranges with or without the explicit root qualifier.
            if word == name and raw.endswith("_root_.".encode("utf-16-le"), 0, 2 * start):
                word = "_root_." + word
            if word.startswith("_root_."):
                matches_name = word.removeprefix("_root_.") == name
            else:
                matches_name = word == name or name.endswith("." + word)
            # A constant may be followed by field notation (e.g. chart.symm.trans).
            if matches_name and (word in tokens or any(t.startswith(word + ".") for t in tokens)):
                matches.append((row, start, word, name, module))
    return [(word, name, module) for _, _, word, name, module in sorted(matches)]


def _read_definitions(base, workspaces, header, decl, module, templates):
    """Return a finite graph. The browser expands individual paths on demand."""
    files, nodes, fallback, imports = {}, {}, {}, {}
    budget = 32 * 1024 * 1024

    def load(mod):
        nonlocal budget
        if mod in files:
            return files[mod]
        if not MODULE.fullmatch(mod) or len(files) >= 512 or budget <= 0:
            return None
        name = mod.replace(".", "/")
        sources = [p for ws in workspaces if (p := _relative(base, ws, name + ".lean"))]
        files[mod] = None
        if not sources:
            if mod in templates:
                files[mod] = (templates[mod].splitlines(), {})
            return files[mod]
        if len(sources) != 1:
            return None
        path = sources[0]
        if path.stat().st_nlink != 1 or path.stat().st_size > min(2 * 1024 * 1024, budget):
            return None
        budget -= path.stat().st_size
        lines = path.read_text(encoding="utf-8").splitlines()
        workspace = path.parents[name.count("/")]
        compiled = workspace / ".lake/build/lib/lean" / (name + ".ilean")
        idx = {}
        if (
            compiled.is_file()
            and compiled.resolve() == compiled
            and compiled.stat().st_nlink == 1
            and compiled.stat().st_size <= min(4 * 1024 * 1024, budget)
        ):
            budget -= compiled.stat().st_size
            idx = _json(compiled.read_bytes())
            if idx.get("module") != mod or not isinstance(idx.get("decls"), dict):
                idx = {}
        files[mod] = (lines, idx)
        return files[mod]

    def uncompiled(mod, lines, name, code):
        # Scan only the project's own transitive imports. Require a unique match
        # in the current namespace or explicitly opened namespaces.
        todo, visible = [mod], set()
        while todo:
            item = todo.pop()
            if item in visible:
                continue
            if item not in fallback:
                src = load(item)
                if not src:
                    continue
                fallback[item] = dict(_definition_lines(src[0]))
                imports[item] = _IMPORT.findall("\n".join(src[0]))
            visible.add(item)
            todo.extend(imports[item])
        ns = name.rpartition(".")[0]
        prefixes = []
        while ns:
            prefixes.append(ns + ".")
            ns = ns.rpartition(".")[0]
        prefixes.append("")
        opens = [
            s
            for line in lines
            if line.startswith("open ") and not line.startswith("open scoped ")
            for s in line.split()[1:]
            if MODULE.fullmatch(s)
        ]
        opened = {prefix + s + "." for prefix in prefixes for s in opens}
        bound = {v for group in _BINDERS.findall(code) for v in group.split()}
        symbols = {}
        for item in visible:
            for symbol in fallback[item]:
                symbols.setdefault(symbol, []).append(item)

        def lookup(token):
            # Try a qualified name before interpreting the tail as field notation.
            while token:
                for prefix in prefixes:
                    key = prefix + token
                    if key in symbols:
                        return (token, key, symbols[key][0]) if len(symbols[key]) == 1 else None
                found = [(p + token, file) for p in opened for file in symbols.get(p + token, [])]
                if found:
                    return (token, *found[0]) if len(found) == 1 else None
                token = token.rpartition(".")[0]

        for token in dict.fromkeys(MODULE.findall(code)):
            if token in ("def", "abbrev", "theorem", "lemma") or token.partition(".")[0] in bound:
                continue
            match = lookup(token)
            if match:
                yield match

    def refs(mod, name, lines, idx, code, depth):
        if depth >= 32:
            return []
        indexed = name in idx.get("decls", {})
        edges = (
            _index_refs(idx, name, lines, code, header=depth == 0)
            if indexed
            else uncompiled(mod, lines, name, code)
        )
        result, seen = [], set()
        for token, key, file in edges:
            if key in seen or key == name:
                continue
            seen.add(key)
            if key not in nodes and len(nodes) < 128:
                resolve(file, key, depth + 1)
            if key in nodes:
                result.append(dict(name=key, token=token))
        return result

    def resolve(mod, key, depth):
        src = load(mod)
        if not src:
            return
        lines, idx = src
        span = idx.get("decls", {}).get(key)
        if span and len(span) >= 8:
            # Use the declaration's name line, omitting its preceding doc comment.
            start, end, col = span[4], span[2], span[3]
            if not 0 <= start <= end < len(lines):
                return
            col = len(lines[end].encode("utf-16-le")[: col * 2].decode("utf-16-le", errors="ignore"))
        else:
            bounds = (fallback[mod] if mod in fallback else dict(_definition_lines(lines))).get(key)
            if not bounds:
                return
            start, end, col = bounds
        first = _DEFINITION.match(lines[start])
        if not first or not (key == first[2] or key.endswith("." + first[2])):
            return
        code = "\n".join([*lines[start:end], lines[end][:col]]).strip()
        if (
            len(code) > 24000
            or _SECRET.search(code)
            or _PATH.search(code)
            or re.search(r"(?m)^\s*(?:theorem|lemma|example|#|import|axiom|private)\b", code)
            or first[1] in ("def", "abbrev")
            and not re.search(r":=\s*\S", code)
        ):
            return
        node = dict(
            name=key,
            file=mod.replace(".", "/") + ".lean",
            line=start + 1,
            code=code,
            notation=_local_notation(lines, start, code),
            refs=[],
        )
        nodes[key] = node
        node["refs"] = refs(mod, key, lines, idx, code, depth)

    source = load(module)
    if not source:
        return dict(roots=[], nodes={})
    lines, index = source
    roots = refs(module, decl, lines, index, header, 0)
    first = header.splitlines()[0]
    start = next((i for i, line in enumerate(lines) if line.strip().startswith(first)), 0)
    return dict(roots=roots, nodes=nodes, notation=_local_notation(lines, start, header))


def definitions(home, run_id, goal):
    """Resolve only definitions reachable from one visible declaration."""
    with _read(Path(home).expanduser().resolve(), run_id) as (folder, _, row):
        config = _json(row.get("config"))
        plan = config.get("plan")
        root = row["goal"]
    project = folder / "project"
    meta = _file(project, ".proof-project.json")
    if not plan or meta.get("plan") != plan:
        raise RunError("未找到目标计划")
    entry = _goals(folder, plan, root, meta).get(goal)
    if entry is None and (config.get("prior_proofs") or config.get("preset_digest")):
        dependencies = snapshot(home, run_id).get("proof_dependencies", {})
        entry = dependencies.get("nodes", {}).get(goal)
    workspaces = meta.get("workspaces", [])
    if not entry or not entry["header"] or entry["workspace"] not in workspaces:
        raise RunError("未找到目标声明")
    if entry["modules"] and not entry["proof"]:
        # A generated bundle has no public bodies until it has been accepted.
        return dict(roots=[], nodes={})
    templates = {}
    for target in meta.get("targets", {}).values():
        for part in [target, *target.get("modules", [])]:
            if isinstance(part.get("file"), str) and isinstance(part.get("header"), str):
                templates[part["file"].removesuffix(".lean").replace("/", ".")] = part["header"]
    mod = entry["file"].removesuffix(".lean").replace("/", ".")
    return _read_definitions(
        project / Path(plan).parent, workspaces, entry["header"], entry["decl"], mod, templates
    )
