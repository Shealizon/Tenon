"""Run-local admission and metering. Debits share the journal writer transaction."""

from hashlib import sha256
import json
import math

from tenon.portable import user_id
from . import connections
import time
from time import monotonic

from .state import FINISHED, UNPREPARED, BudgetExhausted, RunError, encode, now, record

FIELDS = ("max_tokens", "max_responses", "min_remaining_percent", "max_turns", "max_api_cents")
MAX_INTEGER = 2**53 - 1
QUOTA_TTL = 30
QUOTA_RETRY_DELAYS = (1, 2)
# Only these local labels can reach the journal, never raw RPC messages.
_QUOTA_ERRORS = {
    "resources": "系统文件或内存资源不足",
    "timeout": "查询超时",
    "transport": "Codex 连接中断",
    "api_connection": "网络连接失败",
    "api_error": "服务返回错误",
    "rate_limit": "查询频率受限",
    "server_busy": "服务繁忙",
    "empty": "未返回有效的主订阅窗口",
    "incomplete": "OpenCode Go 额度窗口不完整",
    "expired": "额度窗口已过期",
    "unknown": "查询未成功",
}
_QUOTA_PERMANENT = {
    "authentication": "账号验证失败，请检查 Codex 登录状态",
    "go_auth": "请检查 OpenCode Go 密钥和订阅状态",
    "go_access": "无法访问 OpenCode Go 凭据，请检查模型连接授权",
    "go_protocol": "无法查询 OpenCode Go 额度，请检查 Tenon 版本和模型连接",
    "client_unavailable": "无法启动 Codex，请检查可执行文件",
    "unsupported_protocol": "Codex 不支持额度查询，请检查版本",
    "invalid_request": "Codex 拒绝了查询参数，请检查版本",
    "usage_limit": "服务报告用量受限，请检查账号额度",
}


class BudgetConflict(RunError):
    """Another editor committed first."""


class AwaitResponse(Exception):
    """Remaining response slots are reserved for requests in flight."""


class RefreshQuota(Exception):
    """Read the account outside the SQLite transaction and retry admission."""


def validate(changes):
    if not isinstance(changes, dict) or not changes or changes.keys() - set(FIELDS):
        raise RunError("请选择要修改的预算项")
    for key, value in changes.items():
        if value is None and key != "max_turns":
            continue
        maximum = 100 if key == "min_remaining_percent" else MAX_INTEGER
        if type(value) is not int or not 1 <= value <= maximum:
            raise RunError(f"{key} 必须为 1 至 {maximum} 的整数")
    return changes


def _read(db):
    return json.loads(db.execute("SELECT config FROM run").fetchone()[0])


def _save(db, config):
    db.execute("UPDATE run SET config=?", (encode(config),))


def _meter(db, config):
    # Legacy journals have no token counters. Reconstruct paired, successful
    # automatic responses, but never pass an unknown historic cost off as zero.
    if "meter" not in config:
        calls = responses = 0
        pending = set()
        for kind, agent, data in db.execute("""SELECT kind,agent,data FROM events
                WHERE kind IN ('model_request','chat_request','model_result') ORDER BY id"""):
            if kind == "model_request":
                pending.add(agent)
                calls += 1
            else:
                if kind == "model_result" and agent in pending and json.loads(data).get("success") is True:
                    responses += 1
                pending.discard(agent)
        config.setdefault("charged_turns", calls)
        config["meter"] = dict(
            responses=responses,
            tokens=0,
            incomplete=bool(config["charged_turns"]),
            active={},
            windows=[],
            observed_at=None,
            checked=None,
        )
    return config["meter"]


def check(config):
    """Validate counters before using them, including on resume from a backup."""
    if "max_turns" not in config:
        raise RunError("缺少自动请求保护上限")
    validate({k: config[k] for k in FIELDS if k in config})
    if any(
        type(n) is not int or n < 0 for n in (config.get("charged_turns", 0), config.get("budget_version", 0))
    ):
        raise RunError("预算记录异常，请检查运行数据")
    if "meter" not in config:
        return
    m = config["meter"]
    if (
        not isinstance(m, dict)
        or type(m.get("incomplete")) is not bool
        or not isinstance(m.get("active"), dict)
        or not isinstance(m.get("windows"), list)
        or any(type(m.get(k)) is not int or m[k] < 0 for k in ("tokens", "responses"))
        or m["responses"] + len(m["active"]) > config.get("charged_turns", 0)
        or not {"observed_at", "checked"} <= set(m)
        or any(
            m.get(k) is not None and (type(m[k]) not in (float, int) or not 0 <= m[k] < math.inf)
            for k in ("observed_at", "checked")
        )
        or type(m.get("quota_retry", 0)) not in (float, int)
    ):
        raise RunError("预算计数损坏，请检查运行数据")
    amount = m.get("api_cents", 0)
    pending = m.get("api_pending", {})
    if (
        type(amount) not in (int, float)
        or not 0 <= amount < math.inf
        or type(m.get("api_incomplete", False)) is not bool
        or not isinstance(pending, dict)
        or pending.keys() - m["active"].keys()
        or any(
            not isinstance(x, dict)
            or any(type(v) not in (int, float) or not 0 <= v < math.inf for v in x.values())
            for x in pending.values()
        )
    ):
        raise RunError("API 费用记录损坏，请检查运行数据")
    go = m.get("quota_source") is not None
    for w in m["windows"]:
        if (
            not isinstance(w, dict)
            or w.get("name") not in (("rolling", "weekly", "monthly") if go else ("primary", "secondary"))
            or type(w.get("remaining")) is not int
            or not 0 <= w["remaining"] <= 100
            or w.keys() - {"name", "remaining", "minutes", "resets_at"}
            or any(w.get(k) is not None and type(w[k]) is not int for k in ("minutes", "resets_at"))
        ):
            raise RunError("订阅额度记录异常，请检查运行数据")
    if go and {w["name"] for w in m["windows"] if w.get("resets_at")} != {"rolling", "weekly", "monthly"}:
        raise RunError("OpenCode Go 额度窗口不完整，请检查运行数据")


def _fresh(meter):
    stamp = time.time()
    return (
        bool(meter["windows"])
        and meter["checked"] is not None
        and 0 <= stamp - meter["checked"] < QUOTA_TTL
        and all(not w.get("resets_at") or w["resets_at"] > stamp for w in meter["windows"])
    )


def _go_connection(home, model):
    if home and connections.is_api(model):
        connection = connections.resolve(home, model)
        if connection["provider"] == "opencode-go":
            return connection
    return None


def _source(go, home):
    # Old clients use a non-null quota_source as the Go window discriminator.
    if go:
        return sha256(f"{go['id']}:{go.get('key_id')}".encode()).hexdigest()
    account = connections.account_ref(home) if home else None
    return account if account and account.startswith("codex:") and account != "codex:local" else None


def _recorded_source(meter):
    return meter.get("quota_source") or meter.get("quota_account")


def snapshot(db, config=None, *, home=None, pricing=None):
    config = _read(db) if config is None else config
    check(config)
    m = _meter(db, config)
    turns = config["charged_turns"]
    base, overrides = config.get("model"), config.get("role_models", {})
    api_only = connections.api_only(base, overrides)
    go = pricing if pricing and pricing.get("provider") == "opencode-go" else None
    if api_only and home and pricing is None:
        try:
            go = _go_connection(home, base)
        except RunError:
            pass  # A deleted connection must not make a project unreadable.
    provider = "opencode-go" if go else None if api_only or pricing is not None else "codex"
    current = bool(provider and m["windows"]) and _recorded_source(m) == _source(go, home)
    fresh = current and _fresh(m)
    floor = config.get("min_remaining_percent") if provider else None
    tokens = m["tokens"]
    hits = {}
    has_api = any(connections.is_api(x) for x in [base, *overrides.values()]) or "api_cents" in m
    api_cap = config.get("max_api_cents")
    if api_cap and (m.get("api_incomplete") or m.get("api_cents", 0) >= api_cap):
        hits["max_api_cents"] = (
            "API 费用记录不完整，无法确认剩余预算。"
            if m.get("api_incomplete")
            else "API 预估费用已达到上限。"
        )
    if config.get("max_tokens"):
        if m["incomplete"]:
            hits["max_tokens"] = "Token 用量记录不完整，无法确认剩余预算。请检查记录或关闭 Token 上限。"
        elif tokens >= config["max_tokens"]:
            hits["max_tokens"] = f"Token 已用 {tokens:,}，达到上限 {config['max_tokens']:,}。"
    if config.get("max_responses") and m["responses"] >= config["max_responses"]:
        hits["max_responses"] = f"已收到 {m['responses']:,} 轮响应，达到响应上限。"
    cap = config.get("max_turns")
    if cap and turns >= cap:
        hits["max_turns"] = f"本轮已用完 {cap} 次模型调用。可用 resume --extra-turns N 追加"
    if floor and fresh:
        left = min(w["remaining"] for w in m["windows"])
        if left <= floor:
            hits["min_remaining_percent"] = f"订阅剩余 {left:g}%，已触及保留下限 {floor}%。"
    return dict(
        {key: config.get(key) for key in FIELDS},
        version=config.get("budget_version", 0),
        api_only=api_only,
        has_api=has_api,
        api_cents=m.get("api_cents", 0),
        api_incomplete=bool(m.get("api_incomplete")),
        responses=m["responses"],
        turns=turns,
        tokens=tokens if tokens or not m["incomplete"] else None,
        token_complete=not m["incomplete"],
        in_flight=len(m["active"]),
        quota_provider=provider,
        windows=m["windows"] if current else [],
        observed_at=m["observed_at"] if current else None,
        quota_fresh=fresh,
        hit=list(hits),
        reason=next(iter(hits.values()), None),
    )


def update(journal, changes, *, expected_version=None, channel="cli", guard=None):
    changes = validate(changes)
    with journal.connect(write=True) as db:
        row = db.execute("SELECT id,state,config FROM run").fetchone()
        if row["id"] != journal.id or row["state"] in FINISHED:
            raise RunError("已结束的运行无法修改预算")
        if row["state"] in UNPREPARED:
            raise RunError("工程尚未准备就绪")
        if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='role_actors'").fetchone():
            if not db.execute(
                """SELECT 1 FROM role_actors a JOIN role_grants g ON a.name=g.name
                               WHERE a.name='local' AND a.kind='human' AND a.owner_uid=?
                               AND g.role='owner' AND g.task='' AND g.workspace=''""",
                (user_id(),),
            ).fetchone():
                raise RunError("仅本机 Owner 能调整预算")
        config = json.loads(row["config"])
        version = config.get("budget_version", 0)
        if expected_version is not None and (
            type(expected_version) is not int or expected_version != version
        ):
            raise BudgetConflict("预算已由其他页面修改，请重新载入")
        if guard:
            guard(row, config, snapshot(db, config, home=journal.home))
        previous = {k: config.get(k) for k in changes}
        if previous != changes:
            config.update(changes, budget_version=version + 1)
            db.execute("UPDATE run SET config=?,updated=?", (encode(config), now()))
            record(
                db,
                "budget_changed",
                "user",
                role="owner",
                actor_type="human",
                actor="local",
                channel=channel,
                previous=previous,
                changes=changes,
                version=version + 1,
            )
        return snapshot(db, config, home=journal.home)


def reset(config):
    """An abandoned request cannot reserve a response after a restart."""
    meter = config.get("meter")
    if meter:
        if meter["active"]:
            meter["incomplete"] = True
        if meter.pop("api_pending", {}):
            meter["api_incomplete"] = True
        meter["active"].clear()
        meter["checked"] = None
        meter.pop("quota_retry", None)


def admit(db, name, *, pricing=None, home=None):
    config = _read(db)
    meter = _meter(db, config)
    # Keep the saved reserve even when the project uses a metered API.
    view = snapshot(db, config, pricing=pricing, home=home)
    floor = view["min_remaining_percent"] if view["quota_provider"] else None
    if view["reason"]:
        raise BudgetExhausted(view["reason"])
    if view["max_responses"] and view["responses"] + view["in_flight"] >= view["max_responses"]:
        raise AwaitResponse()
    if not view["quota_fresh"] and (
        floor or view["quota_provider"] == "opencode-go" and meter.get("quota_retry", 0) <= time.time()
    ):
        raise RefreshQuota()
    # Do not spend the last estimated turn several times concurrently.
    # Unknown RPC size is never debited. Allow one request to make progress.
    if view["in_flight"]:
        if view["max_tokens"]:
            average = (view["tokens"] or 0) // max(1, view["responses"])
            remaining = view["max_tokens"] - (view["tokens"] or 0)
            if remaining < (view["in_flight"] + 1) * max(1, average):
                raise AwaitResponse()
        if floor and min(w["remaining"] for w in view["windows"]) <= floor + 1:
            raise AwaitResponse()
    if pricing is not None:
        meter.setdefault("api_cents", 0)
        pending = meter.setdefault("api_pending", {})
        terms = {key: pricing[key] for key in connections.PRICES if key in pricing}
        if view["max_api_cents"]:
            # Reserve a worst-case request before releasing SQLite's writer lock.
            terms["reserved"] = connections.reserve_cents(pricing)
            if terms["reserved"] is None:
                raise BudgetExhausted("请为 API 模型填写价格、上下文和输出上限。")
            due = view["api_cents"] + terms["reserved"]
            if due > view["max_api_cents"]:
                raise BudgetExhausted("API 剩余预算不足以覆盖一次最大请求。")
            if any("reserved" not in x for x in pending.values()) or (
                due + sum(x["reserved"] for x in pending.values()) > view["max_api_cents"]
            ):
                raise AwaitResponse()
        pending[name] = terms
    config["meter"]["active"][name] = "requested"
    config["charged_turns"] += 1
    _save(db, config)
    return config


def settle(db, name, success):
    config = _read(db)
    meter = config.get("meter")
    if not meter or name not in meter["active"]:
        return  # Manual chat has no automatic reservation.
    status = meter["active"].pop(name)
    floor = config.get("min_remaining_percent")
    if meter.get("quota_source") and floor and any(w["remaining"] <= floor + 1 for w in meter["windows"]):
        # Go sends no live notifications. Check again after this final serial request.
        meter["checked"] = None
    terms = meter.get("api_pending", {}).pop(name, None)
    if terms is not None and (success or status == "started"):
        meter["api_incomplete"] = True
    meter["responses"] += int(success)
    if status != "metered" and (success or status == "started"):
        meter["incomplete"] = True
    _save(db, config)


def local_denial(data):
    """An explicit local rejection before sending a model request."""
    return data.get("local") is True and data.get("category") in (
        "authentication",
        "thread_missing",
        "unsupported_protocol",
    )


def observe(db, name, kind, data, *, home=None):
    config = _read(db)
    meter = _meter(db, config)
    active = meter["active"]
    if kind == "rate_limits":
        source = _source(None, home)
        if _recorded_source(meter) != source:
            meter.update(windows=[], checked=None, quota_source=None, quota_account=source)
        # Notifications can update just one of several account windows.
        windows = {w["name"]: w for w in meter["windows"]}
        for w in data["windows"]:
            prior = windows.get(w["name"], {})
            revised = {**prior, **{k: v for k, v in w.items() if v is not None}}
            if (
                prior
                and (not prior.get("resets_at") or prior["resets_at"] > time.time())
                and revised.get("resets_at") == prior.get("resets_at")
            ):
                revised["remaining"] = min(prior["remaining"], revised["remaining"])
            windows[w["name"]] = revised
        meter.update(
            windows=list(windows.values()),
            observed_at=int(time.time()),
            revision=meter.get("revision", 0) + 1,
        )
    elif (
        kind == "request_rejected"
        and local_denial(data)
        and active.get(name) == "requested"
        and name not in meter.get("api_pending", {})
    ):
        # Codex preflight failed before turn/start.
        active.pop(name)
        config["charged_turns"] -= 1
    elif kind == "request_rejected" and name in meter.get("api_pending", {}):
        # An HTTP rejection counts as an attempt. A local key denial never reached the provider.
        meter["api_pending"].pop(name)
        if local_denial(data):
            active.pop(name)
            config["charged_turns"] -= 1
        else:
            active[name] = "rejected"
    elif kind == "turn_started" and active.get(name) == "requested":
        active[name] = "started"
        if home:
            meter["last_account"] = connections.account_ref(home, admitted=True)
    elif kind == "token_usage":
        data["charged_tokens"] = 0
        # Advance even for chat. A resumed automatic thread may share its
        # cumulative baseline with a preceding manual turn.
        thread, total = data["thread_id"], data["total"]
        db.execute(
            "CREATE TABLE IF NOT EXISTS budget_threads(thread TEXT PRIMARY KEY, total INTEGER NOT NULL)"
        )
        last = db.execute("SELECT total FROM budget_threads WHERE thread=?", (thread,)).fetchone()
        if last and last[0] >= total:
            return
        db.execute("INSERT OR REPLACE INTO budget_threads VALUES(?,?)", (thread, total))
        if name in active:
            terms = meter.get("api_pending", {}).pop(name, None)
            if terms is not None:
                charge = connections.cost_cents(terms, data)
                if charge is None:
                    meter["api_incomplete"] = True
                else:
                    data["api_cents"] = charge
                    meter["api_cents"] += charge
            # Journal the actual debit, including zero for duplicates and manual turns.
            data["charged_tokens"] = total - (last[0] if last else 0)
            meter["tokens"] += data["charged_tokens"]
            active[name] = "metered"
    else:
        return
    _save(db, config)


def _query_quota(executable, *, home=None, go=None):
    from .codex import CodexError, CodexTimeout, read_rate_limits

    try:
        windows = connections.go_windows(home, go) if go else read_rate_limits(executable, home=home)
        if go and not windows:
            return [], "incomplete"
    except RunError:
        if go:
            return [], "go_access"
        raise
    except CodexTimeout:
        return [], "timeout"
    except CodexError as exc:
        code = exc.category
        if go:
            if getattr(exc, "credential_error", False):
                return [], "go_access"
            if code == "transport":
                return [], "api_connection"
            if code == "authentication":
                return [], "go_auth"
            if code in ("model_unavailable", "invalid_request"):
                return [], "go_protocol"
        return [], code if code in _QUOTA_ERRORS or code in _QUOTA_PERMANENT else "unknown"
    return windows, None if windows else "empty"


def refresh(journal, executable, *, wait=time.sleep, manual=False):
    """One serialized refresh per wave. Never hold a transaction across RPCs or backoff."""
    for attempt, delay in enumerate((*QUOTA_RETRY_DELAYS, None), 1):
        with journal.connect() as db:
            config = _read(db)
            before = _meter(db, config)
            go = _go_connection(journal.home, config.get("model"))
            if connections.is_api(config.get("model")) and not go:
                raise RunError("该模型连接不支持订阅额度查询")
            required = manual or config.get("min_remaining_percent")
            if not go and not required:
                return
            source = _source(go, journal.home)
            if _recorded_source(before) == source and _fresh(before):
                return
            if not required and before.get("quota_retry", 0) > time.time():
                return
            if attempt == 1:
                # Include notifications received during earlier failed attempts.
                revision = before.get("revision")
        start = monotonic()
        windows, error = _query_quota(executable, home=journal.home, go=go)
        elapsed = round((monotonic() - start) * 1000)
        with journal.connect(write=True) as db:
            config = _read(db)
            required = manual or config.get("min_remaining_percent")
            if not go and not required:
                return
            meter = _meter(db, config)
            stamp = time.time()
            if windows and not go and source != _source(None, journal.home):
                raise RunError("账号已切换，请重新读取订阅额度")
            if windows and not go and _recorded_source(meter) == source and meter.get("revision") != revision:
                # In-flight turns can lower the balance during a refresh.
                current = {w["name"]: w for w in windows}
                for w in meter["windows"]:
                    if w.get("resets_at") and w["resets_at"] <= stamp:
                        continue
                    prior = current.get(w["name"])
                    if not prior or w["remaining"] < prior["remaining"]:
                        current[w["name"]] = {**(prior or {}), **w}
                windows = list(current.values())
            if windows and _fresh(dict(windows=windows, checked=stamp)):
                meter.update(
                    windows=windows,
                    observed_at=int(stamp),
                    checked=stamp,
                    quota_source=source if go else None,
                    quota_account=None if go else source,
                )
                meter.pop("quota_retry", None)
                _save(db, config)
                record(db, "rate_limits", windows=windows, source="account", duration_ms=elapsed)
                return
            error = error or "expired"
            if not required:
                # Optional telemetry: a missing reading must not consume project
                # requests or continually stall a project with no reserve.
                meter["quota_retry"] = stamp + QUOTA_TTL
                _save(db, config)
            if not required or error in _QUOTA_PERMANENT:
                delay = None
            record(
                db,
                "quota_read_failed",
                actor="system:runtime",
                actor_type="system",
                role="runtime",
                category=error,
                attempt=attempt,
                duration_ms=elapsed,
                delay_ms=(delay or 0) * 1000,
            )
        # Commit the diagnostic even when this is the final attempt.
        if not required:
            return
        if delay is None:
            reason = _QUOTA_PERMANENT.get(error) or f"已尝试 {attempt} 次，{_QUOTA_ERRORS[error]}"
            raise BudgetExhausted(f"无法读取有效的订阅剩余额度（{reason}）。已保留进度，恢复时将重新查询。")
        wait(delay)
