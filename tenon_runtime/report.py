"""Summaries use the journal for operations and the plan for mathematics."""

from collections import Counter
from datetime import datetime, timezone
import json
import shlex

from . import budget, connections
from .proof import META, write
from .scheduling import effective_mode
from .scope import delivery, management_log
from .state import LIVE, RUN_ID


# Reporting only. Budget checks keep using the unmodified cumulative meter.
_USAGE = ("turns", "tokens", "cents")


def _legacy_prefix(db, key, source, totals):
    """Trust old copy attribution only when the journal reconciles with all three counters."""
    parts, threads = {}, {}
    for event, kind, raw in db.execute("""SELECT id,kind,data FROM events
            WHERE kind IN ('model_request','chat_request','token_usage') ORDER BY id"""):
        row = json.loads(raw)
        origin = row.get("run_id")
        if kind == "chat_request" or not isinstance(origin, str) or not RUN_ID.fullmatch(origin):
            return None
        if origin not in parts:
            parts[origin] = dict(id=origin, turns=0, tokens=0, cents=0)
        elif origin != next(reversed(parts)):
            return None
        part = parts[origin]
        part["through"] = [1, event]
        if kind == "model_request":
            part["turns"] += 1
        else:
            thread, total = row["thread_id"], row["total"]
            previous = threads.get(thread, 0)
            threads[thread] = max(total, previous)
            part["tokens"] += row.get("charged_tokens", max(0, total - previous))
            part["cents"] += row.get("api_cents", 0)
    if any(sum(p[k] for p in parts.values()) != totals[k] for k in _USAGE):
        return None
    if key in parts and key != next(reversed(parts)):
        return None
    parts.pop(key, None)
    if source not in parts or source != next(reversed(parts)):
        return None
    return list(parts.values())


def usage_segments(db, key, config):
    """One append-only segment per origin, including prefixes retained after a project is deleted."""
    meter = config.get("meter") or {}
    turns = config.get("charged_turns", 0)
    invalid = not isinstance(meter, dict) or any(
        type(n) is not int or n < 0 for n in (turns, meter.get("tokens", 0), meter.get("api_cents", 0))
    )
    if invalid:
        turns, meter = 0, {}
    totals = dict(
        turns=turns,
        tokens=meter.get("tokens", 0),
        cents=meter.get("api_cents", 0),
        partial=bool(invalid or meter.get("incomplete") or turns and not meter),
        cost_partial=bool(meter.get("api_incomplete")),
    )
    # A commission revision starts event IDs over but retains the meter.
    end = [config.get("revision", 1), db.execute("SELECT coalesce(max(id),0) FROM events").fetchone()[0]]
    own = dict(id=key, through=end, **{k: totals[k] for k in _USAGE})
    prefix = config.get("usage_prefix", [])
    source = config.get("duplicated_from") or config.get("restored_from")
    try:
        if source and "usage_prefix" not in config:
            prefix = _legacy_prefix(db, key, source, totals)
        if not isinstance(prefix, list) or (source and not prefix):
            raise ValueError
        if prefix and prefix[-1]["id"] not in (source, config.get("restored_from")):
            raise ValueError
        seen, last = {key}, [1, 0]
        for p in prefix:
            if (
                not RUN_ID.fullmatch(p["id"])
                or p["id"] in seen
                or p.get("uncertain")
                or not isinstance(p["through"], list)
                or len(p["through"]) != 2
                or any(type(n) is not int or n < 0 for n in p["through"])
                or not last <= p["through"] <= end
                or any(type(p[k]) is not int or not 0 <= p[k] <= own[k] for k in _USAGE)
            ):
                raise ValueError
            seen.add(p["id"])
            last = p["through"]
            for k in _USAGE:
                own[k] -= p[k]
        return totals, [*prefix, own]
    except (ValueError, KeyError, TypeError, AttributeError):
        # Never infer shared history from equal titles, dates or usage alone.
        return totals, [dict(id=key, through=end, uncertain=True, **{k: totals[k] for k in _USAGE})]


def delivery_status(data):
    """Keep portable report headings and filenames on the same evidence boundary."""
    if data["integrity"]:
        return "review", "当前工程待复核"
    if data["accepted"]:
        return "verified", "已通过 Lean 核验"
    if data.get("verdict") == "refuted":
        return "refuted", "含证伪" if any(
            item.get("status") == "proved" for item in data.get("items", [])
        ) else "原命题已证伪，否定命题已核验"
    return "progress", "阶段记录（尚未通过整体验收）"


def cumulative_usage(data):
    scope = data.get("usage_scope")
    if not scope:
        return ""
    detail = "本版" if scope == "revision" else "可追溯的"
    calls, tokens = data.get("charged_calls"), data.get("cumulative_tokens")
    budget = f"{calls:,} 次" if calls is not None else "未知"
    recorded = f"{tokens:,}" if tokens is not None else "未知"
    if tokens is not None and data.get("meter_incomplete"):
        recorded = "至少 " + recorded
    return f"请求尝试和 Token 明细仅含{detail}记录。累计计入预算 {budget}，累计 Token {recorded}。"


def fork_usage(fork):
    """Metered requests only. No source IDs or speculative attribution in portable reports."""
    if not fork:
        return ""
    if fork.get("uncertain"):
        return "自动请求的继承与新增用量无法分离。"
    return (
        ("仅含已记录用量。" if fork.get("partial") else "")
        + f"自动请求　继承 {fork['inherited_turns']:,} 次、{fork['inherited_tokens']:,} Token，"
        f"新增 {fork['turns']:,} 次、{fork['tokens']:,} Token。"
    )


def budget_snapshot(db):
    with db.connect() as conn:
        conn.execute("BEGIN")
        return budget.snapshot(conn, home=getattr(db, "home", None))


def budget_lines(data):
    def cap(key):
        return "未设上限" if data[key] is None else f"{data[key]:,}"

    def period(window):
        if window["name"] == "monthly":
            return "月度"
        minutes = window.get("minutes")
        if not minutes:
            return {"primary": "主窗口", "secondary": "次窗口"}.get(window["name"], window["name"])
        if minutes % 1440 == 0:
            return f"{minutes // 1440} 天"
        if minutes % 60 == 0:
            return f"{minutes // 60} 小时"
        return f"{minutes} 分钟"

    tokens = data["tokens"]
    consumed = "未知" if tokens is None else f"{tokens:,}"
    if not data["token_complete"]:
        consumed = f"至少 {tokens:,}（记录不完整）" if tokens else "未知（记录不完整）"
    floor = data["min_remaining_percent"]
    minimum = "未设下限" if floor is None else f"下限 {floor}%"
    windows = "、".join(f"{period(window)} {window['remaining']:g}%" for window in data["windows"])
    if windows and not data.get("quota_fresh"):
        windows += "（上次记录，已过期）"
    lines = [
        f"Token 总量　{consumed} / {cap('max_tokens')}",
        f"响应轮数　{data['responses']:,} / {cap('max_responses')}（成功返回）",
        *(
            [f"订阅剩余　{windows or '未知'}", f"订阅保留　{minimum}"]
            if data.get("quota_provider", "codex")
            else []
        ),
        f"自动请求　{data['turns']:,} / {cap('max_turns')}（含重试）",
    ]
    if data.get("has_api"):
        cap_cents = data.get("max_api_cents")
        price = "未知（记录不完整）" if data.get("api_incomplete") else f"¥{data['api_cents'] / 100:.5f}"
        limit = f"¥{cap_cents / 100:.2f}" if cap_cents else "未设上限"
        lines.append(f"API 预估费用　{price} / {limit}")
    if data.get("in_flight"):
        lines.append(f"仍有 {data['in_flight']} 次请求在途，用量可能继续增加。")
    if data.get("reason"):
        lines.append(f"预算提示　{data['reason']}")
    if data["max_turns"] and (data["max_responses"] or 0) > data["max_turns"]:
        lines.append("自动请求会先达到保护上限，可用 --max-turns 调高。")
    return lines


def _usage(db):
    """Keep call outcomes separate from Lean's answer to the query."""
    totals = {}
    requested = {}
    for row in db.rows("SELECT data FROM events WHERE kind='tool_call' ORDER BY id"):
        call = json.loads(row["data"])
        key = (call["actor"], call["role"])
        entry = totals.setdefault(
            key,
            dict(
                actor=key[0],
                actor_type=call["actor_type"],
                role=key[1],
                calls=0,
                denied=0,
                failed=0,
                tasks=[],
                tools=Counter(),
                hot_checks=0,
                reused=0,
            ),
        )
        entry["calls"] += 1
        entry["tools"][call["tool"]] += 1
        if call["outcome"] in ("denied", "failed"):
            entry[call["outcome"]] += 1
        elif call.get("task") and call["task"] not in entry["tasks"]:
            entry["tasks"].append(call["task"])
        if (call["tool"] in ("lean.goals", "lean.check") or call.get("check")) and "reused" in call:
            entry["hot_checks"] += 1
            entry["reused"] += int(call["reused"])
        if call.get("origin") == "model":
            key = call["tool"] + (" --check" if call.get("check") else "")
            metrics = requested.setdefault(key, Counter())
            metrics["calls"] += 1
            for field in (
                "outer_wait_ms",
                "queue_ms",
                "lean_wait_ms",
                "lean_queue_ms",
                "lean_close_ms",
                "lean_hold_ms",
                "lean_relock_ms",
                "lean_shared",
                "load_ms",
                "auth_ms",
                "execute_ms",
                "result_bytes",
                "truncated",
                "terms",
                "returned",
            ):
                if field in call:
                    metrics[field] += call[field]
    return list(totals.values()), requested


_ASTRA = "gpt-6.3-astra"
_COUNTERS = ("input_tokens", "cached_input_tokens", "output_tokens")
_ROLES = connections.ROLES | {"director"}


def token_metrics(inputs, cached, outputs, models):
    """Compare against the same standard rate regardless of subscription.

    https://help.openai.com/en/articles/12642688-chatgpt-rate-card-for-plus-pro-and-business
    """
    fresh = inputs - cached
    credits = None
    if set(models) == {_ASTRA}:
        credits = (fresh * 200 + cached * 10 + outputs * 1000) / 1_000_000
    return dict(
        tokens=inputs + outputs,
        uncached_input=fresh,
        cached_input=cached,
        output=outputs,
        cache_hit_pct=round(100 * cached / inputs, 3) if inputs else None,
        standard_credits=credits,
    )


def _record_continuation(call, previous, usage, groups, misses):
    """Count only the final delta between two completed turns on one thread."""
    base = call.get("base")
    if (
        not previous
        or not base
        or not usage
        or not call["turn"]
        or call["turn"] != usage.get("turn_id")
        or call["turn"] == base.get("turn_id")
        or previous["turn"] != base.get("turn_id")
    ):
        return
    try:
        inputs, cached, outputs = (
            usage[k] - base[k] for k in ("input_tokens", "cached_input_tokens", "output_tokens")
        )
    except KeyError:  # Earlier journals retained only total tokens.
        return
    if not (inputs > 0 and outputs >= 0 and 0 <= cached <= inputs):
        return
    connection = "resumed" if call.get("resumed") else "continuous"
    if previous["generation"] != call["generation"]:
        connection = "restart"
    gap = (call["start"] - previous["end"]).total_seconds()
    if inputs >= 8192:
        group = groups.setdefault(connection, Counter(calls=0, zero=0, inputs=0, cached=0))
        group.update(calls=1, zero=int(not cached), inputs=inputs, cached=cached)
        # A diagnostic interval, not an assumption about server-side expiry.
        if gap >= 0:
            period = "long" if gap >= 1800 else "short"
            group[period] += 1
            group[period + "_zero"] += int(not cached)
    if not cached:
        changes = [
            k for k in ("model", "effort", "template") if previous[k] and call[k] and previous[k] != call[k]
        ]
        row = dict(
            event=call["event"],
            connection=connection,
            changed=changes,
            **token_metrics(inputs, 0, outputs, [call["model"]]),
        )
        if gap >= 0:
            row["gap_s"] = round(gap, 3)
        misses.append(row)


class RunClock:
    """Project time is the union of running intervals, independent of worker activity."""

    def __init__(self):
        self.first = self.since = self.last = None
        self.seconds = 0
        self.valid = True

    def observe(self, row):
        if row["kind"] == "start":
            # No terminal event before a restart: never charge the unknown gap.
            if self.since is not None:
                self.valid = False
                self.since = None
            return
        try:
            stamp = datetime.fromisoformat(row["time"].replace("Z", "+00:00"))
            state = json.loads(row["data"])["state"]
            previous = self.since or self.last
            if not state or stamp.tzinfo is None or (previous and stamp < previous):
                self.valid = False
            elif state == "running":
                self.since = self.since or stamp
                self.first = self.first or stamp
            elif self.since is not None:
                self.seconds += (stamp - self.since).total_seconds()
                self.last, self.since = stamp, None
        except (ValueError, KeyError, TypeError, AttributeError):
            self.valid = False

    def at(self, stamp):
        return self.seconds + ((stamp - self.since).total_seconds() if self.since else 0)

    def snapshot(self, state):
        if (
            not self.valid
            or (self.since and state not in LIVE)
            or (not self.since and state == "running")
            or (not self.first and state in ("completed", "blocked", "interrupted"))
        ):
            return None
        # Stable between journal events, so the panel can keep using its ETag.
        return dict(
            ms=round(self.seconds * 1000),
            since=self.since.isoformat(timespec="milliseconds") if self.since else None,
        )


def _role_stats(entry):
    """Only publish totals when the relevant receipts are complete, including known zeroes."""
    requests = entry["requests"]
    timed = entry["timed"] == requests
    counted = entry["metered"] == requests and not entry["compacted"]
    credits = None
    if counted and entry["astra"] and not entry["partial"]:
        credits = token_metrics(*(entry[k] for k in _COUNTERS), [_ASTRA])["standard_credits"]
    priced = counted and entry["api"] and not entry["unpriced"]
    return dict(
        requests=requests,
        model_ms=entry["model_ms"] if timed else None,
        tokens=entry["tokens"] if counted else None,
        standard_credits=credits,
        api_cents=entry["api_cents"] if priced else None,
        partial=not timed or not counted or bool(entry["unpriced"] or entry["partial"]),
    )


def model_stats(conn, state, slots):
    """Reconstruct both elapsed time and cumulative slot time in a single pass."""
    efforts, modes = Counter(), Counter()
    alternatives = 0
    model_cost = Counter()
    routes, roles = {}, {}
    peak, active, times, interrupted = 0, set(), [], set()
    requests = unknown = 0
    clock = RunClock()
    setup = prepared = None
    busy_ms = accepted = slot_adjustment = 0
    models, threads, metered, totals = set(), set(), set(), {}
    local_denials, started_turns = set(), {}
    incomplete = False
    current, finished, groups, misses = {}, {}, {}, []
    generation = 0
    for e in conn.execute("""SELECT id,time,kind,agent,data FROM events WHERE kind IN
            ('setup','prepared','start','model_request','chat_request','model_result','turn_interrupted','state',
             'accepted','thread_resumed','turn_started','token_usage','request_rejected',
             'context_compacted','concurrency_changed') ORDER BY id"""):
        if e["kind"] in ("setup", "prepared"):
            if e["kind"] == "setup" and setup is None:
                setup = datetime.fromisoformat(e["time"].replace("Z", "+00:00"))
            elif e["kind"] == "prepared" and setup:
                prepared = datetime.fromisoformat(e["time"].replace("Z", "+00:00"))
        elif e["kind"] == "start":
            generation += 1
            current.clear()
            clock.observe(e)
            unknown += len(active)
            active.clear()
            interrupted.clear()
        elif e["kind"] == "state":
            clock.observe(e)
        elif e["kind"] == "concurrency_changed":
            # The config holds the final limit. Correct only the active seconds
            # preceding each change, including changes made during a pause.
            change = json.loads(e["data"])
            stamp = datetime.fromisoformat(e["time"].replace("Z", "+00:00"))
            elapsed = clock.at(stamp)
            slot_adjustment += elapsed * (change.get("previous", change["max_agents"]) - change["max_agents"])
        elif e["kind"] == "accepted":
            accepted += 1
        elif e["kind"] == "context_compacted":
            if not json.loads(e["data"]).get("local", False):
                incomplete = True
                if call := current.get(e["agent"]):
                    call["stats"]["compacted"] = True
        elif e["kind"] == "thread_resumed":
            if e["agent"] in current:
                current[e["agent"]]["resumed"] = True
        elif e["kind"] in ("turn_started", "token_usage"):
            usage = json.loads(e["data"])
            thread = usage.get("thread_id")
            if thread:
                threads.add(thread)
            if e["kind"] == "turn_started" and thread and e["agent"] in current:
                call = current[e["agent"]]
                if usage.get("turn_id"):
                    started_turns[call["event"]] = (thread, usage["turn_id"])
                call.update(
                    thread=thread,
                    template=usage.get("template"),
                    turn=usage.get("turn_id"),
                    base=totals.get(thread),
                )
            if e["kind"] == "token_usage" and thread:
                if usage.get("turn_id"):
                    metered.add((thread, usage["turn_id"]))
                if usage["total"] > totals.get(thread, {}).get("total", -1):
                    previous = totals.get(thread)
                    totals[thread] = usage
                    call = current.get(e["agent"])
                    if not call:
                        continue
                    model, stats = call["model"], call["stats"]
                    # The thread is cumulative, but the API charge belongs to this increment only.
                    stats["tokens"] += usage["total"] - (previous or {}).get("total", 0)
                    call["metered"] = True
                    entry = routes.get(model)
                    if connections.is_api(model):
                        if usage.get("api_cents") is None:
                            stats["unpriced"] = True
                        else:
                            stats["api_cents"] += usage["api_cents"]
                            if entry:
                                entry["api_cents"] += usage["api_cents"]
                    for bucket in (entry, stats if model == _ASTRA else None):
                        if bucket is None:
                            continue
                        for field in _COUNTERS:
                            if field not in usage or previous and field not in previous:
                                bucket["partial"] = True
                            else:
                                bucket[field] += usage[field] - (previous or {}).get(field, 0)
        elif e["kind"] == "request_rejected":
            call = current.get(e["agent"])
            if call and budget.local_denial(json.loads(e["data"])):
                # Count the failed attempt, but its zero usage is known. A lease
                # revoked after turn_started must not reset an existing thread.
                local_denials.add(call["event"])
                call["metered"] = True
                if thread := call.pop("thread", None):
                    totals.setdefault(thread, dict(total=0, **dict.fromkeys(_COUNTERS, 0)))
        elif e["kind"] == "turn_interrupted":
            interrupted.add(e["agent"])
        elif e["kind"] == "model_result":
            active.discard(e["agent"])
            times.append(dict(json.loads(e["data"]), interrupted=e["agent"] in interrupted))
            call = current.pop(e["agent"], None)
            duration = times[-1].get("duration_ms")
            if call:
                stats = call["stats"]
                stats["metered"] += int(call.get("metered", False))
                if duration is not None:
                    stats["model_ms"] += duration
                    stats["timed"] += 1
            if call and call.get("thread"):
                thread = call["thread"]
                previous = finished.pop(thread, None)
                if times[-1]["success"] and not times[-1]["interrupted"]:
                    call["end"] = datetime.fromisoformat(e["time"].replace("Z", "+00:00"))
                    _record_continuation(call, previous, totals.get(thread), groups, misses)
                    finished[thread] = call
            if clock.since is not None:
                busy_ms += duration or 0
            interrupted.discard(e["agent"])
        else:
            requests += 1
            unknown += int(e["agent"] in active)
            active.add(e["agent"])
            peak = max(peak, len(active))
            request = json.loads(e["data"])
            modes[request.get("mode", "legacy")] += 1
            alternatives += int(bool(request.get("alternative_job")))
            name = e["agent"] or ""
            role = request.get("role")
            if role not in _ROLES:
                role = "prover" if name.startswith("worker-") else name.partition(":")[0]
                if role not in _ROLES:
                    role = "unknown"
            model = request.get("model")
            stats = roles.setdefault(role, Counter())
            stats["requests"] += 1
            stats["api"] += int(connections.is_api(model))
            stats["astra"] += int(model == _ASTRA)
            current[e["agent"]] = dict(
                stats=stats,
                event=e["id"],
                model=model,
                effort=request.get("effort"),
                generation=generation,
                start=datetime.fromisoformat(e["time"].replace("Z", "+00:00")),
            )
            models.add(model)
            if model and e["kind"] == "model_request":
                routes.setdefault(model, Counter())["requests"] += 1
            for field in ("queue_ms", "prompt_chars"):
                if request.get(field) is not None:
                    model_cost[field] += request[field]
            effort = request.get("effort")
            if effort:
                efforts[effort] += 1
    pending = len(active) if state in LIVE else 0
    unknown += len(active) - pending
    metrics = dict(
        threads=len(threads),
        accepted=accepted,
        zero_cache_repeats=misses,
        large_continuations=groups,
        calls_by_mode=dict(modes),
        alternative_calls=alternatives,
    )
    first = clock.first
    if setup and prepared and setup <= prepared and (not first or prepared <= first):
        metrics["setup_s"] = round((prepared - setup).total_seconds(), 3)
        first = setup
    last = datetime.now(timezone.utc) if clock.since else clock.last
    if conn.execute("SELECT (SELECT count(*) FROM events) != (SELECT max(id) FROM events)").fetchone()[0]:
        clock.valid = False
    if first and last and clock.snapshot(state) and last >= (clock.since or first):
        running_s = clock.at(last)
        slot_seconds = slots * running_s + slot_adjustment
        metrics.update(
            active_s=round(running_s, 3),
            elapsed_s=round((last - first).total_seconds(), 3),
            occupancy_pct=round(busy_ms / (10 * slot_seconds), 2) if slot_seconds > 0 else None,
            accepted_per_hour=round(accepted * 3600 / running_s, 2) if running_s else 0,
        )
    if roles:
        metrics["by_role"] = {role: _role_stats(entry) for role, entry in roles.items()}
    if any(model.startswith("api:") for model in routes):
        metrics["by_model"] = {}
        for model, entry in routes.items():
            result = dict(requests=entry["requests"])
            if not entry["partial"] and entry["input_tokens"] > 0:
                result.update(token_metrics(*(entry[k] for k in _COUNTERS), [model]))
            if "api_cents" in entry:
                result["api_cents"] = entry["api_cents"]
            metrics["by_model"][model] = result
    if (totals or local_denials) and all(k in entry for entry in totals.values() for k in _COUNTERS):
        metrics["usage"] = token_metrics(
            *(sum(entry[k] for entry in totals.values()) for k in _COUNTERS), models
        )
        metrics["usage"]["partial"] = (
            incomplete
            or not clock.valid
            or len(metered) + len(local_denials) != requests
            or len(totals) != len(threads)
        )
    return dict(
        efforts=efforts,
        model_cost=model_cost,
        performance=metrics,
        calls=requests,
        blocked_calls=len(local_denials),
        # A local denial has known zero usage. No receipt for a started
        # turn is a separate issue. Never estimate missing tokens.
        missing_usage_calls=(
            sum(turn not in metered for key, turn in started_turns.items() if key not in local_denials)
            if state not in LIVE and len(started_turns.keys() | local_denials) == requests
            else None
        ),
        unknown_calls=unknown,
        pending_calls=pending,
        failed_calls=sum(not c["success"] and not c["interrupted"] for c in times),
        interrupted_calls=sum(c["interrupted"] for c in times),
        peak_agents=peak,
        model_ms=sum(c.get("duration_ms") or 0 for c in times),
        max_agents=slots,
    )


def review(db):
    row = db.info()
    work = db.rows("SELECT id,agent,goal,workspace,state,detail FROM jobs ORDER BY id")
    stats = Counter(job["state"] for job in work)
    with db.connect() as conn:
        calls = model_stats(conn, row["state"], row["config"]["max_agents"])
    conditions = [
        dict(
            event=e["id"],
            kind=e["kind"],
            **{k: v for k, v in json.loads(e["data"]).items() if k in ("goal", "job", "premises", "detail")},
        )
        for e in db.rows("""SELECT id,kind,data FROM events WHERE kind IN
                           ('conditional','condition_closed','invalidated','refuted','replanned') ORDER BY id""")
    ]
    batches = [
        dict(event=e["id"], **json.loads(e["data"]))
        for e in db.rows("SELECT id,data FROM events WHERE kind='checkpoint_verified' ORDER BY id")
    ]
    published = [b for b in batches if b["outcome"] == "success"]
    routing = [
        dict(
            event=e["id"],
            kind=e["kind"],
            **{
                k: v
                for k, v in json.loads(e["data"]).items()
                if k
                in (
                    "goal",
                    "goals",
                    "mode",
                    "previous",
                    "to",
                    "reason",
                    "preserved",
                    "ok",
                    "failed",
                    "duration_ms",
                    "definitions",
                    "limit",
                    "early_parent",
                    "restored",
                    "job",
                    "proposed_by",
                    "obstacle",
                    "recommendation",
                    "completed",
                    "remaining",
                    "outcome",
                )
            },
        )
        for e in db.rows("""SELECT id,kind,data FROM events WHERE kind IN
                           ('proof_batch','batch_checked','proof_handoff','direct_trial','proposal','checked_handoff','replanned',
                            'mode_changed','alternative_ready','alternative_skipped','alternative_checked',
                            'trial_extended','progress_report')
                           OR (kind='delivered' AND json_extract(data,'$.proposed_by') IS NOT NULL
                               AND json_extract(data,'$.source') IS NULL)
                           OR (kind='rejected' AND json_extract(data,'$.outcome') IS NOT NULL)
                           OR (kind IN ('task_ready','assigned') AND json_extract(data,'$.early_parent') IS NOT NULL)
                           OR (kind='route' AND (json_array_length(data,'$.restored')>0
                               OR json_array_length(data,'$.previous')>0)) ORDER BY id""")
    ]
    selected = {e["job"] for e in routing if e["kind"] == "delivered"}
    calls["performance"].update(
        alternative_selected=len(selected),
        alternative_accepted=sum(j["id"] in selected and j["state"] == "accepted" for j in work),
    )
    checkpoints = dict(
        attempts=len(batches),
        published=len(published),
        goals=sum(len(b["goals"]) for b in published),
        parameterized=sum(len(b["cores"]) for b in published),
        duration_ms=sum(b["duration_ms"] for b in batches),
        outcomes=Counter(b.get("error_type") or b["outcome"] for b in batches),
        batches=batches,
    )
    source = db.project / row["config"]["plan"]
    goals = json.loads(source.read_text(encoding="utf-8"))["goals"]
    targets = json.loads((db.project / META).read_text(encoding="utf-8"))["targets"]
    scope, todo = set(), [row["goal"]]
    while todo:
        goal = todo.pop()
        if goal not in scope:
            todo.extend(goals.get(goal, {}).get("children", []))
            scope.add(goal)
    declared = {
        json.loads(e["data"])["goal"]
        for e in db.rows("SELECT data FROM events WHERE kind IN ('declare','declare_bundle')")
    }
    fixed = set(row["config"].get("fixed", set(targets) - declared))
    declarations = {
        key: dict(
            fixed=key in fixed,
            workspace=t["workspace"],
            file=t["file"],
            decl=t["decl"],
            header=t["header"],
            modules=t.get("modules", []),
        )
        for key, t in targets.items()
        if key in scope
    }
    invalid = [
        json.loads(e["data"])["reason"]
        for e in db.rows("SELECT data FROM events WHERE kind='invalid_action' ORDER BY id")
    ]
    automatic = db.rows("SELECT count(*) AS n FROM events WHERE kind='model_request'")[0]["n"]
    for job in work:
        item = goals.get(job["goal"], {})
        job["source"] = item.get("source")
        job["parents"] = [k for k, g in goals.items() if job["goal"] in g.get("children", [])]
        job["inputs"] = item.get("children", [])
        job["proof"] = item.get("proof")
    integrations = [
        json.loads(r["data"]) for r in db.rows("SELECT data FROM events WHERE kind='integrated' ORDER BY id")
    ]
    conflicts = [
        json.loads(r["data"])
        for r in db.rows("SELECT data FROM events WHERE kind='conflict_resolved' ORDER BY id")
    ]
    builds = [
        json.loads(b["data"])
        for b in db.rows("SELECT data FROM events WHERE kind='background_built' ORDER BY id")
    ]
    managers, issues = management_log(db)
    route_review = []
    receipt = delivery(db, route_review=route_review)
    usage, requested = _usage(db)
    return dict(
        id=row["id"],
        state=row["state"],
        detail=row["detail"],
        goal=row["goal"],
        strategy=row["config"].get("strategy", "hierarchical"),
        proof_routing=routing,
        mode=effective_mode(row["config"].get("mode"), row["state"]),
        managers=managers,
        issues=issues,
        budget=budget_snapshot(db),
        background_builds=builds,
        checkpoints=checkpoints,
        integrations=integrations,
        conflicts=conflicts,
        conditions=conditions,
        delivery=receipt,
        route_review=route_review,
        statement=goals[row["goal"]]["statement"],
        source=row["source"],
        project=str(db.project),
        progress=row["progress"],
        counts=stats,
        agents=db.agents(),
        decisions=db.decisions(),
        jobs=work,
        declarations=declarations,
        invalid_actions=invalid,
        automatic_calls=automatic,
        tool_usage=usage,
        requested_tools=requested,
        **calls,
    )


def markdown(result):
    lines = [
        f"# {result['goal']}",
        "",
        f"运行编号 `{result['id']}`",
        "",
        result["statement"],
        "",
        f"- 运行状态 {result['state']}　{result['detail']}",
        f"- 独立工程 `{result['project']}`",
        f"- 模型并发峰值 {result['peak_agents']} / {result['max_agents']}，"
        f"模型调用 {result['calls']} 次，中断 {result['interrupted_calls']} 次，失败 {result['failed_calls']} 次，"
        f"累计 {result['model_ms'] / 1000:.1f} 秒（包含并行时间）",
        "",
    ]
    if result.get("unknown_calls") or result.get("pending_calls"):
        lines.append(
            f"- 进行中 {result['pending_calls']} 次，结果未知 {result['unknown_calls']} 次。"
            "已登记的自动请求仍占用预算，不能据此判断实际扣费。"
        )
    if result.get("efforts"):
        lines.extend(["- 推理强度 " + "、".join(f"{k} × {n}" for k, n in result["efforts"].items()), ""])
    if result.get("strategy"):
        routing = result["proof_routing"]
        groups = [e for e in routing if e["kind"] == "proof_batch"]
        changes = [e for e in routing if e["kind"] == "proof_handoff"]
        checks = [e for e in routing if e["kind"] == "batch_checked"]
        lines.append(f"- 证明策略 `{result['strategy']}`")
        for e in routing:
            if e["kind"] == "direct_trial":
                lines.append(f"- 题面直证 `{e['goal']}`，给定定义 {len(e['definitions'])} 项")
        counts = Counter(e["kind"] for e in routing)
        perf = result.get("performance", {})
        if result.get("mode"):
            lines.append(f"- 当前模式 `{result['mode']}`，切换 {counts['mode_changed']} 次")
        if perf.get("calls_by_mode"):
            lines.append("- 各模式请求 " + "、".join(f"{k} × {n}" for k, n in perf["calls_by_mode"].items()))
        if perf.get("alternative_calls"):
            lines.append(
                f"- 备选路线 {perf['alternative_calls']} 次请求，{perf['alternative_selected']} 项送验，"
                f"{perf['alternative_accepted']} 项通过"
            )
        lines.append(
            f"- 提前放行 {sum('early_parent' in e for e in routing)} 项，"
            f"单项上报 {counts['proposal']} 次，路线调整 {counts['route'] + counts['replanned']} 次，"
            f"复挂 {sum(len(e.get('restored', ())) for e in routing)} 项，"
            f"自动送验 {counts['checked_handoff']} 次"
        )
        if groups:
            lines.append(f"- 整组启动 {len(groups)} 次，联合试编译 {len(checks)} 次，交接 {len(changes)} 次")
        for item in changes:
            lines.append(
                f"  - {item['previous']} → {item['to']}\n    - 交接原因 {item['reason']}\n    - "
                f"移交 {len(item['goals'])} 项，保留送验 {len(item['preserved'])} 项"
            )
        lines.append("")
    metrics = result.get("performance", {})
    if "active_s" in metrics:
        lines.extend(
            [
                f"- 活跃运行 {metrics['active_s']:.1f} 秒，跨度 {metrics['elapsed_s']:.1f} 秒，"
                f"模型槽位占用 {metrics['occupancy_pct']:.1f}%，通过 {metrics['accepted']} 项",
                "",
            ]
        )
    for entry in metrics.get("zero_cache_repeats", ()):
        cost = entry["standard_credits"]
        suffix = f"，{cost:.2f} 标准积分" if cost is not None else ""
        scope = {"restart": "重启后续接", "resumed": "会话重连", "continuous": "连续会话"}.get(
            entry.get("connection"), "续接会话"
        )
        gap = f"，间隔 {entry['gap_s']:g} 秒" if "gap_s" in entry else ""
        lines.append(
            f"- {scope}零命中（请求 #{entry['event']}）\n  - 输入 {entry['uncached_input']:,}{gap}{suffix}"
        )
    usage = metrics.get("usage")
    if usage:
        label = "已记录用量（部分）" if usage["partial"] else "已记录用量"
        hit, credits = usage["cache_hit_pct"], usage["standard_credits"]
        text = (
            f"- {label}　未缓存输入 {usage['uncached_input']:,}、缓存输入 {usage['cached_input']:,}、"
            f"输出 {usage['output']:,}"
        )
        if hit is not None:
            text += f"，输入命中率 {hit:.1f}%"
        if credits is not None:
            text += f"，估算 {credits:,.2f} 标准积分（仅供对比）"
        lines.extend([text, ""])
    for model, entry in metrics.get("by_model", {}).items():
        cost = entry.get("standard_credits")
        suffix = f"，{cost:.3f} 标准积分" if cost is not None else ""
        if "api_cents" in entry:
            suffix += f"，API 预估 ¥{entry['api_cents'] / 100:.5f}"
        label = model.split(":", 2)[-1] if model.startswith("api:") else model
        lines.append(f"- **{label}**　{entry['requests']} 次自动请求{suffix}")
    for role, entry in metrics.get("by_role", {}).items():
        duration, tokens = entry["model_ms"], entry["tokens"]
        parts = [
            role.title() if role != "unknown" else "角色未记录",
            f"{entry['requests']} 次请求",
            f"模型累计 {duration / 1000:.2f} 秒" if duration is not None else "耗时未记全",
            f"{tokens:,} Token" if tokens is not None else "Token 未记全",
        ]
        if entry["standard_credits"] is not None:
            parts.append(f"{entry['standard_credits']:.3f} 标准积分")
        if entry["api_cents"] is not None:
            parts.append(f"API 预估 ¥{entry['api_cents'] / 100:.5f}")
        lines.append(f"- **{parts[0]}**　{parts[1]}\n  - " + "，".join(parts[2:]))
    cost = result.get("model_cost", {})
    if cost:
        lines.extend(
            [
                f"- 已记录的模型排队累计 {cost.get('queue_ms', 0) / 1000:.2f} 秒，"
                f"请求正文合计 {cost.get('prompt_chars', 0):,} 字符（不含历史与输出格式）",
                "",
            ]
        )
    if result.get("budget"):
        if lines[-1]:
            lines.append("")
        lines.extend(["## 运行预算", ""])
        lines.extend("- " + line for line in budget_lines(result["budget"]))
        lines.append("")
    if result.get("requested_tools"):
        lines.extend(
            [
                "## 模型主动调用的工具",
                "",
                "累计时长包含并行工作。返回大小按工具原始 JSON 统计。",
                "",
                "| 工具 | 次数 | 项目等待 ms | Lean 等待 ms | 加载与授权 ms | 执行 ms | 返回字节 |",
                "|---|---:|---:|---:|---:|---:|---:|",
            ]
        )
        for name, data in result["requested_tools"].items():
            wait = data.get("outer_wait_ms", 0) + data.get("queue_ms", 0)
            prepare = data.get("auth_ms", 0) + data.get("load_ms", 0)
            lean = data.get("lean_wait_ms", 0)
            work = max(0, data.get("execute_ms", 0) - lean)
            lines.append(
                f"| `{name}` | {data['calls']} | {wait} | {lean} | {prepare} | "
                f"{work} | {data.get('result_bytes', 0):,} |"
            )
        lines.append("")
    if result.get("background_builds"):
        builds = result["background_builds"]
        hits = sum(b["cache"] == "hit" for b in builds)
        elapsed = sum(b["duration_ms"] for b in builds) / 1000
        lines.extend([f"- Lean 背景构建 {len(builds)} 次，缓存命中 {hits} 次，累计 {elapsed:.1f} 秒", ""])
    if result.get("managers"):
        lines.extend(["## 分层协作", ""])
        for item in result["managers"].values():
            lines.append(f"- **M{item['level']}**　{item['goal']}（v{item['version']}）　{item['status']}")
        for issue in result["issues"]:
            lines.append(f"- {issue['source']} → {issue['goal']}\n  - {issue['detail']}")
        lines.append("")
    stats = result.get("checkpoints", {})
    if stats.get("attempts"):
        lines.extend(
            [
                "## 阶段核验",
                "",
                f"- 共 {stats['attempts']} 批，成功发布 {stats['published']} 批，"
                f"累计 {stats['duration_ms'] / 1000:.1f} 秒。",
                f"- 正式通过 {stats['goals']} 项，其中 {stats['parameterized']} 项使用参数化证明。",
                "",
            ]
        )
    if result.get("conditions"):
        titles = dict(
            conditional="条件核验通过",
            condition_closed="逻辑闭合",
            invalidated="条件失效",
            refuted="已反驳",
            replanned="重新规划",
        )
        lines.extend(["## 条件核验和路线变化", ""])
        for event in result["conditions"]:
            note = "、".join(event.get("premises", [])) or event.get("detail", "")
            lines.append(
                f"- **{titles[event['kind']]}**　#{event['event']} {event['goal']}"
                + (f"\n  - {note}" if note else "")
            )
        lines.append("")
    if result.get("delivery"):
        lines.extend(["## 委托与交付", "", delivery_markdown(result["delivery"], heading=False), ""])
    if result.get("conflicts"):
        lines.extend(["## 声明冲突裁决", ""])
        for conflict in result["conflicts"]:
            lines.append(f"- **Manager**　{conflict['text']}")
        lines.append("")
    if result.get("tool_usage"):
        lines.extend(["## 角色与工具", ""])
        for item in result["tool_usage"]:
            tasks = "、".join(item["tasks"]) or "本轮"
            lines.append(
                f"- **{item['actor']}**（{item['actor_type']} / {item['role']}）\n  - 任务 {tasks}\n  - "
                f"调用 {item['calls']}，拒绝 {item['denied']}，失败 {item['failed']}"
            )
            if item["hot_checks"]:
                lines.append(f"  - Lean 草稿查询 {item['hot_checks']} 次，复用 {item['reused']} 次")
        lines.append("")
    if result["declarations"]:
        lines.extend(["## 本轮声明", ""])
        for key, decl in result["declarations"].items():
            mode = "预设" if decl["fixed"] else "本轮拟定"
            lines.append(f"- **{key}**　{mode} `{decl['decl']}`\n  - `{decl['workspace']}/{decl['file']}`")
            if not decl["fixed"]:
                lines.extend(["", "```lean", decl["header"].removesuffix(" := by"), "```", ""])
            for module in decl.get("modules", []):
                lines.extend([module["file"], "", "```lean", module["header"], "```", ""])
        lines.extend(["", "核验范围以列出的 Lean 声明为准。自然语言陈述与原文覆盖度另行判断。", ""])
    if result.get("integrations"):
        lines.extend(["## 成果集成", ""])
        for row in result["integrations"]:
            assignment = "　派工 " + row["assigned_by"] if row.get("assigned_by") else ""
            lines.append(
                f"- **{row['task']}**{assignment}\n"
                f"  - 作者 {row['author']}，提交 {row['submitter']}\n"
                f"  - 写入 {row['actor']}，核验 {row['verifier']}\n"
                f"  - 候选 `{row['candidate'][:12]}`（{len(row['files'])} 个文件）"
            )
        lines.append("")
    lines.extend(["## 交接与验收", ""])
    for job in result["jobs"]:
        lines.append(f"- {job['id']}. {job['agent']} → {job['goal']}（{job['state']}）")
        if job["source"]:
            lines.append(f"  - 原文 {job['source']}")
        if job["state"] == "accepted":
            lines.append(f"  - 绑定 `{job['proof']}`")
            if job["inputs"]:
                lines.append("  - 已核对调用 " + "、".join(job["inputs"]))
            if job["parents"]:
                lines.append("  - 回到 " + "、".join(job["parents"]))
        if job["detail"]:
            lines.append("  - " + job["detail"].replace("\n", "\n    "))
    if not result["jobs"]:
        lines.append("尚无候选交接。")
    if result["decisions"]:
        lines.extend(["", "## 决策", ""])
        for item in result["decisions"]:
            lines.append(f"- D-{item['id']:03d} {item['state']}　{item['question']} {item['note'] or ''}")
    if result.get("route_review"):
        from .route_review import render

        lines.extend(render(result["route_review"]))
    if result["invalid_actions"] or result["failed_calls"]:
        lines.extend(["", "## 调度诊断", ""])
        for reason in result["invalid_actions"]:
            lines.append(f"- 拒绝的计划动作　{reason}")
        if result["failed_calls"]:
            lines.append(f"- 模型调用未成功 {result['failed_calls']} 次，详情见本轮 logs")
    lines.extend(["", "## 下一步", ""])
    if result["state"] == "completed" and not result["delivery"]["accepted"]:
        lines.append("上次验收后证据或委托发生变化，当前结果需重新核验。")
    elif result["state"] == "completed":
        lines.append("所选目标已闭合。本次只对本轮选定范围作结论。")
    elif result["state"] in ("blocked", "paused") and result["delivery"]["all_answered"]:
        lines.append("每项均已判定。原命题中有反驳证据，不能报告原目标全部证成。")
    else:
        for kind in ("ready", "blocked"):
            for entry in result["progress"].get(kind, []):
                lines.append(f"- **{entry['id']}**　{entry['action']} {entry.get('reason', '')}")
        if result["state"] == "waiting":
            lines.append("处理待确认决策后恢复。")
    return "\n".join(lines) + "\n"


def delivery_markdown(data, *, heading=True):
    scope = data.get("scope")
    lines = ["# Tenon 交付", "", f"运行编号 `{data['id']}`", ""] if heading else []
    if scope:
        lines.extend(
            [
                scope["request"],
                "",
                f"- 受托人 {scope['owner']}",
                f"- 工作主代理 {scope.get('manager', 'Manager')}",
                "",
                "**允许的假设**　" + scope["assumptions"],
                "",
            ]
        )
    verdict = "原目标整体验收通过" if data["accepted"] else "原目标整体验收未通过"
    if data.get("all_answered") and data.get("counts", {}).get("refuted"):
        verdict = "已完成判定，原命题有证伪结果"
    lines += [
        f"**{verdict}**　共 {len(data['items'])} 项。",
        "验收依据为本轮计划、Lean 声明和实际引用。原文覆盖与语义对应需另行判断。",
        "",
    ]
    if data.get("reuse_error"):
        lines.extend(["**复用要求未满足**　" + data["reuse_error"], ""])
    for use in data.get("reuse", []):
        how = {"direct": "直接调用", "indirect": "间接调用", "unused": "未调用"}[use["usage"]]
        lines.append(f"- `{use['decl']}`　{how}")
    if data.get("reuse"):
        lines.append("")
    labels = {"proved": "已证明", "refuted": "已证伪", "blocked": "受阻中", "pending": "待处理"}
    from .graph import paper_id

    for entry in data["items"]:
        tag = paper_id(entry)
        lines.append(f"- **{labels[entry['status']]}**　{tag + ' ' if tag else ''}{entry['statement']}")
        lines.append(f"  - {entry['goal']}　{entry.get('source', '')}")
        e = entry["evidence"]
        if e:
            lines.append(f"  - `{e['proof']}`　`{e['decl']}`　`{e['file']}`")
            if e["calls"] or e["imports"]:
                lines.append("  - 实际调用 " + "、".join(e["calls"] + e["imports"]))
            for dep in e.get("dependencies", []):
                lines.append(f"  - 依赖 `{dep['node']}`　`{dep['decl']}`　`{dep['file']}`")
        if entry.get("reason"):
            lines.append("  - " + entry["reason"].replace("\n", "\n    "))
    if data.get("note"):
        lines += ["", "**Owner 说明**　" + data["note"]]
    if not data["items"]:
        lines.append("尚未登记用户委托清单。")
    lines += [
        "",
        f"独立工程 `{data['project']}`",
        "",
        "在安装 Tenon 的环境中复查本轮计划",
        "",
        "```sh",
        "tenon plan check " + shlex.quote(data["plan"]) + " --goal " + shlex.quote(data["goal"]),
        "```",
    ]
    return "\n".join(lines) + "\n"


def save_review(db, *, project_path=None, finish=False):
    result = review(db)
    data = result["delivery"]
    if project_path is not None:
        result["project"] = data["project"] = str(project_path)
        data["plan"] = str(project_path / db.info()["config"]["plan"])
    if data["scope"]:
        write(db.path / "scope.json", json.dumps(data["scope"], ensure_ascii=False, indent=2) + "\n")
    write(db.path / "delivery.json", json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    write(db.path / "delivery.md", delivery_markdown(data))
    body = markdown(result)
    write(db.path / "review.md", body)
    if finish:
        try:
            from .doctor import finish_run

            finish_run(db, result)
        except Exception as exc:
            # A local reporting failure must never alter a verification result.
            import sys

            print(
                f"Doctor 本机报告写入失败 ({type(exc).__name__})，可用 doctor --evaluate 重试",
                file=sys.stderr,
            )
    return body
