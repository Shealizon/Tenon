"""Read-only response accounting. Only explicit request, turn and call IDs are joins."""

from collections import Counter, defaultdict
import json
import re

_USAGE = ("input_tokens", "cached_input_tokens", "output_tokens", "total")
_REQUESTS = ("model_request", "chat_request")
_TRIGGERS = {"initial", "continued", "correction", "retry", "retry_refresh", "context_refresh"}
_KINDS = (
    *_REQUESTS,
    "turn_started",
    "model_result",
    "token_usage",
    "tool_started",
    "tool_call",
    "model_retry",
    "request_rejected",
    "turn_interrupted",
    "turn_failed",
    "context_compacted",
)


def _number(x):
    return x if type(x) is int and x >= 0 else None


def _tag(x):
    return x if isinstance(x, str) and re.fullmatch(r"[\w./:-]{1,160}", x) else None


def _delta(data, previous):
    """A thread can report multiple cumulative samples for the same provider turn."""
    total = _number(data.get("total"))
    before = (previous or {}).get("total", 0)
    if total is None or total < before:
        return None
    increments = {}
    for key in _USAGE:
        new, old = _number(data.get(key)), _number(previous.get(key)) if previous else 0
        if new is not None and old is not None and new >= old:
            increments[key] = new - old
    if len(increments) != 4 or (
        increments["input_tokens"] + increments["output_tokens"] != increments["total"]
        or increments["cached_input_tokens"] > increments["input_tokens"]
    ):
        return {"total": total - before}
    increments["uncached_input"] = increments["input_tokens"] - increments["cached_input_tokens"]
    increments["uncached_tokens"] = increments["uncached_input"] + increments["output_tokens"]
    return increments


def _action(row):
    if row["outcome"] == "waiting":
        return "waiting"
    if row["outcome"] not in ("success", "unchanged"):
        return "failed"
    if row["outcome"] == "unchanged":
        return "unchanged"
    if row["tool"] == "proof.edit" or (row["tool"] or "").startswith("leanblock."):
        before = row["input_revision"]
        if before is not None and row["revision"] == before + 1:
            return "draft_changed"
    if row["ok"] is not None:
        return "check_passed" if row["ok"] else "check_failed"
    return "tool_returned"


def _tally(group, row):
    group.update(row["usage"])
    group["requests"] += 1
    group["responses"] += int(row["success"] is True)
    group["tools"] += len(row["receipts"])
    group["draft_changes"] += sum(r["action"] == "draft_changed" for r in row["receipts"])
    group["unknown_usage"] += int(not row["meter_events"])
    group["incomplete_usage"] += int("incomplete_counters" in row["flags"])


def _revision(row):
    revisions = {
        (r["task"], r["commission_revision"], r["input_revision"])
        for r in row["receipts"]
        if r["input_revision"] is not None
    }
    # A multi-edit answer is counted just once. Never smear tokens across drafts.
    if len(revisions) != 1:
        if revisions:
            row["flags"].append("multiple_input_revisions")
        return row["task"], None, None
    return revisions.pop()


def response_usage(conn):
    """No time-window joins. Keep unassignable counters and receipts in the totals."""
    requests, unique, seen_turns, tools = [], {}, {}, {}
    samples, usage, loose, counters = {}, Counter(), [], Counter()
    by_task, by_revision, by_trigger = (defaultdict(Counter) for _ in range(3))
    results, starts = Counter(), {}
    invalid = set()
    # Whitelist metadata in the returned projection. Never include raw model,
    # diagnostic, tool, draft, message or transport content.
    query = (
        "SELECT id,kind,agent,data FROM events WHERE kind IN ("
        + ",".join("?" for _ in _KINDS)
        + ") ORDER BY id"
    )
    events = []
    for event, kind, agent, raw in conn.execute(query, _KINDS):
        data = json.loads(raw)
        rid = _tag(data.get("model_request_id"))
        if kind in _REQUESTS:
            row = dict(
                event=event,
                agent=_tag(agent),
                task=_tag(data.get("task")),
                task_id=_tag(data.get("task_id")),
                request=rid,
                prior=_tag(data.get("previous_request_id")),
                attempt=_number(data.get("attempt")),
                kind=kind,
                trigger=data.get("trigger") if _tag(data.get("trigger")) in _TRIGGERS else "unknown",
                turns=[],
                meter_events=[],
                samples=[],
                receipts=[],
                usage=Counter(),
                flags=[],
                result=None,
                success=None,
            )
            requests.append(row)
            if not rid:
                row["flags"].append("legacy_no_request_id")
            elif rid in unique:
                if unique[rid]:
                    unique[rid]["flags"].append("duplicate_request")
                unique[rid] = None
                row["flags"].append("duplicate_request")
            else:
                unique[rid] = row
            continue
        if kind.startswith("tool_") and data.get("origin") != "model":
            continue
        pair = (_tag(data.get("thread_id")), _tag(data.get("turn_id")))
        if kind == "turn_started" and all(pair):
            seen_turns[pair] = (rid, event) if pair not in seen_turns else None
        # Stash bounded metadata only. Duplicate identifiers must invalidate
        # the first occurrence too, even if they are very far apart.
        item = {
            k: data[k]
            for k in (
                *_USAGE,
                "charged_tokens",
                "success",
                "tool",
                "call_id",
                "task_id",
                "outcome",
                "task",
                "revision",
                "input_revision",
                "ok",
                "last",
                "requested_revision",
                "commission_revision",
            )
            if k in data
        }
        events.append((event, kind, _tag(agent), rid, pair, item))
        if kind == "model_result":
            results[rid] += 1
        if kind in ("turn_interrupted", "turn_failed", "request_rejected"):
            invalid.add(rid)
        if kind in ("tool_call", "tool_started") and (call := _tag(item.get("call_id"))):
            index = tools if kind == "tool_call" else starts
            index[call] = (
                (rid, event, _tag(agent), _tag(item.get("task_id")), _tag(item.get("tool")))
                if call not in index
                else None
            )

    # A later cumulative sample can include a turn with no final meter. Preserve
    # the total but do not assign the entire jump to the following response.
    latest, pending = {}, Counter()
    for event, kind, agent, rid, pair, data in events:
        entry = unique.get(rid)
        scope = _tag(data.get("task_id"))
        if entry and (
            entry["event"] >= event or not agent or entry["agent"] != agent or entry["task_id"] != scope
        ):
            entry = None
        reason = "unlinked"
        if kind == "turn_started" and pair[0]:
            latest[pair[0]] = (rid, event)
            pending[pair[0]] += 1
        if kind == "token_usage":
            thread = pair[0]
            previous = samples.get(thread)
            delta = _delta(data, previous) if thread else None
            charged = _number(data.get("charged_tokens"))
            if charged is not None:
                usage["charged_tokens"] += charged
            if delta is None:
                loose.append(
                    dict(event=event, kind=kind, reason="invalid_or_decreasing_counter", charged=charged)
                )
                counters["invalid_meter"] += 1
                continue
            if not previous or data["total"] > previous["total"]:
                samples[thread] = data
            elif previous and all(data.get(k) == previous.get(k) for k in _USAGE) and not charged:
                counters["duplicate_meter"] += 1
                continue
            else:
                loose.append(dict(event=event, kind=kind, reason="inconsistent_duplicate", charged=charged))
                counters["invalid_meter"] += 1
                continue
            usage.update(delta)
            if "input_tokens" not in delta:
                counters["partial_meter"] += 1
            turn = seen_turns.get(pair)
            gap = pending[thread] > 1
            if turn and latest.get(thread) == turn:
                pending[thread] = 0
            if (
                not entry
                or not turn
                or latest.get(thread) != turn
                or turn[0] != rid
                or turn[1] >= event
                or turn[1] not in entry["turns"]
                or gap
            ):
                loose.append(
                    dict(
                        event=event,
                        kind=kind,
                        reason="meter_gap" if gap else "missing_or_ambiguous_turn",
                        usage=delta,
                        charged=charged,
                    )
                )
                counters["unlinked_tokens"] += delta["total"]
                continue
            entry["meter_events"].append(event)
            if "input_tokens" not in delta:
                entry["flags"].append("incomplete_counters")
            if charged is not None:
                delta["charged_tokens"] = charged
            last = _number(data.get("last"))
            if last is not None and last != delta["total"]:
                entry["flags"].append("combined_or_partial_sample")
            entry["samples"].append(dict(event=event, turn=turn[1], usage=delta, last=last))
            entry["usage"].update(delta)
            continue
        if not entry:
            loose.append(dict(event=event, kind=kind, reason=reason))
        elif kind == "turn_started":
            if not all(pair) or seen_turns.get(pair) != (rid, event):
                entry["flags"].append("missing_or_ambiguous_turn")
            else:
                entry["turns"].append(event)
        elif kind == "model_result":
            if (
                results[rid] != 1
                or type(data.get("success")) is not bool
                or (data["success"] and rid in invalid)
            ):
                entry["flags"].append("ambiguous_result")
                entry["success"] = None
                loose.append(dict(event=event, kind=kind, reason="ambiguous_result"))
            else:
                entry["result"], entry["success"] = event, data["success"]
        elif kind == "tool_started":
            call = _tag(data.get("call_id"))
            end = tools.get(call)
            if (
                not end
                or not starts.get(call)
                or end[0] != rid
                or end[1] <= event
                or end[2:] != (agent, scope, _tag(data.get("tool")))
            ):
                entry["flags"].append("missing_tool_receipt")
                loose.append(dict(event=event, kind=kind, reason="missing_tool_receipt"))
        elif kind == "tool_call":
            call = _tag(data.get("call_id"))
            tool = _tag(data.get("tool"))
            start = starts.get(call)
            if (
                not call
                or not tool
                or tools.get(call) != (rid, event, agent, scope, tool)
                or not entry["success"]
                or (
                    call in starts
                    and (
                        not start
                        or start[0] != rid
                        or start[2:] != (agent, scope, tool)
                        or not entry["result"] < start[1] < event
                    )
                )
            ):
                entry["flags"].append("ambiguous_receipt")
                loose.append(dict(event=event, kind=kind, reason="ambiguous_receipt"))
                continue
            row = dict(
                event=event,
                call=call,
                tool=tool,
                outcome=_tag(data.get("outcome")),
                task=_tag(data.get("task")) or entry["task"],
                commission_revision=_number(data.get("commission_revision")),
                requested_revision=_number(data.get("requested_revision")),
                revision=_number(data.get("revision")),
                input_revision=_number(data.get("input_revision")),
                ok=data.get("ok") if type(data.get("ok")) is bool else None,
            )
            row["action"] = _action(row)
            entry["receipts"].append(row)
        else:
            entry["flags"].append(kind)

    successors = Counter(row["prior"] for row in requests if row["prior"])
    for row in requests:
        prior = row.pop("prior")
        previous = unique.get(prior)
        if (
            previous
            and previous["result"]
            and previous["result"] < row["event"]
            and row["task_id"]
            and successors[prior] == 1
            and unique.get(row["request"]) is row
            and all(previous[k] == row[k] for k in ("agent", "task", "task_id"))
        ):
            row["previous_request"] = previous["event"]
            previous["next_request"] = row["event"]
            previous["next_trigger"] = row["trigger"]
            row["previous_actions"] = [r["action"] for r in previous["receipts"] if r["event"] < row["event"]]
        elif prior:
            row["flags"].append("unlinked_previous")
        if row["result"] is None:
            row["flags"].append("missing_result")
        if not row["meter_events"]:
            row["flags"].append("missing_usage")
        if not row["receipts"]:
            row["flags"].append("no_linked_tool")
        if len(row["turns"]) > 1:
            row["flags"].append("multiple_turns")
        _tally(by_task[row["task"] or row["task_id"] or "unknown"], row)
        _tally(by_revision[_revision(row)], row)
        _tally(by_trigger[row["trigger"]], row)
        row["flags"] = sorted(set(row["flags"]))
        counters.update(row["flags"])
    attributed = sum(row["usage"]["total"] for row in requests)
    reconciled = attributed + counters["unlinked_tokens"] == usage["total"] and not counters["invalid_meter"]
    return dict(
        requests=requests,
        by_task=dict(by_task),
        by_trigger=dict(by_trigger),
        by_revision=[
            dict(task=task, commission_revision=commission, input_revision=version, **group)
            for (task, commission, version), group in by_revision.items()
        ],
        usage=dict(usage),
        unmatched=loose,
        counts=dict(counters),
        linked_tokens=attributed,
        accounted=reconciled,
        complete=bool(
            reconciled
            and not loose
            and not any(
                counters[key]
                for key in (
                    "missing_usage",
                    "partial_meter",
                    "missing_result",
                    "missing_tool_receipt",
                    "multiple_turns",
                    "unlinked_previous",
                    "legacy_no_request_id",
                    "duplicate_request",
                    "combined_or_partial_sample",
                )
            )
        ),
    )
