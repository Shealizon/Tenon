"""Project-level stop policy. Read the journal once, only at a drained frontier."""

from datetime import datetime
import json
import re

MIN_WORK_MS = 60 * 60 * 1000
MIN_ATTEMPTS = 3
ADVANCES = ("accepted", "refuted", "conditional", "condition_closed", "interface_repaired")


def progress_fields(project, goal):
    """Tag an uninformative auxiliary result at emission, without judging its proof.

    An explicit truth constant provides no constraint for a caller. Do not
    guess equivalence from the natural language, tactics, or later plan edits.
    """
    if goal == project.goal:
        return {}
    target = project.targets.get(goal, {})
    if constant_truth(target.get("header")):
        return dict(progress_exclusion="constant_truth")
    return {}


def acceptance_fields(project, goal):
    """A checked auxiliary is local until a verified composition actually uses it."""
    from .scope import selected

    fields = progress_fields(project, goal)
    if fields or goal == project.goal:
        return fields
    plan = project.load_plan()
    if goal in {item["goal"] for item in selected(plan, project.goal)}:
        return {}
    # Plan._state checks real references before reporting a composition done.
    if plan.states.get(goal) == "done" and any(plan.inputs(goal)):
        return dict(progress_scope="composition")
    return dict(progress_scope="local")


def constant_truth(header):
    """Recognize only an explicit theorem result, not hypotheses or definitions."""
    from .declarations import ProofError, _DECL, _masked, _signature_parts

    if not isinstance(header, str):
        return False
    text = _masked(header).strip()
    command = _DECL.search(text)
    if (
        not command
        or not text.endswith(":= by")
        or not re.search(r"\b(theorem|lemma)\s+$", text[command.start() : command.start("name")])
    ):
        return False
    try:
        _, result = _signature_parts(text[command.end() : -len(":= by")].strip())
    except ProofError:
        return False
    literal = re.fullmatch(r"(?:\(\s*)*(?:_root_\.)?True(?:\s*\))*", result)
    return bool(literal and result.count("(") == result.count(")"))


def _elapsed(intervals):
    total = previous = 0
    for start, end in sorted(intervals):
        total += max(0, end - max(start, previous))
        previous = max(end, previous)
    return total


def review(rows, *, excluded=None):
    """Count successful Prover time attached to distinct checked failures.

    IDs determine order. Timestamps only measure intersection with a running
    interval. A restart cannot add the offline gap or replay a pending turn.
    Unknown/legacy outcomes supply no positive evidence of a stall.
    """
    seen, attempts, intervals, pending = set(), set(), [], {}
    phases = {"planning_ms": [], "prover_ms": [], "checking_ms": []}
    local = set()
    since = last = 0
    running = None
    for row in rows:
        kind, agent = row["kind"], row["agent"]
        data = json.loads(row["data"])
        at = datetime.fromisoformat(row["time"])
        if at.tzinfo is None or not isinstance(data, dict):
            raise ValueError("invalid event")
        end = round(at.timestamp() * 1000)
        if kind in ("state", "start"):
            pending.clear()
            running = end if data.get("state") == "running" else None
        elif kind == "commission" or kind in ADVANCES:
            if (
                kind in ("accepted", "conditional", "condition_closed")
                and (data.get("progress_exclusion") == "constant_truth" or data.get("progress_scope") == "local")
            ):
                if data.get("progress_scope") == "local":
                    local.add(data.get("goal"))
                continue
            key = (kind, data.get("goal"), tuple(sorted(data.get("premises") or ())))
            if kind != "commission" and (not key[1] or key in seen):
                continue
            if kind == "commission":
                seen.clear()
                pending.clear()
            seen.add(key)
            since, last = end, row["id"]
            attempts.clear()
            intervals.clear()
            local.clear()
            for times in phases.values():
                times.clear()
            for _, _, turns in pending.values():
                turns.clear()
        if running is None:
            continue
        # Diagnostic only. Parallel phases can overlap and never add to work_ms.
        if kind == "model_result" and data.get("success") is True:
            role = (agent or "").partition(":")[0]
            ms = data.get("duration_ms")
            if role in ("manager", "doctor", "prover") and type(ms) is int and ms > 0:
                phase = "prover_ms" if role == "prover" else "planning_ms"
                phases[phase].append((max(end - ms, running, since), end))
        elif kind == "tool_call" and data.get("tool") in ("lean.check", "verify.run"):
            ms = data.get("execute_ms")
            if type(ms) is int and ms > 0:
                phases["checking_ms"].append((max(end - ms, running, since), end))
        if not (agent or "").startswith("prover:"):
            continue
        elif kind == "assigned":
            pending[agent] = data.get("job"), end, []
        elif agent in pending:
            job, assigned, turns = pending[agent]
            if kind == "model_result" and data.get("success") is True:
                ms = data.get("duration_ms")
                if type(ms) is int and ms > 0:
                    start = max(end - ms, running, assigned, since)
                    if start < end:
                        turns.append((start, end))
            elif kind == "rejected" and data.get("job") == job:
                pending.pop(agent)
                candidate = data.get("checked_candidate")
                if (
                    candidate and turns and candidate not in attempts and not data.get("progress_exclusion")
                    and not (excluded and excluded(data))
                ):
                    intervals.extend(turns)
                    attempts.add(candidate)
    total = _elapsed(intervals)
    return dict(
        **{name: _elapsed(times) for name, times in phases.items()},
        local_goals=len(local),
        work_ms=total,
        attempts=len(attempts),
        since_event=last,
        minimum_ms=MIN_WORK_MS,
        minimum_attempts=MIN_ATTEMPTS,
        prolonged=total >= MIN_WORK_MS and len(attempts) >= MIN_ATTEMPTS,
    )


def _legacy_exclusion(db, project):
    """A current header alone cannot classify a historical attempt."""
    from .declarations import ProofError

    bases = {}

    def excluded(data):
        key = data.get("goal")
        if not key or not data.get("job"):
            return False
        if key not in bases:
            bases[key] = None
            if progress_fields(project, key):
                try:
                    bases[key] = project.attempted_base(key)
                except (KeyError, OSError, ValueError, ProofError):
                    return False
        return bool(bases[key] and db.rows(
            """SELECT 1 FROM jobs WHERE id=? AND goal=? AND agent=? AND state='rejected'
               AND json_extract(result,'$.base')=?""",
            (data["job"], key, "prover:" + key, bases[key]),
        ))

    return excluded


def assess(db, project=None):
    # Never read proof bodies, assignment text or model outputs into the policy.
    try:
        config = db.info()["config"]
        cut = config.get("progress_origin", {})
        floor = cut.get("event", 0) if cut.get("revision") == config.get("revision", 1) else 0
        rows = db.rows(
            """SELECT id,time,kind,agent,
            CASE WHEN NOT json_valid(data) THEN NULL
                 WHEN kind='model_result' THEN data
                 WHEN kind='tool_call' THEN json_object('tool',json_extract(data,'$.tool'),
                                                        'execute_ms',json_extract(data,'$.execute_ms'))
                 ELSE json_object('state',json_extract(data,'$.state'),
                                  'job',json_extract(data,'$.job'),
                                  'goal',json_extract(data,'$.goal'),
                                  'premises',json_extract(data,'$.premises'),
                                  'progress_exclusion',json_extract(data,'$.progress_exclusion'),
                                  'progress_scope',json_extract(data,'$.progress_scope'),
                                  'checked_candidate',json_extract(data,'$.checked_candidate'))
                 END AS data FROM events
            WHERE id>? AND (kind IN ('state','start','commission','assigned','model_result','rejected',
                'accepted','refuted','conditional','condition_closed','interface_repaired')
                OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('lean.check','verify.run')))
            ORDER BY id""",
            (floor,),
        )
        return review(rows, excluded=_legacy_exclusion(db, project) if project else None)
    except (ValueError, TypeError, AttributeError, OverflowError, OSError):
        return dict(prolonged=False, unavailable=True)
