"""Decide which authenticated waits can receive a bounded review or correction."""

from dataclasses import dataclass
import hashlib
import json
import re

from .blocked import _boundary, review_fingerprint, reviewable
from .state import encode


def _offer(db, project, plan, key, boundary, receipt):
    """Authorize a planning turn, never an attempt on a protected proof.

    Progress accounting is independent. Even an uninformative interface may
    need correction, but only a new, authenticated failure buys a turn.
    Only the *outcome* of a diagnosed retry is new. A changed reason, another
    identical failed submission, and a restart all leave the ticket spent.
    """
    fingerprint = review_fingerprint(project, plan, key)
    rows = db.rows(
        """SELECT id,kind,agent,
           CASE WHEN kind IN ('doctor_applied','issue_opened','invalid_action') THEN data
                WHEN kind IN ('assigned','rejected') THEN json_object(
                    'job',json_extract(data,'$.job'), 'outcome',json_extract(data,'$.outcome'),
                    'checked_candidate',json_extract(data,'$.checked_candidate'),
                    'detail',substr(json_extract(data,'$.detail'),-600))
                ELSE '{}' END AS data FROM events WHERE id>? AND id<?
           AND kind IN ('doctor_applied','issue_opened','invalid_action','assigned','rejected',
                        'route','interface_repaired','accepted','conditional','refuted','replanned')
           AND json_extract(data,'$.goal')=? ORDER BY id""",
        (boundary, receipt, key),
    )
    diagnosis = last = 0
    spent, jobs = set(), set()
    failure = None
    offers = 0
    for row in rows:
        seq, kind, actor = row["id"], row["kind"], row["agent"]
        data = json.loads(row["data"])
        if kind == "issue_opened":
            prior = data.get("recovery")
            if (
                actor == "system:scheduler"
                and data.get("reopened")
                and data.get("source") == key
                and isinstance(prior, dict)
                and prior.get("interface") == fingerprint
                and isinstance(prior.get("token"), str)
            ):
                spent.add(prior["token"])
                offers += 1
                last = seq
                failure = None
                jobs.clear()
        elif kind == "doctor_applied":
            diagnosis = 0
            jobs.clear()
            failure = None
            if (
                actor == "doctor:" + key
                and data.get("decision") == "replan"
                and data.get("idle")
                and data.get("interface", data.get("fingerprint")) == fingerprint
                and not data.get("watch")
                and not data.get("caller_review")
            ):
                diagnosis = seq
        elif kind in ("route", "interface_repaired", "accepted", "conditional", "refuted", "replanned"):
            if kind not in ("route", "replanned"):
                diagnosis = 0
            failure = None
            jobs.clear()
        elif diagnosis and kind == "invalid_action":
            if (
                actor == "manager:" + key
                and data.get("role") == "manager"
                and data.get("action")
                in ("route", "replan", "declare", "declare_bundle", "split", "declare_proof")
                and data.get("resource") == key
                and not data.get("owner")
                and data.get("reason")
            ):
                failure = seq, "proposal", data["reason"][:450]
        elif diagnosis and actor == "prover:" + key and data.get("job"):
            if kind == "assigned":
                jobs.add(data["job"])
            elif kind == "rejected" and data["job"] in jobs:
                jobs.remove(data["job"])
                candidate = data.get("checked_candidate")
                if data.get("outcome") in ("handoff", "interface"):
                    failure = seq, "handoff", (data.get("detail") or "")[-600:]
                elif (
                    data.get("outcome") == "failed"
                    and isinstance(candidate, str)
                    and re.fullmatch("[0-9a-f]{64}", candidate)
                ):
                    failure = seq, candidate, (data.get("detail") or "")[-600:]
    if not diagnosis or not failure:
        return None
    seq, token, reason = failure
    if seq <= last or token in spent:
        return None
    category = token if token in ("proposal", "handoff") else "candidate"
    ticket = dict(
        interface=fingerprint,
        receipt=receipt,
        diagnosis=diagnosis,
        failure=seq,
        category=category,
        token=token,
    )
    return offers, ticket, reason


def protected_scopes(db, project, fixed, excluded):
    excluded = set(excluded) | set(fixed) | {j["goal"] for j in db.conditions()}
    for key, target in project.targets.items():
        if target.get("refutes"):
            excluded.update((key, target["refutes"]))
    return excluded


def _composition_retry(db, project, plan, key, boundary, receipt, version):
    """A previous protocol refused all expanded goals. Permit a single
    fresh Manager decision only if that operation is now structurally legal.
    No historic text, inferred negative or automatic refutation is transferred.
    """
    from .blocked import _manager_call
    from .proof import ProofError, negative_target

    item, target = plan.goals[key], project.targets.get(key)
    if (
        not target or target.get("modules") or target.get("refutes") or item.get("proof")
        or item.get("kind") in ("definition", "group") or not item.get("children")
        or not item.get("blocked") or not plan.parents[key]
        or key + "-refutation" in plan.items or key + "-refutation" in project.targets
        or any(plan.states[p] != "done" for p in plan.premises(key))
        or any(plan.items[p].get("blocked") for p in plan.parents[key])
        or _external_hold(db, key, boundary)
    ):
        return None
    # Require the failed model call, its structured rejection and the latest
    # hold in one task. A later route / resume / edit supersedes the refusal.
    rows = db.rows(
        """SELECT id,kind,agent,data FROM events WHERE id>? AND id<=? AND
           ((kind='tool_call' AND json_extract(data,'$.task')=? AND (json_extract(data,'$.tool')='task.refute'
             OR (json_extract(data,'$.outcome')='success' AND json_extract(data,'$.tool')
                 IN ('task.block','task.resume','plan.replan','plan.route','plan.split'))))
            OR (kind IN ('interface_repaired','branch_reopened','assigned','route','replanned','invalid_action')
                AND json_extract(data,'$.goal')=?
                AND (kind!='invalid_action' OR json_extract(data,'$.action')='task.refute')))
            ORDER BY id DESC LIMIT 3""", (boundary, receipt, key, key),
    )
    if [r["kind"] for r in rows] != ["tool_call", "invalid_action", "tool_call"] or rows[0]["id"] != receipt:
        return None
    hold, rejection, failure = (json.loads(r["data"]) for r in rows)
    if (
        not _manager_call(db, project, rows[2]["agent"], key, failure, tool="task.refute")
        or failure.get("origin") != "model" or failure.get("channel") != "codex"
        or failure.get("error_type") != "ProofError" or failure.get("outcome") != "failed"
        or "refutation_policy" in failure or failure.get("call_id") == hold.get("call_id")
        or rows[1]["agent"] != "manager:" + key or rejection.get("role") != "manager"
        or rejection.get("resource") != key or rejection.get("owner")
        or hold.get("task_id") != "compose:" + key
        or any(d.get("task_id") != hold["task_id"] for d in (failure, rejection))
    ):
        return None
    fingerprint = review_fingerprint(project, plan, key)
    if db.rows(
        """SELECT 1 FROM events WHERE id>? AND kind='issue_opened' AND agent='system:scheduler'
           AND json_extract(data,'$.goal')=? AND json_extract(data,'$.recovery.token')='closed_premises'
           AND json_extract(data,'$.recovery.interface')=? LIMIT 1""", (boundary, key, fingerprint),
    ):
        return None
    stop = current_stop(db, key, boundary, fingerprint, version(key, plan, blocked=True, receipt=receipt),
                        caller=False)
    if not stop or stop <= receipt:
        return None
    try:
        negative_target(target)
    except ProofError:
        return None
    ticket = dict(interface=fingerprint, receipt=receipt, diagnosis=stop, failure=rows[2]["id"],
                  category="closed_premises", token="closed_premises")
    return 0, ticket, "已完成直接前提不再阻止本层申请独立检验。请核对原声明和实际接口，自主选择操作。"


def next_retry(db, project, plan, fixed, excluded, *, version=None):
    """Only current, reachable, scoped Manager receipts. Give other scopes a turn first."""
    from .scope import managed_scopes

    boundary = _boundary(db)
    scopes = managed_scopes(plan, project.goal)
    excluded = protected_scopes(db, project, fixed, excluded)
    receipts = {}
    best = None
    for key, parents, _ in reviewable(db, project, plan, fixed, changed_only=True, receipts=receipts):
        record = receipts[key]
        call = record.get("call")
        if (
            not call
            or call[3] != "codex"
            or key not in scopes
            or key in excluded
            or excluded.intersection(parents)
            or record["report"].get("obstacle") in ("resource", "tool")
        ):
            continue
        offer = _offer(db, project, plan, key, boundary, record["event"])
        if not offer and version and not parents and not excluded.intersection(plan.parents[key]):
            offer = _composition_retry(db, project, plan, key, boundary, record["event"], version)
        if offer and (best is None or offer[0] < best[0]):
            best = offer[0], key, parents, offer[1], offer[2]
    return best[1:] if best else None


def researchable(db, project, plan, key, parents, record, protected):
    """One independent interface audit after a scoped replan came back unresolved."""
    call = record.get("call")
    note = record["report"]
    if (
        not call or call[3] != "codex" or key not in project.targets
        or protected.intersection([key, *parents])
        or note.get("obstacle") not in ("math", "engineering")
        or note.get("recommendation") not in ("alternative", "replan", "split", "continue")
    ):
        return False
    prior = db.rows(
        """SELECT id,data FROM events WHERE id>? AND kind='doctor_applied' AND agent=?
           AND json_extract(data,'$.goal')=? ORDER BY id DESC LIMIT 1""",
        (_boundary(db), "doctor:" + key, key),
    )
    if not prior or prior[0]["id"] >= record["event"]:
        return False
    advice = json.loads(prior[0]["data"])
    return (
        advice.get("idle") is True and advice.get("decision") == "replan"
        and not advice.get("watch") and not advice.get("caller_review")
        and advice.get("fingerprint") == review_fingerprint(project, plan, key)
    )


def stopped_waits(db, project, plan, fixed, frozen, *, note):
    """Reconstruct only authenticated, fully accounted-for direct waits.

    The caller may have a conditional proof. It cannot produce a missing
    premise itself. An incomplete or inherited report cannot establish that
    *all* its producers are idle.
    """
    from .blocked import paired_waits
    from .scope import management_log

    boundary = _boundary(db)
    if not db.rows(
        """SELECT 1 FROM events WHERE id>? AND kind='doctor_applied'
           AND json_extract(data,'$.caller_review') IS 1
           AND json_extract(data,'$.decision')='stop' LIMIT 1""", (boundary,),
    ):
        return
    callers = {}
    list(reviewable(db, project, plan, fixed, changed_only=True, callers=callers, frozen=frozen))
    paired = paired_waits(db, project, plan, set(fixed) | frozen, boundary, note=note)
    busy = {i["goal"] for i in management_log(db)[1]} | frozen | set(fixed)
    for key, reports in (*callers.items(), *paired.items()):
        sources = {r.public["source"] for r in reports}
        covered = sources | {k for k, target in project.targets.items()
                             if target.get("refutes") in sources and k in plan.premises(key)}
        missing = {k for k in plan.premises(key) if plan.states[k] != "done"}
        if missing != covered or any(not plan.items[k].get("blocked") for k in missing):
            note("incomplete")
            continue
        scope = review_scope(project, plan, key, 0, boundary, reports)
        if not scope or (scope.unresolved | scope.callers) & busy:
            note("protected")
            continue
        if any(plan.items[p].get("blocked") for p in scope.callers):
            note("closed_path")
            continue
        # Never infer permission from prose. Respect structured resource/tool
        # holds even when their underlying operation has left the local queue.
        if any(_external_hold(db, k, boundary) for k in missing | {key}):
            note("external")
            continue
        interface = review_fingerprint(project, plan, key)
        if db.rows(
            """SELECT 1 FROM events WHERE id>? AND kind='issue_opened' AND agent='system:scheduler'
               AND json_extract(data,'$.goal')=? AND json_extract(data,'$.wait_interface')=? LIMIT 1""",
            (boundary, key, interface),
        ):
            note("already_returned")
            continue
        yield key, reports, interface, boundary


def _external_hold(db, key, boundary):
    rows = db.rows(
        """SELECT json_extract(data,'$.obstacle') AS obstacle FROM events
           WHERE id>? AND kind='progress_report' AND agent=? ORDER BY id DESC LIMIT 1""",
        (boundary, "manager:" + key),
    )
    return bool(rows) and rows[0]["obstacle"] in ("engineering", "tool", "resource")


def current_stop(db, key, boundary, fingerprint, version, *, caller=True):
    """A previous stop is an input to the scheduling check, never advice to replan."""
    if not version:
        return None
    name = "doctor:" + key
    rows = db.rows(
        """SELECT id,kind,data FROM events WHERE id>? AND agent=?
           AND kind IN ('doctor_requested','doctor_decision','doctor_applied')
           ORDER BY id DESC LIMIT 3""", (boundary, name),
    )
    if [r["kind"] for r in rows] != ["doctor_applied", "doctor_decision", "doctor_requested"]:
        return None
    applied, advice, request = (json.loads(r["data"]) for r in rows)
    if (
        request.get("allowed") != ["stop", "replan"]
        or any(request.get(k) != advice.get(k)
               for k in ("actor", "role", "actor_type", "task_id", "goal", "fingerprint"))
    ):
        return None
    if any(d.get("decision") != "stop" or d.get("goal") != key or d.get("fingerprint") != fingerprint
           or d.get("watch") or d.get("invalid") for d in (applied, advice)):
        return None
    if (
        applied.get("actor") == "system:runtime" and applied.get("actor_type") == "system"
        and applied.get("role") == "runtime" and applied.get("idle") is True
        and (applied.get("caller_review") is True and applied.get("dependency_review") is True
             if caller else "caller_review" not in applied and "dependency_review" not in applied)
        and advice.get("actor") == name and advice.get("actor_type") == "llm"
        and advice.get("role") == "doctor" and advice.get("task_id") == "diagnose:" + key
        and advice.get("version") == version and advice.get("detail") == applied.get("detail")
    ):
        return rows[0]["id"]
    return None


def _locations(source):
    """Read only literal line ranges of the attached document. Never follow a path."""
    if not isinstance(source, str):
        return
    match = re.match(r"^\s*paper\.tex\s*(?:第|:|#L)?\s*", source)
    if not match:
        return
    pos = match.end()
    for _ in range(3):
        span = re.compile(r"(\d{1,7})\s*[-–—]\s*L?(\d{1,7})(?!\d)").match(source, pos)
        if not span:
            break
        start, end = map(int, span.groups())
        if not 1 <= start <= end:
            break
        yield start, min(end, start + 179)
        sep = re.compile(r"\s*[、,，]\s*(?:第|L)?\s*").match(source, span.end())
        if not sep:
            break
        pos = sep.end()


def lineage(project, plan, key):
    """Direct callers and the nearest literal citations in the active mandate."""
    from .scope import managed_scopes

    scopes = managed_scopes(plan, project.goal)
    if key not in scopes:
        return {}
    callers = []
    for parent in scopes[key]["parents"][:3]:
        item = plan.items[parent]
        callers.append(dict(
            goal=parent, statement=item["statement"][:600], via=item.get("via", "")[:480],
            header=project.targets.get(parent, {}).get("header", "")[:1500],
        ))
    seen, level = set(), [key]
    citations = []
    while level and not citations:
        next_level = []
        for node in level:
            if node in seen or node in plan.detached:
                continue
            seen.add(node)
            source = plan.items[node].get("source")
            if any(_locations(source)):
                citations.append(dict(goal=node, source=source[:240]))
            next_level.extend(scopes[node]["parents"])
        level = next_level
    return dict(callers=callers, citations=citations[:3])


def attach_context(session, context, paper, project):
    """Deliver native evidence only to the scoped Manager, not the shared journal."""
    from .state import RunError

    task = context["task"]
    manager = context.get("manager") or {}
    issues = manager.get("issues", ())
    if manager.get("refutes") or not any(i.get("reopened") or i.get("source") == task["id"] for i in issues):
        return
    own = [i for i in issues if i.get("reopened") and i.get("source") == task["id"]]
    if own and (category := own[-1].get("recovery", {}).get("category")):
        context["retry_failure"] = category
    info = lineage(project, project.load_plan(), task["id"])
    if not info:
        return
    context["lineage"] = info
    if not paper or not paper.is_file() or paper.is_symlink():
        return
    remaining = 6000
    pages = [(c["goal"], *span) for c in info["citations"] for span in _locations(c["source"])]
    for origin, start, end in pages[:3]:
        if remaining <= 0:
            break
        try:
            page = session.call("source.read", start=start, end=end)
        except (RunError, ValueError, OSError):
            # A stale optional citation must not break a valid planning task.
            break
        if page.get("source") != "paper.tex" or not page.get("excerpt"):
            break
        lines = []
        for n, text in page["excerpt"]:
            if len(text) + 1 > remaining:
                break
            lines.append([n, text])
            remaining -= len(text) + 1
        if lines:
            context.setdefault("source_evidence", []).append(
                dict(
                    cited_by=origin,
                    version=page["version"],
                    excerpt=lines,
                    truncated=page["truncated"] or lines[-1][0] < end,
                )
            )


@dataclass(frozen=True)
class ReviewScope:
    """One held interface. Consumers are read-only, not part of the write set."""

    key: str
    receipt: int
    boundary: int
    version: str
    callers: frozenset
    unresolved: frozenset
    reports: tuple = ()

    def conflicts(self, plan, active):
        # Siblings can share a stable caller and completed imports. No sharing
        # a mutable premise, or reviewing a target while its caller is changing.
        for other in active:
            if other in self.callers or other not in plan.items:
                return True
            if any(k in self.unresolved for k, _, _ in plan.walk(other)):
                return True
        return False


def review_scope(project, plan, key, receipt, boundary, reports=()):
    """Bind pending advice to its inputs, ignoring unrelated sibling publications."""
    if key not in plan.goals or key in plan.detached or key in plan.retired:
        return None
    if bool(plan.items[key].get("blocked")) == bool(reports) or (reports and plan.states[key] != "blocked"):
        return None
    parents = set()
    todo = list(plan.parents.get(key, ()))
    while todo:
        parent = todo.pop()
        if parent not in parents and parent not in plan.retired and parent not in plan.detached:
            parents.add(parent)
            todo.extend(plan.parents.get(parent, ()))
    subtree = {k for k, _, _ in plan.walk(key)}
    inputs = [
        (k, plan.items[k], project.targets.get(k), plan.states[k] if k in subtree else None)
        for k in sorted(parents | subtree)
    ]
    version = hashlib.sha256(encode([boundary, receipt, inputs]).encode()).hexdigest()
    unresolved = frozenset(k for k in subtree if plan.states[k] != "done")
    return ReviewScope(key, receipt, boundary, version, frozenset(parents), unresolved, tuple(reports))
