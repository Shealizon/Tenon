"""Consume new failure evidence at a drained frontier, before partial delivery."""

import json
import re

from .blocked import _boundary, review_fingerprint, reviewable
from .stagnation import progress_fields


def _offer(db, project, plan, key, boundary, receipt):
    """Authorize a planning turn, never an attempt on a protected proof.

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
                    'progress_exclusion',json_extract(data,'$.progress_exclusion'),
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
                    and not data.get("progress_exclusion")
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


def next_retry(db, project, plan, fixed, excluded):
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
            or progress_fields(project, key)
            or record["report"].get("obstacle") in ("resource", "tool")
        ):
            continue
        offer = _offer(db, project, plan, key, boundary, record["event"])
        if offer and (best is None or offer[0] < best[0]):
            best = offer[0], key, parents, offer[1], offer[2]
    return best[1:] if best else None


def researchable(db, project, plan, key, parents, record, protected):
    """One independent interface audit after a scoped replan came back unresolved."""
    call = record.get("call")
    note = record["report"]
    if (
        not call or call[3] != "codex" or key not in project.targets
        or protected.intersection([key, *parents]) or progress_fields(project, key)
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
