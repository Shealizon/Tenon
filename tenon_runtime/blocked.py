"""Recover evidence-backed Manager waits and scoped planning requests.

New evidence authorizes another planning attempt, never a
proof, a change of statement, or application of an old route.
"""

from contextlib import closing
import hashlib
import json
import re
import sqlite3
from typing import NamedTuple, Optional

from . import reference_fetch, references
from .state import RunError, encode


def revisit_waits(db, project, plan, *, changed=None):
    """Offer a caller one review if another premise escaped the same block.

    Only on route removal and restore. A matching interface is a planning
    hint, never evidence of equivalence or permission to drop a dependency.
    """
    from .proof import _retries_blocked, _route_signature

    # Track only decisions that still stand and routes changed after them.
    waits, routes = {}, {}
    for row in db.rows("""SELECT id,kind,agent,data FROM events WHERE
            kind IN ('issue_handled','issue_opened','issue_resolved','route') ORDER BY id"""):
        item = json.loads(row["data"])
        key = item["goal"]
        if row["kind"] == "route":
            routes.setdefault(key, []).append((row["id"], item.get("removed", ())))
            continue
        pair = key, item["source"]
        waits.pop(pair, None)
        if (
            row["kind"] == "issue_handled"
            and item.get("action") == "wait"
            and row["agent"] == "manager:" + key
        ):
            waits[pair] = row["id"]
    for (key, source), since in waits.items():
        if (
            source == key
            or key not in plan.goals
            or key in routes
            and routes[key][-1][0] > since
            or plan.items[key].get("blocked")
            or plan.items[key].get("proof")
            or not plan.items.get(source, {}).get("blocked")
            or source in plan.retired
            or source not in plan.premises(key)
            or not plan.contains(project.goal, key)
        ):
            continue
        check = source + "-refutation"
        stalled = project.targets.get(check, {}).get("refutes") == source
        if stalled and not plan.items.get(check, {}).get("blocked"):
            continue
        original = _route_signature(project.targets.get(source))
        for sibling in plan.premises(key):
            if (
                sibling == source
                or sibling not in routes
                or changed
                and sibling != changed
                or plan.items[sibling].get("blocked")
                or plan.contains(sibling, source)
            ):
                continue
            if any(
                old == source
                or (
                    original
                    and (signature := _route_signature(project.targets.get(old)))
                    and _retries_blocked(original, signature, stalled)
                )
                for event, removed in routes[sibling]
                if event > since
                for old in removed
                if not plan.contains(sibling, old)
            ):
                db.event(
                    "issue_opened",
                    "system:scheduler",
                    goal=key,
                    source=source,
                    reopened=True,
                    detail=f"{sibling} 已改换路线。请复核当前证明是否仍需 {source}，"
                    "优先复用已有候选并重新核验。受阻不代表已证伪。",
                )
                break


def _manager_call(db, project, agent, key, event, *, tool="task.block"):
    """Bind a scoped tool receipt to the actual Manager, run and workspace."""
    call = event.get("call_id")
    if (
        agent == event.get("actor") == "manager:" + key
        and event.get("actor_type") == "llm"
        and event.get("role") == "manager"
        and event.get("run_id") == db.id
        and event.get("task") == key
        and (key not in project.targets or event.get("workspace") == project.targets[key].get("workspace"))
        and event.get("tool") == tool
        and event.get("origin") in ("model", "automatic")
        and isinstance(call, str)
        and re.fullmatch("[0-9a-f]{24}", call)
    ):
        return call, event.get("workspace"), event.get("origin"), event.get("channel")


def _boundary(db):
    config = db.info()["config"]
    cut = config.get("progress_origin", {})
    origin = cut.get("event", 0) if cut.get("revision") == config.get("revision", 1) else 0
    latest = db.rows("SELECT coalesce(max(id),0) AS n FROM events WHERE kind='commission'")
    return max(origin, latest[0]["n"])


def _manager_wait(row, key, event):
    return (
        row["kind"] == "issue_handled" and event.get("action") == "wait"
        and row["agent"] == "manager:" + key and event.get("task_id") == "replan:" + key
        and event.get("actor") == "system:runtime" and event.get("role") == "runtime"
        and event.get("actor_type") == "system"
    )


def review_fingerprint(project, plan, key):
    interface = [
        project.targets.get(key, {}).get("header"),
        plan.items[key]["statement"],
        [(k, plan.states[k], project.targets.get(k, {}).get("header")) for k in sorted(plan.premises(key))],
    ]
    return hashlib.sha256(encode(interface).encode()).hexdigest()


class _RetryTrace:
    """Correlate a single post-diagnosis handoff in the current mandate."""

    def __init__(self, boundary):
        self.boundary = boundary
        self.reopened = set()
        self.diagnosed = {}
        self.origins = {}
        self.corrections = {}
        self.pending = {}
        self.waits = {}
        self.offers = {}
        self.advice = {}
        self.returns = {}
        self.changed = {}

    def track(self, row, key, event, db, project):
        if row["id"] <= self.boundary:
            return
        kind, agent = row["kind"], row["agent"]
        if kind in ("route", "replanned", "interface_repaired", "reference_wait") or (
            kind == "tool_call" and event.get("tool") == "plan.split" and event.get("outcome") == "success"
        ):
            self.origins.pop(key, None)
            self.corrections.pop(key, None)
        if kind in ("issue_opened", "issue_handled", "issue_resolved"):
            source = event.get("source")
            if source == key and kind == "issue_opened":
                # A corrective turn continues the same diagnosis. Bind it to
                # the actual intervening Manager hold, not to its free text.
                ticket = event.get("recovery")
                self.corrections.pop(key, None)
                if (agent == "system:scheduler" and event.get("reopened") is True
                        and isinstance(ticket, dict) and key in self.origins):
                    diagnosis, interface, receipt = self.origins[key]
                    if (
                        receipt and (ticket.get("diagnosis"), ticket.get("interface"), ticket.get("receipt"))
                        == (diagnosis, interface, receipt)
                        and type(ticket.get("failure")) is int and diagnosis < ticket["failure"] < receipt
                    ):
                        self.corrections[key] = diagnosis
            if not isinstance(source, str) or source == key:
                return
            pair = key, source
            self.returns.pop(pair, None)
            offer = self.offers.pop(pair, None)
            if event.get("reopened") is not True:
                return
            if kind == "issue_opened" and agent == "system:scheduler" and event.get("detail"):
                self.offers[pair] = row["id"], event["detail"], self.waits.get(pair)
            elif offer and _manager_wait(row, key, event) and event.get("detail") == offer[1]:
                advice = self.advice.get(key)
                if advice and offer[0] < advice[0] < row["id"]:
                    self.returns[pair] = offer, advice, row["id"], event.get("manager_reason")
            return
        if kind == "branch_reopened" or (
            kind == "tool_call" and event.get("outcome") == "success"
            and event.get("tool") in ("task.block", "task.resume")
        ):
            self.reopened.discard(key)
            active = self.diagnosed.pop(key, None)
            origin = self.origins.pop(key, None)
            correction = self.corrections.pop(key, None)
            if kind == "branch_reopened" and agent == "system:scheduler" and event.get("cause") == "doctor":
                self.reopened.add(key)
            elif origin and kind == "branch_reopened" and agent == "system:scheduler" and (
                event.get("cause") == "retry_evidence" and correction == origin[0]
            ):
                self.diagnosed[key] = correction
                self.origins[key] = origin
            elif origin and active and kind == "tool_call" and event.get("channel") == "codex" and (
                _manager_call(db, project, agent, key, event)
            ):
                self.origins[key] = active, origin[1], row["id"]
        elif kind == "doctor_applied":
            self.origins.pop(key, None)
            self.corrections.pop(key, None)
            self.advice.pop(key, None)
            if (
                agent == "doctor:" + key and event.get("caller_review") is True
                and event.get("dependency_review") is True and event.get("idle") is True
                and event.get("decision") == "replan" and not event.get("watch")
            ):
                self.advice[key] = row["id"], event.get("fingerprint"), event.get("detail")
            self.diagnosed.pop(key, None)
            if (
                key in self.reopened and agent == "doctor:" + key
                and event.get("idle") is True and event.get("decision") == "replan"
                and not event.get("watch") and not event.get("caller_review")
            ):
                self.diagnosed[key] = row["id"]
                self.origins[key] = row["id"], event.get("interface", event.get("fingerprint")), None
            self.reopened.discard(key)

    def acknowledge(self, row, pair, event, previous, block, reason):
        key, _ = pair
        self.waits.pop(pair, None)
        diagnosis = self.pending.pop(pair, None)
        if (
            diagnosis and previous and block.get("call") == previous[1]
            and _manager_wait(row, key, event) and not event.get("reopened")
            and event.get("detail") == reason
        ):
            self.waits[pair] = diagnosis, row["id"]
            return True
        return False


def _blocks(db, project, plan, fixed, *, issues=None, checks=False, retries=None):
    # The same text in a manual block or a new version is not an old wait.
    excluded = set(fixed) | plan.retired | plan.detached | {j["goal"] for j in db.pending()}
    paired = set()
    for key, target in project.targets.items():
        if target.get("refutes"):
            excluded.add(target["refutes"])
            if checks and key not in excluded and plan.goals.get(key, {}).get("blocked"):
                from .refutation_notice import for_review

                if for_review(db, project, plan, key, db.info()["config"].get("revision", 1)):
                    paired.add(key)
                    continue
            excluded.add(key)
    wanted = {
        k: v["blocked"]
        for k, v in plan.goals.items()
        if v.get("blocked") and k not in excluded and plan.contains(project.goal, k)
    }
    if not wanted:
        return {}
    blocks, reports, conflicts = {}, {}, {}
    # Extend the existing read-only pass only for idle reviews with blocked edges.
    trace = issues is not None and (len(wanted) > 1 or retries is not None)
    changed, seen = retries.changed if retries else {}, set()
    extra = split = ""
    if trace:
        extra = ",'issue_opened','route','replanned','branch_reopened','commission','interface_repaired'"
        split = ",'plan.split'"
    rows = db.rows(f"""SELECT id,time,kind,agent,
        CASE WHEN kind IN ('route','commission','replanned','branch_reopened','interface_repaired')
             THEN json_object('goal',json_extract(data,'$.goal'),'cause',json_extract(data,'$.cause'))
             ELSE data END AS data FROM events WHERE
        kind IN ('progress_report','invalid_action','issue_handled','issue_resolved',
                 'reference_wait','doctor_applied'{extra})
        OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('task.block','task.resume'{split}))
        ORDER BY id""")
    for row in rows:
        kind, agent = row["kind"], row["agent"]
        if kind == "commission":
            issues.clear()
            continue
        event = json.loads(row["data"])
        key = event.get("task" if kind == "tool_call" else "goal")
        if key not in plan.goals or key in plan.detached:
            continue
        if trace:
            if retries is not None:
                retries.track(row, key, event, db, project)
                if kind == "reference_wait" or (kind == "doctor_applied" and event.get("watch")):
                    changed[key] = row["id"]
            if kind in ("route", "replanned", "branch_reopened", "interface_repaired"):
                changed[key] = row["id"]
                continue
            if kind == "tool_call" and event["tool"] in ("plan.split", "task.resume"):
                if event.get("outcome") == "success":
                    changed[key] = row["id"]
                if event["tool"] == "plan.split":
                    continue
            # Same last-open-wins semantics as management_log. Even an
            # ineligible replacement supersedes the preceding child report.
            if kind in ("issue_opened", "issue_handled", "issue_resolved"):
                source = event.get("source")
                caller = retries is not None and key not in excluded and not plan.items[key].get("blocked")
                if (key in wanted or caller) and isinstance(source, str) and source in wanted and source != key:
                    pair = key, source
                    previous = issues.pop(pair, None)
                    if caller and retries.acknowledge(
                        row, pair, event, previous, blocks.get(source, {}), wanted[source]
                    ):
                        issues[pair] = previous
                    if (
                        kind == "issue_opened"
                        and not event.get("reopened")
                        and not event.get("unused")
                        and event.get("detail") == wanted[source]
                        and (call := _manager_call(db, project, agent, source, event))
                    ):
                        # Redelivery of one call cannot resurrect a closed issue.
                        identity = pair, call[0]
                        if identity not in seen:
                            issues[pair] = row["id"], call, event.get("category")
                            seen.add(identity)
                            if caller and source in retries.diagnosed and call[3] == "codex":
                                retries.pending[pair] = retries.diagnosed[source]
                        elif previous and previous[1:] == (call, event.get("category")):
                            issues[pair] = previous
        manager = agent == "manager:" + key
        if kind == "tool_call" and event.get("outcome") == "success":
            blocks.pop(key, None)
            report, conflict = reports.pop(key, {}), conflicts.pop(key, None)
            if (
                manager
                and event.get("actor_type") == "llm"
                and event.get("role") == "manager"
                and event["tool"] == "task.block"
                and (key not in paired or (_manager_call(db, project, agent, key, event)
                     and event.get("channel") == "codex"))
                and event.get("reason")
            ):
                blocks[key] = dict(
                    event=row["id"],
                    time=row["time"],
                    reason=event["reason"],
                    sources=set(),
                    report=report,
                    conflict=conflict,
                )
                if checks:
                    blocks[key]["call"] = _manager_call(db, project, agent, key, event)
        elif kind == "reference_wait" or (kind == "doctor_applied" and event.get("watch")):
            if key in blocks:
                blocks[key]["watched"] = True
                blocks[key].pop("dependencies", None)
                watch = event.get("watch", {})
                if (
                    kind == "doctor_applied"
                    and agent == "doctor:" + key
                    and event.get("decision") == "stop"
                    and not (watch.get("missing") or watch.get("queries") or watch.get("papers"))
                    and watch.get("block") == hashlib.sha256(encode(plan.items[key]).encode()).hexdigest()
                ):
                    blocks[key]["dependencies"] = set(watch.get("pending", ())).intersection(
                        plan.premises(key)
                    )
        elif manager and kind == "progress_report":
            reports[key] = event
        elif manager and kind == "invalid_action":
            # Old versions only recorded a typed action and an error string.
            match = event.get("action") == "route" and re.fullmatch(
                r"暂不能移除有在途任务的目标 ([\w.、-]+)", event.get("reason", "")
            )
            conflicts[key] = match[1].split("、") if match else None
            if trace and match:
                changed[key] = row["id"]
        elif (
            manager
            and kind in ("issue_handled", "issue_resolved")
            and key in blocks
            and event.get("action") in ("task.block", "blocked")
        ):
            child = event.get("source")
            if (
                child in blocks
                and child in plan.premises(key)
                and blocks[child]["reason"] == event.get("detail")
            ):
                blocks[key]["sources"].add(child)
                # An enclosing route took over the failed switch. Resolve this
                # in event order, even if the enclosing block is now cleared.
                if blocks[key]["conflict"]:
                    blocks[child]["conflict"] = None
    if trace:
        for pair, (opened, call, _) in list(issues.items()):
            parent, source = pair
            block = blocks.get(source, {})
            if parent in wanted:
                supported = blocks.get(parent, {}).get("call")
            else:
                wait = retries.waits.get(pair)
                supported = wait and block.get("event", 0) < wait[1]
            if (
                not supported
                or call != block.get("call")
                or not max(changed.get(parent, 0), changed.get(source, 0)) < opened < block["event"]
                or block.get("watched")
                or block.get("conflict")
            ):
                del issues[pair]
    return {k: b for k, b in blocks.items() if wanted.get(k) == b["reason"]}


_ACTIONABLE = frozenset(("prove", "split", "compose", "verify", "replan"))


def pending_premise(plan, goal, held):
    """Find work below the caller, respecting every other explicit hold."""
    todo = list(plan.items[goal].get("children", ()))
    seen = set()
    while todo:
        key = todo.pop()
        if key in seen or key in plan.retired or key in plan.detached:
            continue
        seen.add(key)
        item = plan.items[key]
        if item.get("blocked") or plan.states[key] == "done":
            continue
        if key not in held and plan.states[key] in _ACTIONABLE:
            return True
        todo.extend(item.get("children", ()))
    return False


def autonomous_frontier(db, project, fixed, *, facts=None):
    """A manual hold, pending challenge or resource wait is not a research stall."""
    plan, report = project.frontier()
    held = {j["goal"] for j in db.conditions()}
    if any(t["id"] not in held for t in report["ready"]):
        return False
    # An explicit hold on an ancestor can remove still-actionable leaves
    # from the public frontier. The plan keeps their independent states.
    hidden = sum(
        1 for key in plan.goals
        if key not in held and key not in plan.retired and key not in plan.detached
        and plan.states[key] in _ACTIONABLE
        and plan.contains(project.goal, key)
    )
    if hidden:
        if facts is not None:
            facts["hidden_tasks"] = hidden
        return False
    blocks = _blocks(db, project, plan, fixed)
    active = {
        k for k in plan.goals if plan.goals[k].get("blocked")
        and k not in plan.retired and k not in plan.detached and plan.contains(project.goal, k)
    }
    other = sum(
        1 for b in blocks.values()
        if b.get("watched") or b.get("conflict")
        or b["report"].get("obstacle") in ("engineering", "tool", "resource")
    )
    protected = len(active - blocks.keys())
    if facts is not None:
        facts.update(direct_holds=len(active), protected_holds=protected, operational_holds=other)
    return bool(active) and not protected and not other


def _propagated(plan, blocks, goals):
    # Plan.order is topological, so shared parents are visited exactly once.
    resumed = set(goals).intersection(blocks)
    for key in plan.order:
        wait = blocks.get(key)
        if not wait or key in resumed or wait.get("watched"):
            continue
        if (
            wait["sources"]
            and wait["sources"] <= resumed
            and not any(plan.items[k].get("blocked") and k not in resumed for k in plan.premises(key))
        ):
            resumed.add(key)
            yield key


def propagated_blocks(db, project, plan, goals, fixed=()):
    """Call before resuming the children. Include only their propagated blocks."""
    return list(_propagated(plan, _blocks(db, project, plan, fixed), goals))


def requested_replan(db, project, plan, fixed, scope, before):
    """Only a confirmed request can reopen unchanged Manager decisions.

    Start at the inner obstacle. An enclosing wait may be keeping its own
    prerequisites unreachable. Drop that gate, not its route or candidate.
    Never cross an operator hold, frozen check, or newer planning decision.
    """
    scope = scope or project.goal
    if scope not in plan.goals or scope in plan.retired or not plan.contains(project.goal, scope):
        return {}
    blocks = _blocks(db, project, plan, fixed, checks=True)
    selected = {k for k, _, _ in plan.walk(scope)}
    # Also allow passage through the selected branch's ancestors, stopping
    # at its first open caller. A separate root waiting for it stays parked.
    needed = {scope}
    for key in plan.order:
        if key in needed and project.goal not in needed:
            parents = plan.parents[key]
            if project.goal not in parents:
                needed.update(parents)
    eligible = {k for k, b in blocks.items() if b["event"] < before and not b["conflict"]}
    changes = {}
    for key in plan.order:
        if key not in eligible:
            continue
        b = blocks[key]
        if b.get("watched"):
            # A dependency-only stop can be an intermediate barrier. A watch
            # outside the requested subtree keeps its original wake condition.
            if (key not in selected and key not in needed) or not b.get("dependencies", set()).intersection(
                changes
            ):
                continue
        elif b["sources"]:
            if not b["sources"] <= changes.keys():
                continue
        elif key in selected:
            if any(plan.items[c].get("blocked") and c not in changes for c in plan.premises(key)):
                continue
            changes[key] = "按已确认的请求重新规划。原障碍：" + b["reason"][:900]
            continue
        else:
            continue
        if all(child in changes or not plan.items[child].get("blocked") for child in plan.premises(key)):
            changes[key] = ""

    reachable = {project.goal}
    for key in reversed(plan.order):
        if key in reachable and (key in changes or not plan.items[key].get("blocked")):
            reachable.update(plan.items[key].get("children", ()))
    return {k: reason for k, reason in changes.items() if k in reachable}


class _Report(NamedTuple):
    receipt: tuple
    reason: Optional[str]
    public: dict


def _reports(plan, key, blocks, issues, frozen, *, waits=None):
    # Keep the private receipt identity and full reason out of the request.
    reports = []
    remaining = 2400
    for source in plan.premises(key):
        if source in frozen or source not in blocks or (key, source) not in issues:
            continue
        opened, call, category = issues[key, source]
        reason = blocks[source]["reason"]
        report = dict(source=source, detail=reason[:600])
        if len(reason) > 600:
            report["truncated"] = True
        if category in ("lemma", "premise", "definition", "statement", "commission"):
            report["category"] = category
        size = len(encode(report)) + 1
        if size < remaining:
            receipt = blocks[key]["call"] if waits is None else waits[key, source]
            reports.append(_Report((receipt, opened, call), reason, report))
            remaining -= size
            if len(reports) == 4:
                break
    return reports


def _handoffs(project, plan, retries, leaves, eligible):
    """An inherited hold is reviewable one edge higher only after a real refusal.

    Rebuild bottom-up. No new evidence is inferred from elapsed time, an
    ancestor's status, or a failed tool. Every path ends at a scoped hold.
    """
    delivered = {}
    changed = retries.changed
    for key in plan.order:
        if key not in eligible:
            continue
        for child in plan.premises(key):
            entry = retries.returns.get((key, child))
            if not entry:
                continue
            (opened, _, first), advice, ack, reason = entry
            if child in leaves:
                if not first or not first[0] < leaves[child]["event"] < first[1] < opened:
                    continue
                origin = first[0], leaves[child]["call"], first[1]
            elif child in delivered and delivered[child].receipt[-1] < opened:
                origin = delivered[child].receipt
            else:
                continue
            if (
                max(changed.get(key, 0), changed.get(child, 0)) >= opened
                or retries.advice.get(key) != advice
                or review_fingerprint(project, plan, key) != advice[1]
            ):
                continue
            # Older receipts retained the advisory text but no Manager reason.
            # Label it accurately. Never attribute this text to the Manager.
            if isinstance(reason, str) and reason.strip():
                text = "下级规划者复核后上报：" + reason
            elif isinstance(advice[2], str) and advice[2].strip():
                text = "下级复核后仍等待。此前独立诊断意见：" + advice[2]
            else:
                continue
            receipt = (hashlib.sha256(encode(origin).encode()).hexdigest(), opened, advice[0], ack)
            delivered[key] = _Report(receipt, None, dict(source=key, detail=text[:600]))
            break
    return delivered


def reviewable(db, project, plan, fixed, *, changed_only=False, evidence=None, frozen=(), callers=None, receipts=None):
    """Innermost Manager decisions that can be reached without overriding a manual hold."""
    issues = {} if evidence is not None or callers is not None else None
    boundary = _boundary(db) if changed_only or callers is not None else 0
    retries = _RetryTrace(boundary) if callers is not None else None
    blocks = _blocks(db, project, plan, fixed, issues=issues, checks=True, retries=retries)
    waits = retries.waits if retries else {}
    if not blocks:
        return
    # A missing strategy describes the scheduler, not the age of the
    # receipt. Never transfer permission from an older mandate or a copy.
    changed = {}
    if changed_only:
        for row in db.rows(
            """SELECT id,kind,data FROM events WHERE id>? AND kind IN
               ('interface_repaired','accepted','route') ORDER BY id""",
            (min(b["event"] for b in blocks.values()),),
        ):
            event = json.loads(row["data"])
            key = event.get("goal")
            if key in plan.goals and (row["kind"] != "accepted" or plan.states[key] == "done"):
                changed[key] = row["id"]
    returned = {}
    for key in plan.order:
        item = blocks.get(key)
        if not item or item.get("watched") or item["sources"] or item.get("conflict"):
            continue
        if changed_only:
            receipt = item.get("call")
            if item["event"] <= boundary:
                continue
            # Unscoped legacy entries still need a subsequent, related
            # change. A scoped Manager receipt can request one independent
            # review, deduplicated by the same fingerprint as modern runs.
            if not (receipt and receipt[3] == "codex") and not any(
                changed.get(k, 0) > item["event"] for k in (key, *plan.premises(key))
            ):
                continue
        parents = list(_propagated(plan, blocks, [key]))
        opened = set(parents)
        reachable = {project.goal}
        for parent in reversed(plan.order):
            if parent in reachable and (parent in opened or not plan.items[parent].get("blocked")):
                reachable.update(plan.items[parent].get("children", ()))
        if key in reachable:
            if receipts is not None:
                receipts[key] = item
            if evidence is not None and issues and (records := _reports(plan, key, blocks, issues, frozen)):
                evidence[key] = records
            if retries and not parents and key not in frozen and not project.targets.get(key, {}).get("refutes"):
                returned[key] = item
            yield key, parents, item["reason"]
    if returned:
        from .scope import managed_scopes

        # Only inherited waits on an open path, after ordinary leaf reviews.
        # Never touch the held premises or resume an explicitly parked caller.
        candidates = {k for k, source in waits if source in returned and (k, source) in issues}
        reachable = {project.goal}
        for parent in reversed(plan.order):
            if parent in reachable and not plan.items[parent].get("blocked"):
                reachable.update(plan.items[parent].get("children", ()))
        excluded = set(fixed) | set(frozen) | {j["goal"] for j in db.pending()}
        for k, target in project.targets.items():
            if target.get("refutes"):
                excluded.update((k, target["refutes"]))
        eligible = {
            k for k in managed_scopes(plan, project.goal)
            if k in reachable and k not in excluded and k not in plan.detached
            and plan.states[k] == "blocked" and not plan.items[k].get("blocked")
        }
        handoffs = _handoffs(project, plan, retries, returned, eligible)
        for key in plan.order:
            if key not in eligible:
                continue
            reports = _reports(plan, key, returned, issues, frozen, waits=waits) if key in candidates else []
            for child in plan.premises(key):
                if child in handoffs and len(reports) < 4:
                    report = handoffs[child]
                    if retries.changed.get(key, 0) < report.receipt[-1] and len(encode(
                        [r.public for r in (*reports, report)]
                    )) <= 2400:
                        reports.append(report)
            if reports:
                callers[key] = reports


def _papers(db, reason, since):
    # Legacy reports have no acquisition queries. Accept exact citation keys
    # only when each resolves uniquely to parsed text, with new evidence.
    keys = sorted(set(re.findall(r"(?<![a-zA-Z0-9])[A-Z][a-zA-Z]{0,15}\d{1,4}(?![a-zA-Z0-9])", reason)))
    path = db.path / "references.sqlite3"
    if not keys or len(keys) > 12 or not path.is_file() or path.is_symlink():
        return ""
    try:
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True, timeout=0.25)) as conn:
            conn.row_factory = sqlite3.Row
            conn.execute("PRAGMA trusted_schema=OFF")
            docs = references._catalog(conn)
            found = []
            for key in keys:
                entries = list(reference_fetch._citations(conn, docs, key))
                if not entries or not all(e.get("title") or e.get("arxiv") for e in entries):
                    return ""
                matches = [
                    doc for doc in docs.values() if all(reference_fetch._matches(e, doc) for e in entries)
                ]
                if len(matches) != 1 or not matches[0]["parsed"] or matches[0]["status"] == "failed":
                    return ""
                found.append(matches[0])
            if any(doc["created"] > since for doc in found):
                return "、".join(key + " " + (doc["arxiv"] or doc["title"]) for key, doc in zip(keys, found))
    except (OSError, sqlite3.Error, RunError, ValueError, KeyError):
        pass  # No local identity or timestamp, no automatic recovery.
    return ""


def checkpoint_recovery(db, project, plan, fixed=(), *, repaired=(), duplicates=None):
    """Map goal to new planning evidence, or '' for its propagated parents."""
    blocks = _blocks(db, project, plan, fixed)
    recovered = {}
    for key, wait in blocks.items():
        report = wait["report"]
        # _blocks already excludes manual holds, fixed and active work.
        # A committed interface change is stronger evidence than report prose.
        if key in repaired:
            recovered[key] = "已修正声明环境，请复用原草稿重新核验。"
            continue
        if duplicates and key in duplicates and not wait.get("watched"):
            recovered[key] = (
                f"与上级 {duplicates[key]} 的声明类型相同。请直接证明本项，或改用更小的子命题，不能引用上级。"
            )
            continue
        if wait.get("watched") or report.get("recommendation") != "wait":
            continue
        reason = wait["reason"]
        if wait["conflict"] and report.get("obstacle") == "engineering":
            jobs = {j["goal"]: j for j in db.rows("SELECT goal,state,updated FROM jobs ORDER BY id")}
            if all(
                k in jobs
                and plan.contains(key, k)
                and jobs[k]["updated"] > wait["time"]
                and jobs[k]["state"] not in ("assigned", "delivered", "applying")
                for k in wait["conflict"]
            ):
                recovered[key] = (
                    "原路线在途任务已交接，请核对当前依赖和已核验成果后重提换线方案。"
                    + report.get("completed", "")
                    + report.get("remaining", "")
                )
        elif (
            not wait["sources"]
            and report.get("obstacle") == "math"
            and re.search("文献|原文|论文|全文|附件", reason)
        ):
            papers = _papers(db, reason, wait["time"])
            if papers:
                recovered[key] = "所引原文已到位，请查阅并继续拆分证明，核对适用条件。 " + papers
    recovered.update(dict.fromkeys(_propagated(plan, blocks, recovered), ""))
    return recovered


def issue_detail(task, source, reason):
    """Bind the consumer's wait to the exact report sent by the sibling check."""
    return reason if source == task else f"{task} 检验未通过，原命题尚未证伪。{reason}"


class _PairReceipt(NamedTuple):
    created: int
    opened: int
    hold: int
    wait: int
    authenticated_notice: bool


def _pair_wait(db, project, plan, caller, source, check, boundary):
    """Link a current check hold to an explicit wait from its actual consumer."""
    from .refutation_notice import _original

    original = _original(db, project, plan, check, db.info()["config"].get("revision", 1))
    if not original or original[0] <= boundary:
        return None
    created, notice = original
    opened = hold = wait = None
    # A newer action invalidates the old handshake even if the prose matches.
    for row in db.rows(
        """SELECT id,kind,agent,data FROM events WHERE id>? AND (
             (kind IN ('issue_opened','issue_handled','issue_resolved','branch_reopened','route',
                       'interface_repaired','replanned','reference_wait','refuted','accepted','doctor_applied')
              AND json_extract(data,'$.goal') IN (?,?,?))
             OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('task.block','task.resume','plan.split')
                 AND json_extract(data,'$.outcome')='success' AND json_extract(data,'$.task') IN (?,?,?))
           ) ORDER BY id""",
        (created, caller, source, check, caller, source, check),
    ):
        data = json.loads(row["data"])
        kind = row["kind"]
        key = data.get("task" if kind == "tool_call" else "goal")
        if kind == "doctor_applied":
            if data.get("watch"):
                opened = hold = wait = None
            continue
        if kind.startswith("issue_"):
            if key != caller or data.get("source") != source:
                continue
            if (kind == "issue_handled" and hold and not wait and _manager_wait(row, caller, data)
                    and not data.get("reopened") and data.get("detail") == opened[2]):
                wait = row["id"]
            else:
                opened = hold = wait = None
                if kind == "issue_opened" and not data.get("reopened") and not data.get("unused"):
                    call = _manager_call(db, project, row["agent"], check, data)
                    if call and call[3] == "codex":
                        opened = row["id"], call, data.get("detail")
            continue
        if (kind == "tool_call" and key == check and opened and not hold
                and _manager_call(db, project, row["agent"], check, data) == opened[1]
                and data.get("reason") == plan.goals[check]["blocked"]
                and opened[2] == issue_detail(check, source, data["reason"])):
            hold = row["id"]
        else:
            opened = hold = wait = None
    if not wait:
        return None
    # Neither the objection nor the check's failed attempt is caller evidence.
    return _Report(
        _PairReceipt(created, opened[0], hold, wait, bool(notice)), plan.goals[source]["blocked"],
        dict(source=source, pending_check=True,
             detail="原命题与其否定检查均未完成，两者均未获核验。仅复查调用关系，保留双方的冻结与核验边界。"),
    )


def paired_waits(db, project, plan, frozen, boundary, *, note=None):
    """One structural review when only paired waits remain in a local scope.

    A conditional proof is a legitimate consumer. Do not touch its draft or
    either frozen leaf. An open issue already gives the Manager its own turn.
    """
    pairs = {}
    for check, target in project.targets.items():
        source = target.get("refutes")
        if (source and check in plan.goals and check not in plan.detached and check not in plan.retired
                and plan.goals[check].get("blocked") and plan.goals.get(source, {}).get("blocked")
                and len(plan.parents[check]) == 1):
            pairs.setdefault(plan.parents[check][0], []).append((source, check))
    if not pairs:
        return {}
    from .scope import managed_scopes, management_log

    scopes = managed_scopes(plan, project.goal)
    busy = set(frozen) | {j["goal"] for j in db.pending()}
    busy.update(i["goal"] for i in management_log(db)[1])
    todo, reachable = [project.goal], set()
    while todo:
        k = todo.pop()
        if k not in reachable and not plan.items[k].get("blocked"):
            reachable.add(k)
            todo.extend(plan.items[k].get("children", ()))
    found = {}
    for key, group in pairs.items():
        members = {k for pair in group for k in pair}
        pending = {k for k in plan.premises(key) if plan.states[k] != "done"}
        if (key not in scopes or key in busy or members & busy or pending != members
                or plan.items[key].get("blocked") or plan.states[key] != "blocked"
                or project.targets.get(key, {}).get("refutes")):
            if note:
                note("scope_unavailable")
            continue
        if key not in reachable:
            if note:
                note("closed_path")
            continue
        reports = [_pair_wait(db, project, plan, key, src, chk, boundary) for src, chk in sorted(group)]
        if all(reports):
            found[key] = tuple(reports)
        elif note:
            note("unverified_wait")
    return found
