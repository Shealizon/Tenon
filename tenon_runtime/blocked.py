"""Recover evidence-backed Manager waits and scoped planning requests.

Read only. A positive result authorizes another planning attempt, never a
proof, a change of statement, or application of an old route.
"""

from contextlib import closing
import hashlib
import json
import re
import sqlite3

from . import reference_fetch, references
from .state import RunError, encode


def _blocks(db, project, plan, fixed):
    # The same text in a manual block or a new version is not an old wait.
    excluded = set(fixed) | plan.retired | plan.detached | {j["goal"] for j in db.pending()}
    for key, target in project.targets.items():
        if target.get("refutes"):
            excluded.update((key, target["refutes"]))
    wanted = {
        k: v["blocked"]
        for k, v in plan.goals.items()
        if v.get("blocked") and k not in excluded and plan.contains(project.goal, k)
    }
    if not wanted:
        return {}
    blocks, reports, conflicts = {}, {}, {}
    rows = db.rows("""SELECT id,time,kind,agent,data FROM events WHERE
        kind IN ('progress_report','invalid_action','issue_handled','issue_resolved','reference_wait','doctor_applied')
        OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('task.block','task.resume'))
        ORDER BY id""")
    for row in rows:
        kind, agent = row["kind"], row["agent"]
        event = json.loads(row["data"])
        key = event.get("task" if kind == "tool_call" else "goal")
        if key not in plan.goals or key in plan.detached:
            continue
        manager = agent == "manager:" + key
        if kind == "tool_call" and event.get("outcome") == "success":
            blocks.pop(key, None)
            report, conflict = reports.pop(key, {}), conflicts.pop(key, None)
            if (
                manager
                and event.get("actor_type") == "llm"
                and event.get("role") == "manager"
                and event["tool"] == "task.block"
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
    return {k: b for k, b in blocks.items() if wanted.get(k) == b["reason"]}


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
    blocks = _blocks(db, project, plan, fixed)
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


def reviewable(db, project, plan, fixed):
    """Innermost Manager decisions that can be reached without overriding a manual hold."""
    blocks = _blocks(db, project, plan, fixed)
    if not blocks:
        return
    for key in plan.order:
        item = blocks.get(key)
        if not item or item.get("watched") or item["sources"] or item.get("conflict"):
            continue
        parents = list(_propagated(plan, blocks, [key]))
        opened = set(parents)
        reachable = {project.goal}
        for parent in reversed(plan.order):
            if parent in reachable and (parent in opened or not plan.items[parent].get("blocked")):
                reachable.update(plan.items[parent].get("children", ()))
        if key in reachable:
            yield key, parents, item["reason"]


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
