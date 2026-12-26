"""Run-local mandate. Owner selects deliverables; only the plan supplies evidence."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from tenon.plan import ID, Plan

from .proof import META, ProofError, negative_check, read
from .state import RunError, record


_STATEMENT = re.compile(
    r"\\begin\s*\{(?:theorem|thm|lemma|lem|proposition|prop|corollary|cor|conjecture)\*?\}", re.I
)


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def latest(db, kind):
    rows = db.rows("SELECT data FROM events WHERE kind=? ORDER BY id DESC LIMIT 1", (kind,))
    return json.loads(rows[0]["data"]) if rows else {}


def mandate(db):
    return latest(db, "commission").get("scope")


def document(db):
    path = db.path / "input/paper.tex"
    if not path.is_file() or path.is_symlink():
        return None
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    # An inventory check, not an attempt to parse arbitrary TeX or assess fidelity.
    marks = [n for n, s in enumerate(lines, 1) if _STATEMENT.search(re.split(r"(?<!\\)%", s, maxsplit=1)[0])]
    return dict(sha256=digest(text), lines=len(lines), statements=marks)


def selected(plan, goal):
    """Flatten only directories. Never count support lemmas as user deliverables."""
    todo, seen, items = [goal], set(), []
    while todo:
        key = todo.pop()
        if key in seen:
            continue
        seen.add(key)
        node = plan.items[key]
        if node.get("kind") == "group" and node.get("children"):
            todo.extend(reversed(node["children"]))
        else:
            items.append(dict(goal=key, statement=node["statement"], source=node.get("source", "")))
    return items


def _entries(entries, root, doc, require_all):
    if not entries:
        raise RunError("需要至少一项用户要求的数学结论")
    seen, statements, items, covered = {root}, set(), [], set()
    for entry in entries:
        if not isinstance(entry, dict) or set(entry) - {"short_name"} != {
            "goal",
            "statement",
            "start",
            "end",
        }:
            raise RunError("每项需要 goal、statement、start 和 end")
        if "short_name" in entry and (
            not isinstance(entry["short_name"], str)
            or not 0 < len(entry["short_name"].strip()) <= 24
            or not entry["short_name"].isprintable()
        ):
            raise RunError("short_name 应为 1 到 24 个字符的简短名称")
        key, statement = entry["goal"], entry["statement"]
        if not isinstance(key, str) or len(key) > 100 or not ID.fullmatch(key) or key in seen:
            raise RunError("目标 ID 不合法、重复或与根重名")
        if (
            not isinstance(statement, str)
            or not statement.strip()
            or "\0" in statement
            or len(statement) > 20000
            or " ".join(statement.split()) in statements
        ):
            raise RunError("结论必须是非空且不重复的文本，重复出现的同一结论请合并")
        seen.add(key)
        statements.add(" ".join(statement.split()))
        start, end = entry["start"], entry["end"]
        if (
            type(start) is not int
            or type(end) is not int
            or (not doc and (start, end) != (0, 0))
            or (doc and not 1 <= start <= end <= doc["lines"])
        ):
            if doc and (start, end) == (0, 0):
                raise RunError("提供了 TeX 原文，start 和 end 必须填写原文中的有效闭区间行号")
            raise RunError("原文行号越界，无 TeX 时 start 和 end 请填 0")
        source = f"paper.tex 第 {start}–{end} 行" if doc else "用户问题"
        items.append(dict(entry, statement=statement.strip(), source=source))
        if doc:
            covered.update(n for n in doc["statements"] if start <= n <= end)
    if require_all and doc and set(doc["statements"]) - covered:
        raise RunError("委托清单漏掉原文结论的起始行 " + str(sorted(set(doc["statements"]) - covered)))
    return items


def _goal_key(value):
    """Compare stable claim IDs across the camelCase and snake_case forms."""
    return re.sub(r"[^a-z0-9]", "", value.casefold()) if isinstance(value, str) else ""


def _restore_zero_spans(db, entries, doc, request):
    """Recover omitted TeX spans from an unchanged archived commission.

    Owners occasionally return ``0, 0`` after reading a manuscript. Reusing a
    matching, immutable commission keeps the original source coverage and
    statement text. A new request or changed manuscript never takes this path.
    """
    if not doc or not isinstance(request, str):
        return entries
    missing = [
        entry
        for entry in entries
        if isinstance(entry, dict) and entry.get("start") == 0 and entry.get("end") == 0
    ]
    if not missing:
        return entries
    root = Path(db.path) / "revisions"
    if not root.is_dir():
        return entries
    claims = {_goal_key(value) for value in re.findall(r"\[\[claim:([A-Za-z0-9_-]+)\]\]", request)}
    request_hash = digest(request)
    archived = []
    for path in sorted(root.glob("v*/scope.json"), reverse=True):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError):
            continue
        if data.get("document") != doc:
            continue
        saved = data.get("items", [])
        saved_goals = {_goal_key(item.get("goal")) for item in saved if isinstance(item, dict)}
        same_request = data.get("request_sha256") == request_hash
        same_claims = bool(claims) and saved_goals and saved_goals <= claims
        if not (same_request or same_claims):
            continue
        archived.extend(saved)
    if not archived:
        return entries
    restored = []
    for entry in entries:
        if not isinstance(entry, dict) or (entry.get("start"), entry.get("end")) != (0, 0):
            restored.append(entry)
            continue
        matches = [
            item
            for item in archived
            if isinstance(item, dict)
            and _goal_key(item.get("goal")) == _goal_key(entry.get("goal"))
            and type(item.get("start")) is int
            and type(item.get("end")) is int
            and 1 <= item["start"] <= item["end"] <= doc["lines"]
        ]
        if len(matches) == 1:
            restored.append(dict(matches[0]))
        else:
            restored.append(entry)
    return restored


def assign(db, project, actor, *, items, assumptions, instruction):
    info = db.info()
    config = info["config"]
    if mandate(db):
        raise RunError("本轮委托已固定，不能覆盖用户范围")
    if db.pending():
        raise RunError("存在在途分工，不能更改委托")
    plan = Plan.load(project.plan)
    root = plan.goals[project.goal]
    explicit_request = bool(config.get("request"))
    request = config.get("request") or root["statement"]
    doc = document(db)
    if config.get("document", doc) != doc:
        raise RunError("本轮原文与启动时的副本不符")
    if config.get("inventory"):
        kept = config.get("retained", [])
        if root.get("children", []) != [i["goal"] for i in kept] or root.get("kind") != "group":
            raise RunError("已有工作计划，禁止替换")
        items = (
            []
            if kept and items == []
            else _entries(
                _restore_zero_spans(db, items, doc, request),
                project.goal,
                doc,
                not explicit_request,
            )
        )
        if kept:
            claimed = {" ".join(i["statement"].split()) for i in kept}
            if any(i["goal"] in plan.goals or " ".join(i["statement"].split()) in claimed for i in items):
                raise RunError("新增目标与保留目标重复")
            items = [*kept, *items]
        if any(" ".join(e["statement"].split()) == " ".join(root["statement"].split()) for e in items):
            raise RunError("结论请勿重复顶层委托文本")
    else:
        if items:
            raise RunError("已有计划按选定的原始目标交付，items 请填空数组")
        items = selected(plan, project.goal)
    scope = dict(
        version=1,
        root=project.goal,
        owner=actor,
        manager="manager",
        request=request,
        request_sha256=digest(request),
        document=doc,
        assumptions=assumptions,
        instruction=instruction,
        items=items,
        validation=plan.validation,
        max_agents=config["max_agents"],
        max_turns=config["max_turns"],
        attempts=config["attempts"],
        stop="核验完成、无可推进项、用户暂停或停止、需要用户决策、预算耗尽",
    )
    # Commit the immutable user list before materialising the plan. Resume can
    # deterministically finish the latter, without calling the Owner again.
    with db.connect(write=True) as conn:
        if conn.execute("SELECT 1 FROM events WHERE kind='commission'").fetchone():
            raise RunError("本轮委托已固定")
        record(conn, "commission", actor, scope=scope)
    return scope


def materialize(db, project, scope):
    if document(db) != scope["document"]:
        raise RunError("本轮原文与接件版本不符")
    if not db.info()["config"].get("inventory"):
        return
    plan = read(project.plan)["goals"]
    if not plan[project.goal].get("children"):
        children = [dict(id=i["goal"], statement=i["statement"], source=i["source"]) for i in scope["items"]]
        project.split(project.goal, "分项交付用户指定的结论，每项单独核验。", children)
        db.event("scope_materialized", items=len(children))
        return
    retained = db.info()["config"].get("retained", [])
    if (
        retained
        and len(scope["items"]) > len(retained)
        and plan[project.goal]["children"] == [i["goal"] for i in retained]
    ):
        # A retained group can already be complete. Append the immutable
        # inventory, never unlock a finished proof or alter its statement.
        from .revisions import extend_group

        plan = extend_group(project, scope["items"], retained)
        db.event("scope_materialized", items=len(scope["items"]))
    for i in scope["items"]:
        node = plan.get(i["goal"], {})
        if (
            i["goal"] not in plan[project.goal]["children"]
            or node.get("kind") == "group"
            or node.get("statement") != i["statement"]
            or node.get("source") != i["source"]
        ):
            raise RunError("委托范围和当前计划不一致 " + i["goal"])


def _evidence(plan, key):
    ref = plan.items[key].get("proof")
    if not ref:
        return {}
    ws, node = plan._resolve(ref)
    status = ws.states[node.id]
    dependencies = [
        dict(node=k, decl=ws.nodes[k].lean_decl_name, file=ws.nodes[k].lean_file)
        for k in sorted(ws.closure(node.id, actual=True))
        if k != node.id
    ]
    return dict(
        proof=ref,
        decl=node.lean_decl_name,
        file=node.lean_file,
        calls=sorted(status.direct or ()),
        imports=sorted(status.external or ()),
        dependencies=dependencies,
    )


def recorded_negation(items, key, targets):
    """Check the identity of a recorded negative proof. Acceptance still requires _evidence."""
    from tenon.plan import premises

    alternative = key + "-refutation"
    candidate = targets.get(alternative, {})
    if (
        candidate.get("refutes") != key
        or key not in targets
        or items.get(alternative, {}).get("proof") != f"{candidate['workspace']}#{alternative}"
    ):
        return False
    try:
        expected = negative_check(targets[key], (targets.get(c) for c in premises(items, alternative)))
    except ProofError:
        return False
    return candidate == dict(expected, refutes=key)


def _counterevidence(plan, key, targets):
    """Do not infer falsity from failure, an agent note, or a task name."""
    alternative = key + "-refutation"
    if plan.states.get(alternative) != "done" or not recorded_negation(plan.items, key, targets):
        return {}
    return dict(_evidence(plan, alternative), refutes=key, header=targets[alternative]["header"])


def _active_reason(plan, key, targets):
    """Do not present a retired, once-refuted lemma as today's blocker."""
    reason = plan.reasons.get(key, "")
    if plan.states.get(key) != "blocked":
        return reason
    retired = plan.retired | plan.detached
    if reason and not retired.intersection(
        k.rstrip(".") for k in re.findall(r"[A-Za-z][A-Za-z0-9_.-]*", reason)
    ):
        return reason
    blocked = []
    for child, _, reuse in plan.walk(key):
        if child == key or reuse or not plan.items[child].get("blocked"):
            continue
        if any(plan.states[p] == "blocked" for p in plan.premises(child)):
            continue
        pending = targets.get(child + "-refutation", {}).get("refutes") == child
        if pending and not _counterevidence(plan, child, targets):
            blocked.append(child + "（反例待核）")
        else:
            blocked.append(child)
        if len(blocked) == 4:
            break
    return "受阻依赖 " + "、".join(blocked) if blocked else "当前路线待复核"


def delivery(db):
    """Produce a new per-item view, including work which has never been assigned."""
    row = db.info()
    project = db.project
    plan = Plan.load(project / row["config"]["plan"])
    scope = mandate(db)
    intact = not scope or (
        scope["document"] == document(db)
        and scope["validation"] == plan.validation
        and scope["root"] == row["goal"]
    )
    inventory = row["config"].get("inventory")
    items = scope["items"] if scope else ([] if inventory else selected(plan, row["goal"]))
    targets = read(project / META)["targets"]
    jobs = {r["goal"]: r for r in db.rows("SELECT goal,state,detail FROM jobs ORDER BY id")}
    entries = []
    for item in items:
        key = item["goal"]
        goal, state = plan.items.get(key, {}), plan.states.get(key, "unstarted")
        reason = _active_reason(plan, key, targets)
        if not intact:
            state, reason = "mismatch", "原文、根目标或验收方式与接件时不符"
        elif goal and (
            goal["statement"] != item["statement"]
            or (scope and goal.get("source", "") != item.get("source", ""))
        ):
            state, reason = "mismatch", "目标与委托清单不符"
        status = "proved" if state == "done" else "pending"
        if state in ("blocked", "repair", "mismatch", "connect"):
            status = "blocked"
        if status == "pending" and key in jobs and jobs[key]["state"] == "rejected":
            reason = reason or jobs[key]["detail"]
        evidence = _evidence(plan, key) if state == "done" else {}
        if state == "blocked":
            evidence = _counterevidence(plan, key, targets)
            if evidence:
                status, reason = "refuted", "原声明的否定已核验，原目标保留。"
        header = targets.get(key, {}).get("header")
        entries.append(
            dict(item, status=status, plan_state=state, reason=reason, header=header, evidence=evidence)
        )
    tally = Counter(e["status"] for e in entries)
    complete = bool(entries) and plan.states[row["goal"]] == "done" and tally["proved"] == len(entries)
    note = latest(db, "delivery_note")
    fingerprint = digest(json.dumps(entries, sort_keys=True, ensure_ascii=False))
    current = (
        intact and note.get("counts") == dict(tally) and note.get("fingerprint", fingerprint) == fingerprint
    )
    return dict(
        id=db.id,
        state=row["state"],
        goal=row["goal"],
        scope=scope,
        items=entries,
        note=note.get("text") if current else None,
        fingerprint=fingerprint,
        counts=dict(tally),
        validation=plan.validation,
        project=str(project),
        plan=str(project / row["config"]["plan"]),
        all_proved=complete,
        accepted=complete and row["state"] == "completed",
        all_answered=bool(entries) and tally["proved"] + tally["refuted"] == len(entries),
    )


def managed_scopes(plan, root):
    """One identity per reachable task. A shared premise keeps all consumers."""
    from collections import deque

    scopes = {}
    todo = deque((item["goal"], 0, "") for item in selected(plan, root))
    while todo:
        key, level, parent = todo.popleft()
        if key in scopes:
            if parent and parent not in scopes[key]["parents"]:
                scopes[key]["parents"].append(parent)
            continue
        if key not in plan.goals or key in plan.retired:
            continue
        item = plan.goals[key]
        scopes[key] = dict(
            goal=key,
            level=level,
            parent=parent,
            parents=[parent] if parent else [],
            version=len(item.get("routes", [])) + 1,
        )
        for child in plan.premises(key):
            todo.append((child, level + 1, key))
    return scopes


def management_log(db, *, verified=None):
    """Resume from the journal, even when no model sessions are resident."""
    scopes, issues, handled = {}, {}, set()
    for row in db.rows("""SELECT kind,data FROM events
            WHERE kind IN ('manager_state','issue_opened','issue_handled','issue_resolved') ORDER BY id"""):
        item = json.loads(row["data"])
        goal = item["goal"]
        if row["kind"] == "manager_state":
            scopes[goal] = {k: item[k] for k in ("goal", "level", "version", "parent", "parents", "status")}
        elif row["kind"] == "issue_opened":
            handled.discard((goal, item["source"]))
            issues[goal, item["source"]] = {
                k: item[k] for k in ("goal", "source", "detail", "reopened") if k in item
            }
        else:
            key = goal, item["source"]
            issues.pop(key, None)
            if row["kind"] == "issue_handled":
                handled.add(key)
            else:
                handled.discard(key)
    if verified is not None:
        for goal, source in sorted(handled):
            if (
                goal not in verified.detached
                and source not in verified.detached
                and goal not in verified.retired
                and source not in verified.retired
                and verified.states.get(source) == "done"
                and verified.states.get(goal) == "done"
            ):
                db.event("issue_resolved", "system:verifier", goal=goal, source=source, action="verified")
    return scopes, list(issues.values())


def manager_context(db, project, key, *, reusable=False, plan=None):
    cfg = db.info()["config"]
    if cfg.get("management") != "layered" or key in cfg.get("fixed", []):
        return None
    plan = plan or Plan.load(project.plan)
    scopes = managed_scopes(plan, project.goal)
    scope = scopes.get(key)
    if not scope:
        return None
    if project.targets.get(key, {}).get("refutes"):
        scope["refutes"] = project.targets[key]["refutes"]
    item = plan.goals[key]
    _, issues = management_log(db)
    if reusable:
        if cfg.get("prior_proofs"):
            scope["prior_proofs"] = dict(list(cfg["prior_proofs"].items())[-60:])
        excluded, todo = set(), [key]
        while todo:
            current = todo.pop()
            if current not in excluded:
                excluded.add(current)
                todo.extend(plan.parents[current])
        # Do not let a long run of unrelated leaves evict the shared interfaces.
        candidates = [
            k
            for k in scopes
            if k in project.targets
            and k not in excluded
            and not project.targets[k].get("refutes")
            and plan.states[k] != "blocked"
        ]

        def relevance(k):
            return (
                plan.items[k].get("kind") == "definition",
                scopes[k]["level"] == 0,
                scopes[k]["parent"] == scope["parent"],
            )

        scope["reusable"] = [
            dict(
                id=k,
                decl=project.targets[k]["decl"],
                state=plan.states[k],
                kind=plan.items[k].get("kind", "claim"),
                statement=plan.items[k]["statement"][:100],
            )
            for k in sorted(candidates, key=relevance)[-60:]
        ]
    return dict(
        scope,
        issues=[i for i in issues if i["goal"] == key],
        previous=item.get("routes", [])[-2:],
        steps=item.get("steps", []),
        dependencies=[
            dict(id=k, statement=plan.items[k]["statement"], state=plan.states[k]) for k in plan.premises(key)
        ],
    )


def layered_frontier(db, project, report, pending, held, fixed, *, plan=None, slots=0, active=()):
    """Keep breadth priority, filling spare slots from frozen direct premises."""
    plan = plan or Plan.load(project.plan)
    scopes = managed_scopes(plan, project.goal)
    old, issues = management_log(db, verified=plan)
    parked = {j["goal"] for j in held}
    working = {j["goal"]: j["state"] for j in pending}
    ready = {t["id"]: t for t in report["ready"]}
    revisions = set()
    for issue in issues:
        goal, source = issue["goal"], issue["source"]
        # Cross-scope issues come from task.block. A resumed child no longer
        # calls for a new parent route. Keep self-directed Doctor feedback.
        if (
            goal not in scopes
            or plan.states[goal] == "done"
            or (
                source != goal
                and (source not in plan.premises(goal) or not plan.items[source].get("blocked"))
            )
        ):
            if goal in scopes and plan.states[goal] == "done" and plan.states.get(source) == "done":
                db.event("issue_resolved", "system:verifier", **issue, action="verified")
            else:
                db.event("issue_handled", **issue, action="route")
        elif goal not in fixed and not plan.goals[goal].get("blocked"):
            revisions.add(goal)
            if goal not in ready:
                ready[goal] = dict(
                    plan.goals[goal], id=goal, action="revise", parents=scopes[goal]["parents"]
                )

    # Traverse only open edges. A second eligible consumer may unlock a shared child.
    allowed = set()
    todo = project.scheduling_roots(plan)
    while todo:
        key = todo.pop()
        if key in allowed:
            continue
        allowed.add(key)
        node = plan.items[key]
        if node.get("blocked"):
            continue
        if key not in fixed and key in scopes:
            if key in revisions or (key not in parked and ready.get(key, {}).get("premises")):
                continue
            definitions = [
                k
                for k in plan.premises(key)
                if plan.items[k].get("kind") == "definition" and plan.states[k] != "done"
            ]
            if definitions:
                todo.extend(definitions)
                continue
        todo.extend(node.get("children", ()))

    # Only the ordinary conditional frontier can lend work. Its 'premises'
    # already exclude unfinished definitions, refutations and mutable headers.
    # Do not traverse the promoted nodes here, even with a very deep plan.
    early = {}
    if slots and plan.validation == "lean":
        occupied = set(active) | set(working)
        normal = (allowed & ready.keys()) - parked
        spare = slots - len(occupied | normal)
        if spare > 0:
            for parent in ready:
                if (
                    parent not in allowed
                    or parent in revisions
                    or parent in fixed
                    or working.get(parent) != "assigned"
                ):
                    continue
                for child in ready[parent].get("premises", ()):
                    if (
                        child in ready
                        and child in project.targets
                        and child not in allowed
                        and child not in occupied
                        and child not in parked
                        and child not in revisions
                        and ready[child]["action"] in ("prove", "compose")
                    ):
                        early.setdefault(child, parent)
            early = dict(list(early.items())[:spare])
            allowed.update(early)

    for key, scope in scopes.items():
        if key in fixed:
            continue
        if plan.states[key] == "done":
            status = "done"
        elif plan.goals[key].get("blocked"):
            status = "blocked"
        elif key in revisions or ready.get(key, {}).get("action") == "replan":
            status = "revising"
        elif key in working:
            status = "checking" if working[key] == "assigned" else "verifying"
        elif key in parked or key not in allowed or key not in ready:
            status = "waiting"
        else:
            status = "planning"
        state = dict(scope, status=status)
        if old.get(key) != state:
            db.event("manager_state", "manager:" + key, **state)
        if status in ("done", "blocked"):
            project.reopened_scopes.discard(key)
    for key, scope in old.items():
        if key not in scopes and scope["status"] != "abandoned":
            db.event("manager_state", "manager:" + key, **dict(scope, status="abandoned"))
            project.reopened_scopes.discard(key)

    return [
        dict(
            t,
            level=scopes.get(k, {}).get("level", 0),
            revising=k in revisions,
            **({"early_parent": early[k]} if k in early else {}),
        )
        # Already assigned early tasks keep their rank and advice. They
        # must not unlock another level while the parent is still active.
        for k, t in ready.items()
        if k in allowed or working.get(k) == "assigned"
    ]
