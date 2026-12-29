"""Run-local mandate. Owner selects deliverables; only the plan supplies evidence."""

from collections import Counter
import hashlib
import json
import re

from tenon.plan import ID, Plan, WorkspaceEvidence

from .declarations import _DECL, _masked, _signature_parts, outputs, source_header
from .proof import META, ProofError, inside, negative_check, read
from .preset_hints import candidates as preset_candidates
from .state import RunError, record


_STATEMENT = re.compile(
    r"\\begin\s*\{(?:theorem|thm|lemma|lem|proposition|prop|corollary|cor|conjecture)\*?\}", re.I
)


_BROKEN = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f\ufffd]")


# Only inspect TeX spans for JSON escapes that decode into legal whitespace.
# A real line break, or a literal escape inside code, must survive unchanged.
_MATH = re.compile(r"\$\$[^$]*\$\$|(?<!\\)\$[^$]*\$|\\\(.+?\\\)|\\\[.+?\\\]", re.S)
_ESCAPE = re.compile(
    r"\n(?:otin|exists|eq?|abla|ot)\b|\t(?:ext(?:rm|bf|it)?|imes|frac|o|heta)\b|\r(?:ight|angle|ho)\b"
)


def readable_math(text):
    """Preserve valid spans. Never reconstruct a corrupted operator by guessing."""
    warning = "〔公式转义异常，请重新生成〕"
    if not isinstance(text, str) or not re.search(r"[\x00-\x1f\x7f-\x9f\ufffd]", text):
        return text

    def check(match):
        raw = match[0]
        return warning if _BROKEN.search(raw) or _ESCAPE.search(raw) else raw

    return _BROKEN.sub(warning, _MATH.sub(check, text))


def validate_math_text(text):
    if isinstance(text, str) and (
        _BROKEN.search(text)
        or (
            ("\n" in text or "\t" in text or "\r" in text)
            and any(_ESCAPE.search(m[0]) for m in _MATH.finditer(text))
        )
    ):
        raise RunError("文本含损坏字符，请对照原文并检查公式转义")
    return text


def missing_explanations(request, note):
    """Flag literal boundary cases absent from the prose. Never grade a Lean proof here."""
    if not isinstance(request, str) or not isinstance(note, str) or not request or not note:
        return []

    def normalize(s):
        return re.sub(
            r"\s+", "", s.replace(r"\le", "≤").replace(r"\ge", "≥").replace("<=", "≤").replace(">=", "≥")
        )

    text = normalize(note)
    missing = []
    for part in re.split(r"[。；\n.!?]", request):
        if not re.search(r"解释|说明|讨论|explain|discuss", part, re.I):
            continue
        for expression in re.findall(
            r"[A-Za-z]\w{0,24}\s*(?:<=|>=|\\le|\\ge|[<>≤≥])\s*[A-Za-z0-9]+", part, re.ASCII
        ):
            term = normalize(expression)
            if term not in text and term not in missing:
                missing.append(term)
    return missing[:5]


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def latest(db, kind):
    rows = db.rows("SELECT data FROM events WHERE kind=? ORDER BY id DESC LIMIT 1", (kind,))
    return json.loads(rows[0]["data"]) if rows else {}


def mandate(db):
    return latest(db, "commission").get("scope")


def matches_rules(scope, config, goal, validation):
    """The accepted terms cannot be changed by editing the active plan."""
    return (
        isinstance(scope, dict)
        and scope.get("root") == goal
        and scope.get("validation") == validation
        and scope.get("document") == config.get("document")
        and (
            "revision_contract" not in config or scope.get("revision_contract") == config["revision_contract"]
        )
    )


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
        validate_math_text(statement)
        if not isinstance(key, str) or len(key) > 100 or not ID.fullmatch(key) or key in seen:
            raise RunError("目标 ID 不合法、重复或与根重名")
        if (
            not isinstance(statement, str)
            or not statement.strip()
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
    """Only fill missing positions. A reused ID must never override a new statement."""
    if not doc or not isinstance(request, str):
        return entries
    missing = [
        entry
        for entry in entries
        if isinstance(entry, dict) and entry.get("start") == 0 and entry.get("end") == 0
    ]
    if not missing:
        return entries
    from .revisions import _archive

    request_hash = digest(request)
    archived = []
    for revision in db.info()["config"].get("revisions", []):
        folder = _archive(db, revision["version"], revision.get("archive", ""))
        path = inside(folder, "scope.json")
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError, TypeError):
            continue
        if (
            isinstance(data, dict)
            and data.get("document") == doc
            and data.get("request_sha256") == request_hash
        ):
            archived.extend(data.get("items", []))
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
            restored.append(dict(entry, start=matches[0]["start"], end=matches[0]["end"]))
        else:
            restored.append(entry)
    return restored


def proof_source(plan, goal, ref, decl, mode, version):
    """Resolve a historical declaration against current workspace evidence."""
    try:
        root = inside(plan.path.parent, ref.partition("#")[0])
        ws, node = plan._resolve(ref)
        ready = ws.readiness(node.id, reviewed=plan.validation == "reviewed")[0]
        if node.lean_decl_name != decl or ready != "done":
            raise ValueError
        path = inside(root, node.lean_file)
        with path.open(encoding="utf-8") as handle:
            header = source_header(handle.read(2 * 1024 * 1024), decl)
        if not header:
            raise ValueError
    except (ValueError, OSError, KeyError, TypeError, ProofError) as exc:
        raise RunError(f"无法核对历史声明 {goal}，请检查原证明与核验记录") from exc
    return dict(
        goal=goal,
        proof=ref,
        decl=decl,
        mode=mode,
        version=version,
        header=header,
        header_hash=node.header_hash,
        file=node.lean_file,
    )


def revision_contract(db, config):
    """Legacy checkpoints have proof references but no archived goal tree."""
    if "revision_contract" in config:
        return config["revision_contract"]
    prior = config.get("prior_proofs")
    if not prior:
        return None
    refs = dict.fromkeys(re.findall(r"\[\[claim:([\w.-]+)\]\]", config.get("request") or ""))
    if not refs:
        return None
    plan = Plan.load(db.project / config["plan"])
    sources = []
    for key in refs:
        matches = [ref for ref in prior if ref.partition("#")[2] == key]
        if len(matches) == 1:
            ref = matches[0]
            sources.append(proof_source(plan, key, ref, prior[ref], "prefer", config["revision"] - 1))
    return dict(sources=sources, single=False) if sources else None


def retained_root(root, kept, targets):
    """A sibling negation check is evidence, never an extra deliverable."""
    children = [k for k in root.get("children", []) if not targets.get(k, {}).get("refutes")]
    return children == [i["goal"] for i in kept]


def assign(db, project, actor, *, items, assumptions, instruction):
    validate_math_text(assumptions)
    validate_math_text(instruction)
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
    contract = revision_contract(db, config)
    if config.get("inventory"):
        kept = config.get("retained", [])
        if not retained_root(root, kept, project.targets) or root.get("kind") != "group":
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
        if contract:
            reserved = {s["goal"] for s in contract["sources"]}
            if any(i["goal"] in reserved for i in items):
                raise RunError("历史依据与新目标不能共用 ID，请为新结论另取名称")
            if contract["single"] and (kept or len(items) != 1):
                raise RunError("修订要求合并为一个新定理，旧结论只能作为依赖")
            if not items and any(s["mode"] in ("required", "direct") for s in contract["sources"]):
                raise RunError("指定复用时须交付调用原声明的新结论")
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
    # Keep the paper's identity with the immutable inventory, independent
    # of later planning roles and which declarations happen to be reused.
    from .source import paper_claims

    paper = paper_claims(db.path, doc, items)
    for item in items:
        if item["goal"] in paper:
            item["paper"] = paper[item["goal"]]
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
        stop="核验完成、长期无实质进展、复查后无可执行操作而暂停、用户暂停或停止、需要用户决策、预算耗尽",
    )
    if contract:
        scope["revision_contract"] = contract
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
        and retained_root(plan[project.goal], retained, project.targets)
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
        **({"mathlib_refs": status.mathlib} if status.mathlib else {}),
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


def _deliverables(plan, goal, targets):
    """Scheduling siblings are not additional commissioned claims."""
    items = selected(plan, goal)
    keys = {item["goal"] for item in items}

    def sibling(key):
        target = targets.get(key, {})
        origin = target.get("refutes")
        if not (
            origin in keys and key == origin + "-refutation" and origin in targets
            and plan.items[origin].get("blocked")
        ):
            return False
        try:
            expected = negative_check(targets[origin], (targets.get(c) for c in plan.premises(key)))
        except ProofError:
            return False
        return target == dict(expected, refutes=origin)

    return [item for item in items if not sibling(item["goal"])]


def _counterevidence(plan, key, targets):
    """Do not infer falsity from failure, an agent note, or a task name."""
    alternative = key + "-refutation"
    if (
        not plan.items.get(key, {}).get("blocked")
        or plan.states.get(alternative) != "done"
        or not recorded_negation(plan.items, key, targets)
    ):
        return {}
    # Apply the same frozen-source boundary as ProofProject.refutations.
    check = targets[alternative]
    try:
        _, node = plan._resolve(plan.items[alternative]["proof"])
        source = inside(inside(plan.path.parent, check["workspace"]), check["file"])
        if (
            node.lean_file != check["file"]
            or node.lean_decl_name != check["decl"]
            or not source.read_text(encoding="utf-8").startswith(check["header"].rstrip() + "\n")
        ):
            return {}
    except (ProofError, OSError, ValueError):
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


def _reuse(plan, entries, config, contract):
    """Trace actual references from new outputs only, not plan edges or import text."""
    old = {x["goal"] for x in config.get("retained", [])}
    new = [e for e in entries if e["goal"] not in old]
    if contract["single"] and (old or len(new) != 1):
        return [], "合并委托需要且仅需要一个新定理"
    direct, reached = set(), set()
    for item in new:
        ref = item["evidence"].get("proof")
        if item["status"] != "proved" or not ref:
            continue
        if contract["single"] and ref in config.get("prior_proofs", {}):
            return [], "合并后的定理不能直接绑定原声明"
        ws, node = plan._resolve(ref)
        workspace = ref.partition("#")[0]
        for key in ws.closure(node.id, actual=True):
            row = ws.states[key]
            uses = {(workspace + "#" + k, ws.nodes[k].header_hash) for k in row.direct or ()}
            uses.update((row.external or {}).items())
            reached.update(uses)
            if key == node.id:
                direct.update(uses)
    checks, errors = [], []
    for src in contract["sources"]:
        decl, mode, ref = src["decl"], src["mode"], src["proof"]
        signatures = {(k, src["header_hash"]) for k in (ref, decl)}
        hit = "direct" if direct & signatures else "indirect" if reached & signatures else "unused"
        same = any(e["evidence"].get("proof") == ref for e in new)
        if hit != "unused":
            ws, node = plan._resolve(ref)
            if (
                node.lean_decl_name != decl
                or node.header_hash != src["header_hash"]
                or ws.readiness(node.id, reviewed=plan.validation == "reviewed")[0] != "done"
            ):
                errors.append(f"历史声明已变化或失效 {decl}")
        if mode == "exclude" and (same or hit != "unused"):
            errors.append(f"使用了已排除的声明 {decl}")
        elif mode == "direct" and hit != "direct":
            errors.append(f"未直接调用指定声明 {decl}")
        elif mode == "required" and hit == "unused":
            errors.append(f"未复用指定声明 {decl}")
        checks.append(dict(goal=src["goal"], decl=decl, mode=mode, usage=hit))
    return checks, "，".join(errors)


def delivery_fingerprint(entries, checks):
    """Retain the original fingerprint for commissions without reuse evidence."""
    return digest(json.dumps([entries, checks] if checks else entries, sort_keys=True, ensure_ascii=False))


def delivery(db, *, route_review=None):
    """Produce a new per-item view, including work which has never been assigned."""
    row = db.info()
    project = db.project
    plan = Plan.load(project / row["config"]["plan"])
    scope = mandate(db)
    intact = not scope or (
        matches_rules(scope, row["config"], row["goal"], plan.validation)
        and scope["document"] == document(db)
    )
    inventory = row["config"].get("inventory")
    targets = read(project / META)["targets"]
    items = scope["items"] if scope else ([] if inventory else _deliverables(plan, row["goal"], targets))
    jobs = {r["goal"]: r for r in db.rows("SELECT goal,state,detail FROM jobs ORDER BY id")}
    if route_review is not None:
        from .route_review import trace

        route_review.extend(trace(db, plan, row["goal"], targets, jobs, document(db)))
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
    checks, reuse_error = [], ""
    contract = scope and scope.get("revision_contract")
    if complete and contract:
        checks, reuse_error = _reuse(plan, entries, row["config"], contract)
        complete = not reuse_error
    # A resumed run can stop again with identical counts and proof fingerprints.
    # Only a note written in this run belongs to the current delivery.
    recent = db.rows(
        "SELECT kind,data FROM events WHERE kind IN ('start','delivery_note') ORDER BY id DESC LIMIT 1"
    )
    note = json.loads(recent[0]["data"]) if recent and recent[0]["kind"] == "delivery_note" else {}
    fingerprint = delivery_fingerprint(entries, checks)
    current = (
        intact and note.get("counts") == dict(tally) and note.get("fingerprint", fingerprint) == fingerprint
    )
    return dict(
        id=db.id,
        state=row["state"],
        goal=row["goal"],
        scope=scope,
        items=entries,
        reuse=checks,
        reuse_error=reuse_error,
        note=note.get("text") if current else None,
        fingerprint=fingerprint,
        counts=dict(tally),
        validation=plan.validation,
        project=str(project),
        plan=str(project / row["config"]["plan"]),
        all_proved=complete,
        accepted=complete and row["state"] == "completed",
        **({"delivery_epoch": row["progress"]["delivery_epoch"]}
           if row["state"] in ("blocked", "paused") and row.get("progress", {}).get("delivery_epoch") else {}),
        all_answered=not reuse_error and bool(entries) and tally["proved"] + tally["refuted"] == len(entries),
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
    for row in db.rows("""SELECT kind,agent,data FROM events
            WHERE kind IN ('manager_state','issue_opened','issue_handled','issue_resolved') ORDER BY id"""):
        item = json.loads(row["data"])
        goal = item["goal"]
        if row["kind"] == "manager_state":
            scopes[goal] = {k: item[k] for k in ("goal", "level", "version", "parent", "parents", "status")}
        elif row["kind"] == "issue_opened":
            handled.discard((goal, item["source"]))
            issues[goal, item["source"]] = {
                k: item[k]
                for k in ("goal", "source", "detail", "reopened", "unused", "category")
                if k in item
            }
            if row["agent"] == "system:scheduler" and item.get("reopened") and item.get("inherited"):
                issues[goal, item["source"]]["inherited"] = True
            if (
                row["agent"] == "system:scheduler" and item.get("reopened") and goal == item["source"]
                and isinstance(item.get("recovery"), dict)
            ):
                issues[goal, goal]["recovery"] = item["recovery"]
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


def _statement_shape(header, name):
    """A conservative textual search key. Lean still resolves notation and types."""
    command = _DECL.match(header)
    if not command or command["name"] != name or not header.startswith(("theorem ", "lemma ")):
        return None
    tail = header[command.end() :].strip()
    if "«" in tail or _masked(tail) != tail or re.search(r"\blet\b", tail):
        return None
    try:
        _signature_parts(tail)
    except ProofError:
        return None
    return tuple(tail.split())


def matching_statements(project, key, cfg, plan):
    """Suggest local interfaces, without binding a goal or importing proof bodies."""
    target = project.targets.get(key)
    if (
        not target
        or target.get("refutes")
        or key in cfg.get("fixed", ())
        or plan.states.get(key) not in ("split", "prove", "compose")
    ):
        return {}
    name = target["decl"]
    header = source_header(target["header"], name)
    shape = header and _statement_shape(header, name)
    if not shape:
        return {}
    workspace = target["workspace"]
    root = project._workspace(workspace)
    prior = cfg.get("prior_proofs", {})
    contract = {s["proof"]: s for s in (cfg.get("revision_contract") or {}).get("sources", ())}
    excluded = {r for r, s in contract.items() if s["mode"] == "exclude"}
    current = project.checked_modules(workspace, plan=plan)
    if not current and not prior:
        return {}
    reserved = {part["decl"] for t in project.targets.values() for part in outputs(t)}
    try:
        ws = plan.projects.get(workspace)
        if ws is None:
            # No current goal need be bound after a revision.
            if not any(ref.startswith(workspace + "#") for ref in prior):
                return {}
            ws = WorkspaceEvidence(root)
    except (ValueError, OSError, KeyError, TypeError, ProofError):
        return {}
    matches = {}
    for k, node in ws.nodes.items():
        ref, decl = f"{workspace}#{k}", node.lean_decl_name
        if (
            not decl
            or decl == name
            or ref in excluded
            or k.startswith("core:")
            or node.kind not in ("lemma", "theorem")
            or ws.states[k].status != "fully_verified"
            or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", node.lean_file or "")
            or (ref in contract and contract[ref].get("header_hash", node.header_hash) != node.header_hash)
        ):
            continue
        if decl in current:
            owner = k if k in project.targets else node.parent_id
            if (
                not owner
                or owner not in project.targets
                or owner in plan.retired
                or project.targets[owner].get("refutes")
                or not plan.contains(project.goal, owner)
            ):
                continue
        elif k in project.targets or decl in reserved or prior.get(ref) != decl:
            continue

        # Avoid repeatedly opening every historical module or traversing
        # its closure. A cached shape can only discard a non-match.
        stamp = (workspace, node.lean_file, decl, node.header_hash)
        if node.header_hash and project.statement_shapes.get(stamp, shape) != shape:
            continue
        try:
            with inside(root, node.lean_file).open(encoding="utf-8") as source:
                header = source_header(source.read(65536), decl)
        except (OSError, ValueError, ProofError):
            continue
        found = header and _statement_shape(header, decl)
        if node.header_hash:
            project.statement_shapes[stamp] = found
        if (
            found != shape
            or ws.readiness(k, reviewed=plan.validation == "reviewed")[0] != "done"
            or (excluded and any(f"{workspace}#{dep}" in excluded for dep in ws.closure(k)))
        ):
            continue
        # Only main goals use their task ID. Support lemmas have their own
        # reference and must never select the owner's (different) theorem.
        matches[k if k in project.targets else ref] = decl
        if len(matches) == 3:
            break
    return matches


def prior_dependencies(project, key, cfg, text):
    """Resolve only named candidates in this target's workspace, never grant a binding."""
    target = project.targets.get(key)
    prior = cfg.get("prior_proofs")
    if not target or not prior or target.get("refutes") or key in cfg.get("fixed", ()):
        return {}
    workspace = target["workspace"]
    words = set(re.findall(r"[\w']+(?:\.[\w']+)*", text))
    excluded = {
        src["proof"]
        for src in (cfg.get("revision_contract") or {}).get("sources", ())
        if src["mode"] == "exclude"
    }
    names = {
        decl
        for ref, decl in prior.items()
        if ref.partition("#")[0] == workspace
        and ref not in excluded
        and (decl in words or decl.rsplit(".", 1)[-1] in words or ref.partition("#")[2] in words)
    }
    if not names:
        return {}
    return {
        item["ref"]: name
        for name, item in project._historical_modules(workspace, names, hints=True).items()
        if name in names and prior.get(item["ref"]) == name and item["ref"] not in excluded
    }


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
    active = [i for i in issues if i["goal"] == key]
    if reusable:
        scope.update(preset_candidates(project, key, cfg, plan))
        matches = matching_statements(project, key, cfg, plan)
        if matches:
            scope["matching_statements"] = matches
            scope["reuse_hint"] = (
                "已有声明的参数和结论文本相同。先核对导入和类型，可让 Prover 用 leanblock.use "
                "按全名调用。若选为直接依赖，route.reuse 填对应键，仍须实际调用所有直接依赖。"
            )
        contract = (cfg.get("revision_contract") or {}).get("sources", ())
        if cfg.get("prior_proofs") or contract:
            prior = cfg.get("prior_proofs", {})
            from .prior_index import ranked

            candidates = ranked(prior, cfg, item, key)
            for ref in matches:
                if ref in prior:
                    candidates[ref] = candidates.pop(ref)
            if active and prior:
                named = prior_dependencies(project, key, cfg, " ".join(i["detail"] for i in active))
                if named:
                    for ref in named:
                        candidates.pop(ref)
                    candidates.update(named)
                    scope["reuse_hint"] = (
                        "无待证前提时可派工，在指令中写声明全名，Prover 用 leanblock.use 按需调用。"
                        "若列为直接依赖，route.reuse 填 prior_proofs 中的工作区#节点，须实际调用。"
                    )
            # Keep explicit sources and relevant names inside the ordinary window.
            for src in contract:
                candidates.pop(src["proof"], None)
            pinned = {src["proof"]: src["decl"] for src in contract if src["mode"] != "exclude"}
            candidates.update(pinned)
            scope["prior_proofs"] = dict(list(candidates.items())[-max(60, len(pinned)) :])
            if len(candidates) > len(scope["prior_proofs"]):
                scope["prior_count"] = len(candidates)
            if contract:
                scope["reuse"] = [dict(goal=s["goal"], decl=s["decl"], mode=s["mode"]) for s in contract]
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
                k in matches,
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
    for issue in active:
        if issue.get("unused"):
            issue["guidance"] = "复核实际调用。可仅保留有用的已证分支，不能省去指定调用。"
        elif issue.get("category") in ("premise", "definition"):
            issue["guidance"] = "核查原声明。确有缺陷时 block 交回全部调用方，否定须独立核验。"
        elif issue.get("category") in ("statement", "commission"):
            issue["guidance"] = "对照委托和原文。需改变原意时上报并等待用户确认，禁止自行改题。"
    return dict(
        scope,
        issues=active,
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
                and (
                    source not in plan.premises(goal)
                    or not plan.items[source].get("blocked")
                    and not (issue.get("inherited") and plan.states.get(source) == "blocked")
                )
            )
        ):
            if goal in scopes and plan.states[goal] == "done" and plan.states.get(source) == "done":
                db.event("issue_resolved", "system:verifier", **issue, action="verified")
            else:
                db.event("issue_handled", **issue, action="route")
        elif (
            goal == source and not issue.get("reopened")
            and goal in report.get("composition_wait", ())
        ):
            # Keep an unacknowledged parent issue for the eventual composition.
            # It must not mask the only work that can satisfy the wait.
            continue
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
