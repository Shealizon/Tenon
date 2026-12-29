"""Local reporting boundary. The proof journal never contains feedback records or dispositions."""

import hashlib
import json
import re

from . import feedback
from .recovery import MISSING_MATHLIB, mathlib_block
from .state import now


def _unreviewed(db, reviewed):
    """Only unfinished, current interfaces with compiler evidence can bypass Doctor."""
    from .proof import META, ProofError, ProofProject, draft_base, inside

    state = db.info()["state"]
    if state not in ("blocked", "paused", "failed") or not (db.project / META).is_file():
        return
    rows = db.rows("""SELECT id,goal,detail,json_extract(result,'$.base') AS base,
                   json_extract(result,'$.incident') AS incident, json_extract(result,'$.outcome') AS outcome
                   FROM jobs WHERE id IN (SELECT max(id) FROM jobs GROUP BY goal) AND state='rejected'""")
    if not rows:
        return
    try:
        project = ProofProject.open(db.project, recover=False)
        plan = project.load_plan()
    except (OSError, ProofError):
        return  # A pending or unreadable checkpoint cannot establish a current interface.

    def load(workspace, file):
        path = inside(project._workspace(workspace), file)
        return path.read_bytes() if path.is_file() else None

    drafts = {c["name"] for c in db.rows("PRAGMA table_info(drafts)")}
    for row in rows:
        goal, base = row["goal"], row["base"]
        target = project.targets.get(goal)
        if (
            not base
            or not target
            or goal in reviewed
            or goal in plan.detached
            or goal in plan.retired
            or goal not in plan.goals
            or not plan.contains(project.goal, goal)
            or plan.items[goal].get("proof")
        ):
            continue
        # Do not treat the last handoff's model text as compiler output.
        previous = db.rows(
            """SELECT id,detail,json_extract(result,'$.outcome') AS outcome FROM jobs
               WHERE goal=? AND id<? AND state='rejected' AND json_extract(result,'$.base')=?
               ORDER BY id DESC LIMIT 1""",
            (goal, row["id"], base),
        )
        if not plan.items[goal].get("blocked") and not previous:
            continue  # A deliberate pause after one rejection is not a stall.
        attempt = previous[0] if previous and row["outcome"] == "handoff" else row
        incident = json.loads(row["incident"]) if row["incident"] else {}
        if not incident and {"task", "diagnostics", "revision", "base"} <= drafts:
            checks = db.rows(
                """SELECT diagnostics FROM drafts WHERE task=? AND base=?
                       AND json_extract(diagnostics,'$.base')=base AND json_extract(diagnostics,'$.task')=task
                       AND json_extract(diagnostics,'$.revision')=revision""",
                (goal, base),
            )
            if checks and checks[0]["diagnostics"]:
                check = json.loads(checks[0]["diagnostics"])
                if check.get("ok") is False:
                    incident = check.get("interface_error") or {}
        module = re.search(
            r"(?m)^error: unknown module [`']([\w.]+\.(?:Block|TenonCore)[0-9a-f]{16,24})[`']",
            attempt["detail"] or "",
        )
        if (
            module
            and (attempt["detail"] or "").startswith(("tenon verify failed", "tenon lake failed"))
            and not attempt["outcome"]
        ):
            row = attempt
            title, detail = "Lean 模块加载失败", "Lake 无法加载生成的模块 " + module[1]
        elif (
            incident.get("first_error")
            and incident.get("error")
            and incident.get("interface")
            == hashlib.sha256((target["header"].rstrip() + "\n").encode()).hexdigest()
        ):
            title = "Lean 声明检查失败"
            detail = f"声明第 {incident['first_error'][0]} 行未通过检查。{incident['error'][:400]}"
        else:
            continue

        # Blocking adds a status field after the failed check. All actual proof inputs must still match.
        goals = plan.goals.copy()
        goals[goal] = {k: v for k, v in goals[goal].items() if k != "blocked"}
        if draft_base(goal, goals, target, target, load) != base:
            continue
        yield dict(
            category="bug",
            priority="P1",
            goal=goal,
            fingerprint="interface:" + base,
            title=title + " · " + goal[:160],
            detail=detail,
            evidence=f"项目 {db.id}，目标 {goal}，任务 #{row['id']}，接口 {base[:12]}。",
            suggestion="核对 Lake 库名、导入路径及声明环境，修正后用原候选重新核验。",
        )


def review_context(goal, evidence, *, caller=False, targets=None, revision=None):
    """Only machine facts. Never derive an audit result from Doctor's prose."""
    from tenon.kernel_gate import DISCARDED_REFERENCE, STANDARD, lean_errors

    history = evidence.get("previous") or ()
    ctx = {}
    if evidence.get("refutes"):
        ctx["negative_check"] = True
    if caller:
        ctx["caller_wait"] = True
    if reports := evidence.get("blocked_dependencies"):
        sources = list(dict.fromkeys(r["source"] for r in reports))
        available = evidence.get("interfaces", {})
        ctx["waiting"] = len(sources)
        if caller and (pending := {r["source"] for r in reports if r.get("pending_check") is True}):
            ctx["pending_checks"] = len(pending)
        ctx["missing_interfaces"] = sum(not available.get(k) for k in sources)
        if type(revision) is int and revision > 0:
            ctx["revision"] = revision
        # Do not compare truncated excerpts, and never store declarations in a review.
        items = []
        for key in sources[:4]:
            if not isinstance(key, str) or len(key) > 160 or not key.isprintable():
                continue
            item = {"source": key, "shown": bool(available.get(key))}
            if targets is not None and (header := targets.get(key, {}).get("header")):
                item["header_id"] = hashlib.sha256(header.encode()).hexdigest()
            items.append(item)
        if items:
            ctx["reports"] = items
    if history:
        latest = history[0]
        if latest.get("outcome") in ("handoff", "lemma", "failed", "interface"):
            ctx["last_outcome"] = latest["outcome"]
        for name in ("id", "revision"):
            if type(latest.get(name)) is int:
                ctx["last_" + name] = latest[name]
        detail = latest.get("detail") or ""
        if (latest.get("outcome") not in ("handoff", "lemma")
                and detail.startswith("tenon verify failed (") and not any(lean_errors(detail))):
            # The CLI also prints an aggregate for the entire batch. Attribute
            # only the gate's node-specific friction to this goal.
            findings = [part.removeprefix(f"{goal} ") for line in detail.splitlines()
                        for part in line.split("。") if part.startswith(f"{goal} ")]
            if any(part.startswith(DISCARDED_REFERENCE) for part in findings):
                ctx["unused_dependency"] = True
            if any(part.startswith("未允许的公理 ") for part in findings):
                ctx["nonstandard_axioms"] = True
            if ctx.get("unused_dependency") or ctx.get("nonstandard_axioms"):
                ctx["allowed_axioms"] = sorted(STANDARD)
    return ctx


def _review_report(data, request, previous):
    """Classify applied stops. Older versions may have only the applied flags."""
    facts = request.get("review")
    facts = facts if isinstance(facts, dict) else {}
    waiting = all(data.get(k) is True for k in ("caller_review", "dependency_review", "idle"))
    notes = []
    title = advice = ""
    if waiting:
        title = "调用方等待依赖复核"
        if previous and previous[1].get("revision") != facts.get("revision"):
            previous = None
        if previous:
            notes.append(f"上次调用方复查事件 #{previous[0]}。")
        count = facts.get("waiting")
        if type(count) is int:
            then = previous[1].get("waiting") if previous else None
            if type(then) is int and then != count:
                notes.append(f"待核对的直接依赖从 {then} 项变为 {count} 项。")
            else:
                notes.append(f"待核对的直接依赖 {count} 项。")
        pending = facts.get("pending_checks")
        if type(pending) is int and type(count) is int and 0 < pending <= count:
            notes.append(f"其中 {pending} 项原命题与其否定检查均未完成。本次只复查调用关系，未产生核验结论。")
        if type(facts.get("missing_interfaces")) is int and facts["missing_interfaces"]:
            notes.append(f"其中 {facts['missing_interfaces']} 项缺少接口。")

        def reports(snapshot):
            rows = snapshot.get("reports")
            if not isinstance(rows, list):
                return {}
            return {r["source"]: r for r in rows[:4]
                    if isinstance(r, dict) and isinstance(r.get("source"), str)}

        current = reports(facts)
        prior = reports(previous[1]) if previous else {}
        if current:
            notes.append("仅列本次纳入诊断的回报。")
            for key, row in current.items():
                header = row.get("header_id")
                old = prior.get(key, {}).get("header_id")
                label = "已展示接口" if row.get("shown") else "缺少接口"
                if header and old:
                    label += "，声明未变" if header == old else "，声明有变化"
                notes.append(f"{key}（{label}）。")
            absent = sorted(prior.keys() - current.keys())
            if absent:
                notes.append("本次未再列出 " + "、".join(absent) + "，不据此判断已验收。")
        advice = "核对同一版本的依赖回报、声明和调用要求。缺少依据时保持待核对，不能从转述推断接口失配。"
    if facts.get("negative_check") is True:
        title = "否定检查未完成"
        notes.append("本次停止未产生有效反证，原结论仍须独立核验。")
        advice = "分别核对最后一次检查、交回原因及正式核验记录。只在有新依据时复查。"
    if facts.get("unused_dependency") is True:
        notes.append("核验器报告登记依赖未实际使用。")
        if facts.get("allowed_axioms"):
            from tenon.kernel_gate import STANDARD

            notes.append("允许项仅作说明，包括 " + "、".join(sorted(STANDARD)) + "。")
        advice = "核对当前输入的真实引用与登记项。允许的标准公理仅作信息展示。"
        title = title or "登记依赖未实际使用"
    if facts.get("nonstandard_axioms") is True:
        notes.append("核验器另有未允许的公理记录。")
    if not title and facts.get("nonstandard_axioms") is True:
        title, advice = "公理审计未通过", "核对核验器列出的未允许项和引用来源。"
    if not title:
        return None
    attempts = request.get("attempts")
    if type(attempts) is int and attempts >= 0:
        notes.append(f"本次诊断附有 {attempts} 条退回记录。")
    if type(facts.get("last_id")) is int:
        label = "交回" if facts.get("last_outcome") == "handoff" else "退回"
        revision = facts.get("last_revision")
        version = f"（稿件 v{revision}）" if type(revision) is int else ""
        notes.append(f"最近{label}记录 #{facts['last_id']}{version}。")
    return title, "".join(notes), advice


def _stalls(db, goal_filter=None):
    """Only report decisions that were actually applied. A stale suggestion is not a failure."""
    decisions, stops, requests, waits = {}, {}, {}, {}
    repaired = False
    for row in db.rows(
        """SELECT id,kind,data FROM events
                        WHERE (kind IN ('doctor_requested','doctor_decision','doctor_applied')
                               AND (? IS NULL OR agent='doctor:' || ?)) OR
                        kind='commission' OR
                        (kind='repaired' AND json_extract(data,'$.resource')='mathlib') ORDER BY id""",
        (goal_filter, goal_filter),
    ):
        if row["kind"] in ("repaired", "commission"):
            repaired = repaired or row["kind"] == "repaired"
            decisions.clear()
            requests.clear()
            waits.clear()
            continue
        data = json.loads(row["data"])
        key = data.get("goal"), data.get("fingerprint")
        if not all(key):
            continue
        if row["kind"] == "doctor_requested":
            requests[key] = data
            decisions.pop(key, None)
        elif row["kind"] == "doctor_decision":
            decisions[key] = data
        elif data.get("decision") == "stop":
            decision = decisions.pop(key, {})
            request = requests.pop(key, {})
            # A malformed advisory response is published as a conservative stop.
            # It is not a review of the waiting interface. Preserve explicit
            # primary failures (e.g. a downstream timeout) and older receipts.
            if not data.get("reason") and (
                data.get("invalid") is True
                or (decision.get("invalid") is True and decision.get("decision") == "stop")
            ):
                detail = "诊断回复的决定不在允许范围内，或缺少有效说明。系统保留原状态，未形成有效诊断意见。"
                stops.setdefault((*key, True), (row["id"], detail, "invalid_advice", repaired, None))
                continue
            report = _review_report(data, request, waits.get(key[0]))
            if (all(data.get(k) is True for k in ("caller_review", "dependency_review", "idle"))
                    and data.get("reason") not in ("invalid_output", "caller_timeout")):
                facts = request.get("review")
                waits[key[0]] = (row["id"], facts if isinstance(facts, dict) else {})
            detail = decision.get("detail") or "相同接口经 Doctor 复查仍受阻"
            if decision and decision.get("decision") != "stop":
                detail = "此前建议未能解除阻塞。原建议为 " + detail
            if data.get("reason") == "invalid_output":
                detail = "模型回复未通过协议校验。" + data.get("diagnostic", "") + " " + detail
            stops.setdefault((*key, False), (row["id"], detail, data.get("reason"), repaired, report))
        else:
            requests.pop(key, None)
            if decisions.get(key, {}).get("invalid") is True:
                decisions.pop(key, None)
    if goal_filter is None:
        yield from _unreviewed(db, {key[0] for key in stops})
    if not stops:
        return
    # Collapse propagated import errors across parents and siblings. Require a real compiler
    # diagnostic, not just a mention of Mathlib in an instruction or in the model's answer.
    failed = db.rows(
        """SELECT id,goal FROM jobs WHERE state='rejected'
                        AND instr(detail,?)>0 ORDER BY id""",
        (MISSING_MATHLIB,),
    )
    group = []
    for (goal, signature, invalid_advice), (event, detail, reason, fixed, report) in stops.items():
        if reason not in ("invalid_output", "caller_timeout") and failed and not fixed and mathlib_block(detail):
            group.append((event, goal))
            continue
        timeout = reason == "caller_timeout"
        if invalid_advice or reason == "invalid_output":
            yield dict(
                category="workflow",
                priority="P2",
                goal=goal,
                fingerprint=("invalid-advice:" if invalid_advice else "stop:") + signature,
                title=("诊断回复格式异常 · " if invalid_advice else "模型回复格式异常 · ") + goal[:160],
                detail=detail,
                evidence=f"项目 {db.id}，目标 {goal}，Doctor 停止事件 #{event}。",
                suggestion=("核对本次诊断请求允许的决定和说明字段。不能用无效回复推断依赖或核验结果。"
                            if invalid_advice else "对照当前动作的字段约束和重试记录，检查模型输出协议及上下文。"),
            )
            continue
        if report and not timeout:
            title, facts, advice = report
            yield dict(
                category="workflow", priority="P2", goal=goal, fingerprint="stop:" + signature,
                title=title + " · " + goal[:160],
                detail=facts + ("\n诊断意见（供复核）\n" + detail if detail else ""),
                evidence=f"项目 {db.id}，目标 {goal}，停止事件 #{event}，接口 {signature[:12]}。",
                suggestion=advice,
            )
            continue
        yield dict(
            category="performance" if timeout else "workflow",
            priority="P2",
            goal=goal,
            fingerprint="stop:" + signature,
            title=("下游调用超时 · " if timeout else "Doctor 无可用恢复方案 · ") + goal[:160],
            detail=detail,
            evidence=f"项目 {db.id}，目标 {goal}，Doctor 停止事件 #{event}，接口 {signature[:12]}。",
            suggestion=(
                "用相同的下游调用代码复测心跳开销，保留原核验标准。"
                if timeout
                else "对照该目标的首个错误及最近一次重试，确认环境、声明或证明路线是否需要调整。"
            ),
        )
    if group:
        affected = list(dict.fromkeys(f["goal"] for f in failed))
        jobs = "、".join(str(f["id"]) for f in failed[:20])
        ids = "、".join(str(e) for e, _ in group[:20])
        yield dict(
            category="bug",
            priority="P1",
            goal="",
            fingerprint="lake:missing-mathlib",
            title="独立核验无法导入 Mathlib",
            detail=f"{len(affected)} 个目标的核验在导入 Mathlib 时失败。请先检查工作区的锁定依赖。",
            evidence=f"任务 {jobs}，Lean 报错 unknown module prefix 'Mathlib'。"
            f"Doctor 停止事件 {ids}。受影响的目标包括 " + "、".join(affected[:20]),
            suggestion="在该工作区复查 import Mathlib。补齐同工具链的锁定依赖，原样重验已提交的候选。",
        )


def collect_stalls(db, goal=None):
    return [
        feedback.submit(db.home, run=db.id, source="doctor", **issue)["id"] for issue in _stalls(db, goal)
    ]


def evaluate(db, review, *, reports=None):
    """Evaluate a terminal snapshot or a locally requested snapshot. No model or project edits."""
    from .assessment import analyze

    if reports is None:
        reports = collect_stalls(db)
    result = analyze(db, review)
    reports = list(reports)
    for issue in result["findings"]:
        item = feedback.submit(db.home, run=db.id, source="assessment", **issue)
        reports.append(item["id"])
    data = dict(run=db.id, evaluated_at=now(), metrics=result["metrics"], feedback_ids=reports)
    feedback.save_assessment(db.home, db.id, data)
    return data


def finish_run(db, review):
    reports = collect_stalls(db)
    if review["state"] in ("blocked", "failed", "completed") and db.info()["config"].get(
        "evaluate_on_completion"
    ):
        evaluate(db, review, reports=reports)
