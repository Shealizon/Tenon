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


def _stalls(db, goal_filter=None):
    """Only report decisions that were actually applied. A stale suggestion is not a failure."""
    decisions, stops = {}, {}
    repaired = False
    for row in db.rows(
        """SELECT id,kind,data FROM events
                        WHERE (kind IN ('doctor_decision','doctor_applied')
                               AND (? IS NULL OR agent='doctor:' || ?)) OR
                        (kind='repaired' AND json_extract(data,'$.resource')='mathlib') ORDER BY id""",
        (goal_filter, goal_filter),
    ):
        if row["kind"] == "repaired":
            repaired = True
            decisions.clear()
            continue
        data = json.loads(row["data"])
        key = data.get("goal"), data.get("fingerprint")
        if not all(key):
            continue
        if row["kind"] == "doctor_decision":
            decisions[key] = data
        elif data.get("decision") == "stop":
            decision = decisions.pop(key, {})
            detail = decision.get("detail") or "相同接口经 Doctor 复查仍受阻"
            if decision and decision.get("decision") != "stop":
                detail = "此前建议未能解除阻塞。原建议为 " + detail
            if data.get("reason") == "invalid_output":
                detail = "模型回复未通过协议校验。" + data.get("diagnostic", "") + " " + detail
            stops.setdefault(key, (row["id"], detail, data.get("reason"), repaired))
    if goal_filter is None:
        yield from _unreviewed(db, {goal for goal, _ in stops})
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
    for (goal, signature), (event, detail, reason, fixed) in stops.items():
        if failed and not fixed and mathlib_block(detail):
            group.append((event, goal))
            continue
        timeout = reason == "caller_timeout"
        if reason == "invalid_output":
            yield dict(
                category="workflow",
                priority="P2",
                goal=goal,
                fingerprint="stop:" + signature,
                title="模型回复格式异常 · " + goal[:160],
                detail=detail,
                evidence=f"项目 {db.id}，目标 {goal}，Doctor 停止事件 #{event}。",
                suggestion="对照当前动作的字段约束和重试记录，检查模型输出协议及上下文。",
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
