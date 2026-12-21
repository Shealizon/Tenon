"""Local reporting boundary. The proof journal never contains feedback records or dispositions."""

import json

from . import feedback
from .recovery import MISSING_MATHLIB, mathlib_block
from .state import now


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
