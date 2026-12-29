"""Grouping predeclared jobs for one Prover or one publication."""

from contextlib import ExitStack
from collections import defaultdict
from itertools import islice

from tenon.plan import Plan
from . import flash, model_view, role_models
from .declarations import ProofError, module_name, reject_commands, render
from .parallel import closed_claims, independent, proof_family
from .protocol import (
    LOOKUP_GUIDE,
    PROGRESS,
    PROGRESS_GUIDE,
    action,
    array,
    bounded_result,
    enum,
    obj,
    tool_actions,
)
from .scheduling import GROUP_CLAIMS, SingleProgress as SingleProgress, _stalled, diagnostic_excerpt
from .state import RunError, encode, task_scope
from .tools import validate


READS = {
    "file.list",
    "file.read",
    "file.search",
    "lean.search",
    "lean.definition",
    "lean.types",
    "source.read",
    "source.search",
}
SOLO_CLAIMS = 16
SOLO_CHARS = 28000


def weight(job, plan, targets):
    key = job["goal"]
    return len(encode([targets[key]["header"], job["instruction"], plan.items[key].get("statement", "")]))


def strategy_for(jobs, plan, targets, fixed):
    """Only a small, already specified scope can skip planning altogether."""
    if (
        len(fixed) <= SOLO_CLAIMS
        and all(j["goal"] in fixed for j in jobs)
        and len({j["workspace"] for j in jobs}) == 1
        and sum(weight(j, plan, targets) for j in jobs) <= SOLO_CHARS
    ):
        return "solo"
    return "grouped"


def frontier_limit(jobs, plan, targets):
    """Widen only a cheap, broad, single-workspace frontier of fixed declarations."""
    heights = {}
    width = shared = 0
    pending = {job["goal"] for job in jobs}
    for key in plan.order:
        if key not in pending:
            continue
        height = 1 + max((heights.get(k, 0) for k in plan.premises(key)), default=0)
        heights[key] = height
        width += height == 1
        shared += len(plan.parents.get(key, ())) > 1
    if width < 8 or width < 3 * max(heights.values()):
        return GROUP_CLAIMS
    largest = max(weight(job, plan, targets) for job in jobs)
    if largest > 720:
        return GROUP_CLAIMS
    # Shared facts amortize their context only when enough independent leaves remain.
    return 13 if width >= 16 and 8 * shared >= len(pending) and largest < 420 else 8


def partition(jobs, plan, targets, *, limit=GROUP_CLAIMS, chars=SOLO_CHARS // 2):
    """Pack adjacent claims bottom-up, then combine small siblings of the same parent.

    A shared child has exactly one owner. A cut edge stays a conditional premise.
    The size budget is a bound on the initial statements and instructions.
    """
    by_key = {job["goal"]: job for job in jobs}
    groups = {}
    sizes = {key: weight(job, plan, targets) for key, job in by_key.items()}

    def merge(key, other):
        left, right = groups[key], groups[other]
        if (
            left is right
            or by_key[key]["workspace"] != by_key[other]["workspace"]
            or len(left) + len(right) > limit
            or sum(sizes[k] for k in left + right) > chars
        ):
            return False
        left.extend(right)
        for k in right:
            groups[k] = left
        return True

    for key in plan.order:
        if key not in by_key:
            continue
        groups[key] = [key]
        children = [k for k in plan.premises(key) if k in groups]
        for child in sorted(children, key=lambda c: len(groups[c])):
            merge(key, child)

    # A Manager may have assigned only the leaves at this level.
    for parent in plan.order:
        if plan.items[parent].get("kind") == "group":
            continue
        anchor = None
        for key in plan.premises(parent):
            if key not in groups:
                continue
            if anchor is None or (groups[anchor] is not groups[key] and not merge(anchor, key)):
                anchor = key
    return [
        [by_key[k] for k in members]
        for key, members in groups.items()
        if key == members[0] and len(members) > 1
    ]


def compatible(job, targets):
    target = targets.get(job["goal"], {})
    return (
        job["agent"] == "prover:" + job["goal"]
        and target.get("workspace") == job["workspace"]
        and target.get("kind") != "definition"
        and not target.get("refutes")
        and not target.get("modules")
        and not target.get("core")
    )


def batches(jobs, plan):
    """Only pack complete local dependencies. Other proposals take the usual gate."""
    packed = defaultdict(dict)
    for job in jobs:
        if job["state"] == "delivered" and job["result"].get("joint"):
            packed[job["result"]["joint"]][job["goal"]] = job
    for members in packed.values():
        closed = {}
        for key in plan.order:
            if key in members and all(plan.states[c] == "done" or c in closed for c in plan.premises(key)):
                closed[key] = members[key]
        if len(closed) > 1:
            yield list(closed.values())


def publication(jobs, held, plan, targets, ready, limit):
    """Take an immediately available, dependency-closed prefix. The first job owns the turn."""
    first = jobs[0]
    if limit < 2 or plan.validation != "lean":
        return []
    workspace = first["workspace"]
    tasks = {t["id"]: t for t in ready if t["action"] in ("prove", "compose")}
    members, waiting, allowed = {}, {}, {}
    # Guarantee the oldest candidate a turn, then prefer shared prerequisites.
    rest = sorted(jobs[1:], key=lambda j: -len(plan.parents.get(j["goal"], ())))
    for job in (first, *rest, *held):
        key, result = job["goal"], job["result"]
        if (
            job["workspace"] != workspace
            or key not in tasks
            or key in members
            or not compatible(job, targets)
            or not result
            or not result.get("proof", "").strip()
            or any(
                result.get(k)
                for k in ("modules", "parts", "reuse", "joint", "stale", "alternative", "proposed_by")
            )
        ):
            continue
        if job["state"] == "delivered":
            if (
                tasks[key].get("premises")
                or any(plan.states[k] != "done" for k in plan.premises(key))
                or not result.get("base")
                or any(result.get(k) for k in ("premises", "condition_key", "core"))
            ):
                continue
        elif job["state"] != "conditional" or not result.get("condition_key"):
            continue
        members[key] = job
        waiting[key] = [k for k in plan.premises(key) if plan.states[k] != "done"]
        if job["state"] == "conditional":
            allowed[workspace, targets[key]["decl"]] = {
                module_name(t["file"]) for t in tasks[key].get("inputs", ())
            }
    if first["goal"] not in members or waiting[first["goal"]]:
        return []
    keys = [k for k, _ in islice(closed_claims(waiting, dict.fromkeys(members, workspace)), limit)]
    # Do not let a candidate acquire an implicit import or a conflicting reservation.
    if len(keys) < 2 or not independent([targets[k] for k in keys], allowed=allowed):
        return []
    return [members[k] for k in keys]


def preview_drafts(plan, targets, drafts):
    """Use real declaration names for a complete local chain, bind only at a cut."""
    named, pieces = set(), {}
    for key in plan.order:
        if key not in drafts:
            continue
        draft = drafts[key]
        if not draft["proof"].strip():
            continue
        if all(plan.states[c] == "done" or c in named for c in plan.premises(key)):
            target = targets[key]
            text = render(target, draft["proof"], required=True)[target["file"]]
            draft = dict(draft, named=True, text=text)
            named.add(key)
        pieces[key] = draft
    return pieces


def batch_request(overview, tools, result):
    choices = [
        action(
            "proof.batch",
            edits=array(obj(goal=str, proof=str)),
            mode=enum("save", "check", "submit", "handoff"),
        ),
        action("proof.read", goal=str),
        action("task.handoff"),
        *tool_actions(tools),
    ]
    payload = dict(result=result)
    if overview:
        payload.update(overview)
    prompt = (
        """你是一个负责整组命题的 Lean 4 Prover。只使用本轮提供的接口与资料，返回 JSON。
读全组声明，先规划共用结论。用 proof.batch 在一次回复中写多个目标，只写各自 := by 后的 tactic 正文，
首行不缩进。每项在独立文件中正式核验，必须实际引用列出的全部直接依赖。可先写父证明。
mode=save 只保存，check 合并试编译已有草稿并在全部写完且通过后提交，submit 直接送正式核验。
优先批量写并 check。诊断行号相对各自正文，0 表示声明。只传改动，其他项沿用草稿，可用 proof.read 取回。
组外未证前提在试编译中作为参数，引用请使用完整限定名，避免点记法。禁止改变声明、增加假设、占位或执行命令。
部分遇阻时用 mode=handoff 一并保存已完成的正文，或 task.handoff 交接已有草稿。message 简述困难和涉及的目标。
"""
        + LOOKUP_GUIDE
    )
    return prompt + (PROGRESS_GUIDE if overview else "") + encode(payload), obj(
        message=str, action={"anyOf": choices}, progress=PROGRESS
    )


class ProofBatch:
    """A transient view. The normal job, draft and thread tables own all durable state."""

    def __init__(self, supervisor, jobs):
        self.host = supervisor
        self.jobs = jobs
        self.lead = jobs[0]
        self.key = self.lead["goal"]
        self.name = self.lead["agent"]
        self.sessions = {}
        self.claims = {}
        self.drafts = {}
        self.interfaces = {}
        self.previous_errors = {}
        self.checked = {}
        self.mode = self.lead.get("proof_mode", supervisor.strategy)

    def _open(self, stack):
        h = self.host
        with h.project.preparing(h.queue, self.jobs):
            for job in self.jobs:
                key = job["goal"]
                built = h.project.build(key)
                if built:
                    h.db.event("background_built", goal=key, **built)
            folder = h.project._workspace(self.lead["workspace"])
            if not (folder / "lake-manifest.json").exists():
                h.project._run("lake", "env", "lean", "--version", cwd=folder)
        compact = flash.selected(h.db.home, role_models.selected(h.config, "prover"))
        self.compact = compact
        self.reads = flash.ProofReads(compact=compact)
        previews = {}
        if compact:
            with h.queue.read():
                available = h.project.checked_modules(self.lead["workspace"])
        for job in self.jobs:
            key = job["goal"]
            with task_scope("prove:" + key):
                session = stack.enter_context(h._session(job["agent"], job))
                session._queue = h.queue
                context = session.call("task.context")
                if compact:
                    context = flash.proof_inputs(
                        context, session.call, previews=previews, available=available
                    )
                target, task = context["target"], context["task"]
                self.drafts[key] = session.call("proof.read")
                if context.get("matching_statements") or any(
                    self.drafts[key].get(k) for k in ("parts", "modules", "reuse", "deferred")
                ):
                    # A resumed task with private helpers needs its full editor.
                    # Leave all assignments intact and regroup on the next pass.
                    h.individual.add(key)
                    return False
                self.sessions[key] = session
                self.claims[key] = dict(
                    statement=task["statement"],
                    instruction=job["instruction"],
                    header=target["header"],
                    requires=task.get("children", []),
                )
                if context.get("preset_candidates"):
                    self.claims[key]["preset_candidates"] = context["preset_candidates"]
                    self.claims[key]["preset_hint"] = context["preset_hint"]
                for field in ("context", "suffix"):
                    if target.get(field):
                        self.claims[key][field] = target[field]
                self.interfaces.update(context["interfaces"])
        self.interfaces = {k: v for k, v in self.interfaces.items() if k not in self.claims}
        self.tools = [t for t in self.sessions[self.key].tools() if t["name"] in READS]
        return True

    def _overview(self):
        overview = dict(
            claims=self.claims,
            interfaces=self.interfaces,
            drafts={k: d["proof"] for k, d in self.drafts.items() if d["proof"]},
        )
        stale = [key for key, d in self.drafts.items() if d["stale"]]
        if stale:
            overview["refresh_required"] = stale
        feedback = list(dict.fromkeys(j["detail"] for j in self.jobs if j.get("result") and j.get("detail")))
        if feedback:
            if self.compact:
                feedback = [flash.verification_feedback(item) for item in feedback]
            overview["feedback"] = "\n".join(feedback)[:6000]
        if self.previous_errors:
            overview["errors"] = bounded_result("proof.batch", self.previous_errors)["result"]
        return overview

    def _refresh_drafts(self):
        """Do not keep retrying an obsolete LSP snapshot after a sibling commits."""
        h = self.host
        with h.queue.read():
            changed = [k for k, d in self.drafts.items() if d["base"] != h.project.base(k)]
        for key in changed:
            with task_scope("prove:" + key):
                self.drafts[key] = self.sessions[key].call("proof.read")
        stale = [k for k, d in self.drafts.items() if d["stale"]]
        if stale:
            raise RunError("依赖已更新，请核对并重交这些正文：" + "、".join(stale))

    def _edit(self, edits):
        seen = set()
        for item in edits:
            key, proof = item["goal"], item["proof"]
            if key not in self.sessions or key in seen or not proof.strip():
                raise RunError("请检查目标范围、重复 ID 和空证明")
            validate("proof.edit", dict(revision=self.drafts[key]["revision"], proof=proof))
            seen.add(key)
            reject_commands(proof, body=True)
        for item in edits:
            key = item["goal"]
            with task_scope("prove:" + key):
                draft = self.sessions[key]._model_call(
                    "proof.edit", revision=self.drafts[key]["revision"], proof=item["proof"]
                )
                self.drafts[key] = draft

    def _check(self):
        h = self.host
        session = self.sessions[self.key]
        ws = self.lead["workspace"]

        def bases():
            with h.queue.read():
                return {k: h.project.base(k) for k in self.drafts}

        with h.queue.read():
            folder = h.project._workspace(ws)
            initial = {k: d["base"] for k, d in self.drafts.items()}
            pieces = preview_drafts(Plan.load(h.project.plan), h.project.targets, self.drafts)
            timing = {}
            h.db.event(
                "batch_checking",
                self.name,
                goal=self.key,
                job=self.lead["id"],
                role="prover",
                actor_type="llm",
                actor=self.name,
            )
            with h.queue.checking(session._lean, (ws, "draft"), timing=timing):
                report = session._lean.check_batch(folder, pieces, revision=(initial, bases))
        errors = report.pop("errors")
        general = errors.pop(None, [])
        checked = report.pop("checked")
        h.db.event(
            "batch_checked",
            self.name,
            goal=self.key,
            goals=checked,
            failed=list(errors),
            job=self.lead["id"],
            role="prover",
            actor_type="llm",
            actor=self.name,
            **timing,
            **report,
        )
        delta = {k: v[:4] for k, v in errors.items() if v != self.previous_errors.get(k)}
        fixed = [k for k in self.previous_errors if k in checked and k not in errors]
        self.previous_errors = errors
        self.checked = {
            key: self.drafts[key]["revision"] for key in checked if not general and key not in errors
        }
        return dict(
            ok=report["ok"],
            missing=[k for k in self.claims if k not in checked],
            fixed=fixed,
            unchanged=[k for k in errors if k not in delta],
            imports=general[:3],
            errors=delta,
        )

    def _deliver(self, message, jobs):
        results = {}
        for job in jobs:
            key = job["goal"]
            d = self.drafts[key]
            if not d["proof"].strip() or d["stale"]:
                raise RunError(f"{key} 需要补全或更新草稿")
            if d.get("parts") or d.get("modules") or d.get("reuse"):
                raise RunError("包含辅助模块的目标需要单独交接")
            reject_commands(d["proof"], body=True)
            results[key] = dict(
                proof=d["proof"],
                message=message,
                base=d["base"],
                revision=d["revision"],
                parts=[],
                premises=self.host.project.premises(key),
                joint=jobs[0]["id"],
                proof_mode=self.mode,
                joint_attempt=(job.get("result") or {}).get("joint_attempt", 0),
            )
        self.host.db.deliver_batch(jobs, results, message)

    def _handoff(self, reason, detail, *, just_checked=False):
        """Transfer drafts, never a verdict. Clean previews still go through the formal gate."""
        h = self.host
        if not just_checked and any(d["proof"].strip() for d in self.drafts.values()):
            try:
                self._refresh_drafts()
                self._check()
            except (ProofError, RunError) as exc:
                detail += " " + str(exc)[-500:]
                self.checked.clear()
        with h.queue.commit():
            clean, remaining = [], []
            for job in self.jobs:
                key = job["goal"]
                d = self.drafts[key]
                if (
                    self.checked.get(key) == d["revision"]
                    and not d["stale"]
                    and d["base"] == h.project.base(key)
                ):
                    clean.append(job)
                else:
                    remaining.append(job)
            if clean:
                self._deliver("已完成的草稿送独立核验", clean)
            if remaining:
                errors = [
                    f"{k} · {diagnostic_excerpt(v[0]['message'])}"
                    for k, v in self.previous_errors.items()
                    if v
                ]
                h.release_batch(
                    remaining,
                    "\n".join([detail, *errors])[:4000],
                    reason=reason,
                    preserved=[j["goal"] for j in clean],
                )

    def run(self):
        h = self.host
        with task_scope("prove:" + self.key), h.agents.proof_session(self.name), ExitStack() as stack:
            if not self._open(stack):
                return
            h.db.event(
                "proof_batch",
                self.name,
                goal=self.key,
                goals=list(self.claims),
                mode=self.mode,
                job=self.lead["id"],
                role="prover",
                actor_type="llm",
                actor=self.name,
            )
            result = None
            reuse = None
            if h.branch_context and not self.lead.get("result"):
                with h.queue.read():
                    plan = Plan.load(h.project.plan)
                    families = [proof_family(plan, key) for key in self.claims]
                reuse = (self.lead, *(set.union(*s) - self.claims.keys() for s in zip(*families)))

            def refresh(*, continuation=False):
                request = batch_request(None if continuation else self._overview(), self.tools, result)
                return self.reads.prepare(request, snapshot=not continuation)

            priority = min(j.get("priority", 3) for j in self.jobs)
            stalled = volume = repeats = 0
            last_failure = None
            best = (0, 0)
            while True:
                h.control.checkpoint()
                if h.strategy == "auto" and _stalled(stalled, volume):
                    self._handoff("stalled", f"连续 {stalled} 次请求未增加有效草稿")
                    return
                request = refresh(continuation=result is not None)
                reply = h.agents.turn(
                    self.name,
                    self.key,
                    request,
                    proving=True,
                    refresh=refresh,
                    members=self.claims,
                    reuse=reuse,
                    priority=priority if result is None else min(priority, 2),
                )
                reuse = None
                h._feedback(self.name, self.key, reply, job=self.lead["id"])
                act, message = reply["action"], reply["message"].strip()
                kind = act["kind"]
                if kind != "proof.batch":
                    self.reads.observe(kind)
                stalled += 1
                volume += len(request[0]) + len(encode(act))
                try:
                    if kind == "proof.batch":
                        edits = act["edits"]
                        if self.compact:
                            edits = [dict(e, proof=flash.align_tactics(e["proof"])) for e in edits]
                        self._edit(edits)
                        if edits:
                            self.reads.observe(kind)
                        if act["mode"] == "handoff":
                            self._handoff("requested", message)
                            return
                        self._refresh_drafts()
                        if act["mode"] == "check":
                            check = self._check()
                            # _check replaces this map. Compare full diagnostics,
                            # not the common prefix of two local contexts.
                            failure = self.previous_errors
                            repeats = repeats + 1 if failure and failure == last_failure else 1
                            last_failure = failure
                            if (
                                h.strategy == "auto"
                                and failure
                                and repeats >= h.policy.review_limit(h.config["attempts"])
                            ):
                                self._handoff("diagnostics", "试编译反复出现相同错误", just_checked=True)
                                return
                            result = bounded_result(kind, model_view.check_view(check, lazy=self.compact))
                        else:
                            result = dict(saved=[k for k, d in self.drafts.items() if d["proof"]])
                        if act["mode"] == "submit" or (
                            act["mode"] == "check" and check["ok"] and not check["missing"]
                        ):
                            with h.queue.read():
                                self._deliver(message, self.jobs)
                            return
                        progress = (len(self.checked), sum(bool(d["proof"]) for d in self.drafts.values()))
                        if progress > best:
                            stalled = volume = 0
                            best = progress
                    elif kind == "proof.read":
                        key = act["goal"]
                        if key not in self.drafts:
                            raise RunError("目标不在本组")
                        result = dict(goal=key, proof=self.drafts[key]["proof"])
                    elif kind == "task.handoff":
                        self._handoff("requested", message)
                        return
                    elif kind in READS:
                        args = {k: v for k, v in act.items() if k != "kind"}
                        session = self.sessions[self.key]
                        value = (
                            self.reads.lookup(session, args)
                            if self.compact and kind == "lean.search"
                            else session._model_call(kind, **args)
                        )
                        if not self.compact and kind == "lean.search":
                            value = model_view.search_view(value)
                        result = bounded_result(kind, value)
                    else:
                        raise RunError("未知的整组证明操作")
                except (ProofError, RunError) as exc:
                    result = dict(error=str(exc)[-3000:])
