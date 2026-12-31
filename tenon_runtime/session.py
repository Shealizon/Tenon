"""One role, one run, one checked path for all task tools."""

from contextlib import nullcontext
import hashlib
import json
import secrets
from time import monotonic

from tenon.plan import WorkspaceEvidence

from . import draft_history, draft_intent, heartbeat, model_view
from .stagnation import acceptance_fields
from .state import archive_handoff, model_receipt, preserve_legacy_handoffs, record
from .declarations import (
    StaleCandidate,
    conditional_location,
    mentions_removed,
    module_imports,
    new_block,
    preview,
    reject_commands,
    render,
    source_header,
)
from .editor_wait import DiagnosticUnavailable
from .lean import LeanInputsChanged, LeanTools
from .parallel import ToolQueue, conflicts, dispatch_conflicts, proposal_interfaces
from .proof import (
    ProofError,
    ProofProject,
    RouteBusy,
    UnavailableReuse,
    VerificationLimit,
    inside,
    preview_imports,
    read,
)
from .report import save_review
from .roles import Roles
from .scheduling import review_errors, unfinished_proof
from .scope import assign, delivery, manager_context, mandate, matching_statements, prior_dependencies
from .source import source_lookup
from .preset_hints import candidates as preset_candidates
from .state import FINISHED, LIVE, Journal, RunError, attributed, encode, home_path, now
from .tools import BLOCK_TOOLS, TOOLS, independent_read, validate


# The supervisor holds the writer lock for its lifetime. An independent client
# must also hold that lock for every change of the plan or candidate, and for
# any Lake/LSP operation that might populate caches.
_ADMIN = {"actor.register", "role.grant", "role.revoke", "role.list", "run.control", "decision.resolve"}
_LEAN = {"lean.check", "lean.goals", "lean.definition", "lean.types"}
_RUN_ONLY = _ADMIN | {"log.query", "role.tools"}
_FILE = {"file.list", "file.read", "file.search", "lean.search"} | _LEAN


class DispatchWait(RunError):
    """Another job still occupies a resource. Return to the live frontier."""


# Stable, located elaboration errors. Missing modules, timeouts and resource
# failures may disappear without any edit to the candidate.
ELABORATION_ERRORS = (
    "unexpected token",
    "unexpected identifier",
    "failed to synthesize",
    "Type mismatch",
    "Application type mismatch",
    "Function expected",
    "Unknown identifier",
    "Unknown constant",
)


def _interface_error(project, task, target, premises, text, first_line, check):
    """Map the actual preview's first error back to the registered declaration."""
    first = min(
        (
            d
            for d in review_errors(check.get("diagnostics", ()), first_line)
            if 0 < d.get("line", 0) < first_line and not unfinished_proof(d.get("message", ""))
        ),
        key=lambda d: (d["line"], d.get("column") or 1),
        default=None,
    )
    if not first or target.get("modules"):
        return
    line, col = first["line"], first.get("column") or 1
    header = "".join(text.splitlines(keepends=True)[: first_line - 1])
    imports = sorted(module_imports(header))
    message = first["message"]
    module = next(
        (
            m
            for m in sorted(imports, key=len, reverse=True)
            if m in message or m.replace(".", "/") + ".olean" in message
        ),
        None,
    )
    args = preview_imports(project.targets, read(project.plan)["goals"], task) if premises else {}
    origin = conditional_location(
        target,
        [project.targets[p] for p in premises],
        line,
        col,
        expected=header,
        module=module if "module" in message or ".olean" in message else None,
        **args,
    )
    return dict(
        first_error=[line, col],
        interface=hashlib.sha256(header.encode()).hexdigest(),
        imports=imports,
        location=origin,
        error=message[:800],
    )


def probe_status(result):
    if result.get("interface_error"):
        return "error"
    if any(d.get("message", "").lstrip().startswith("unsolved goals") for d in result.get("diagnostics", ())):
        return "open"
    return "unknown"


def _result_stats(name, args, result):
    """Record costs and result shape, never raw queries, tokens or manuscript text."""
    encoded = encode(result)
    data = dict(result_bytes=len(encoded.encode("utf8")))
    if isinstance(result, dict):
        stats = result["check"] if name == "proof.edit" and args.get("check") else result
        if isinstance(stats.get("duration_ms"), (float, int)):
            data["engine_ms"] = stats["duration_ms"]
        if isinstance(result.get("matches"), list):
            data["returned"] = len(result["matches"])
        if name == "lean.search":
            data["terms"] = len(args["queries"]) if "queries" in args else 1
            if "results" in result:
                data["returned"] = sum(len(x["matches"]) for x in result["results"])
            data["view"] = args.get("view", "text")
        elif name == "lean.definition":
            data["view"] = args.get("mode", "type")
        elif name == "lean.types":
            data.update(terms=len(args["names"]), returned=sum("type" in x for x in result["results"]))
        elif name == "task.context":
            data["view"] = args.get("view", "full")
        elif name == "source.read":
            if result.get("source") == "paper.tex" and result.get("version"):
                # Retain only the ranges actually returned. A label lookup may
                # describe a proof whose text was not requested on this page.
                spans = []
                for n, _ in result.get("excerpt", ()):
                    if spans and n == spans[-1][1] + 1:
                        spans[-1][1] = n
                    else:
                        spans.append([n, n])
                data["source_ranges"] = dict(version=result["version"], lines=spans,
                                             proof=result.get("proof", []))
            data["view"] = (
                "label"
                if args.get("label")
                else "section"
                if args.get("section")
                else "outline"
                if result.get("outline")
                else "lines"
            )
        data["truncated"] = bool(result.get("truncated"))
    return data


class DraftChanged(RunError):
    """A failed compare-and-set. Disclose version metadata only."""

    def __init__(self, reason, draft, base, *changed):
        self.current = {k: draft.get(k) for k in ("revision", "author", "updated")}
        self.current.update(base=base, stale=draft.get("base") not in (None, base), changed=list(changed))
        super().__init__(f"{reason}（当前草稿版本 {draft['revision']}）")


def _connect(db, name, role, token, channel):
    roles = Roles(db)
    try:
        return roles, roles.authenticate(name, role, token)
    except RunError:
        # Unauthenticated names, tokens and argument strings are untrusted.
        db.event(
            "authentication_denied",
            actor="unknown",
            actor_type="unknown",
            role="unknown",
            channel=channel,
            run_id=db.id,
            outcome="denied",
        )
        raise


class Session:
    """Use Session.open(...), then call(tool, task=..., **parameters).

    The session retains only a sealed identity and its own optional Lean
    server. Project state and permissions are resolved for every request.
    """

    def __init__(
        self, roles, actor, *, task=None, workspace=None, project=None, channel="python", cancel=None
    ):
        self.roles = roles
        self.db = roles.journal
        self.actor = actor
        self.task = task
        self.workspace = workspace
        self._project = project
        self._channel = channel
        self._closed = False
        config = self.db.info()["config"]
        self._revision = config.get("revision", 1)
        self._timeout = config.get("lean_timeout", 300)
        self._paper = config.get("input") == "paper"
        self._lean = LeanTools(timeout=self._timeout, cancel=cancel)
        self._queue = None
        self._outer_wait_ms = 0
        self._edit_source = None
        self._lean_timing = {}
        self._submission = None
        self._bundle = self._bundle_page = self._taking = None
        self._reading_bundle = False
        self._submitter = None
        self._route_idle = frozenset()
        self._route_reads = {}
        self._route_committed = False

    @classmethod
    def open(cls, run_id=None, *, home=None, actor=None, role=None, token=None, task=None, workspace=None):
        db = Journal.select(home_path(home), run_id)
        return cls(*_connect(db, actor, role, token, "python"), task=task, workspace=workspace)

    @classmethod
    def _cli(cls, db, *, actor=None, role=None, token=None):
        return cls(*_connect(db, actor, role, token, "cli"), channel="cli")

    @classmethod
    def _internal(cls, db, project, name, job=None, *, cancel=None):
        roles = Roles(db)
        actor = roles.internal(name, job)
        return cls(
            roles,
            actor,
            task=job and job["goal"],
            workspace=job and job["workspace"],
            project=project,
            channel="codex" if actor.kind == "llm" else "runtime",
            cancel=cancel,
        )

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self):
        self._forget_bundle()
        self._closed = True
        self._lean.close()
        if self._queue:
            self._queue.forget(self._lean)

    def _assign_batch(self, jobs, *, automatic=False, hints=None):
        """Only the supervisor can grant several isolated jobs in one workspace."""
        if self._closed or self._project is None or self.actor.role != "manager":
            raise RunError("内部批量派工需要 Manager 会话")
        pending = self.db.pending()
        if not jobs or any(
            len({j[k] for j in jobs}) != len(jobs) or {j[k] for j in jobs}.intersection(j[k] for j in pending)
            for k in ("agent", "goal")
        ):
            raise RunError("批量分工的任务和执行者必须唯一")
        plan, frontier = self._project.frontier()
        tasks = frontier["ready"]
        ready = {t["id"] for t in tasks if t["action"] in ("prove", "compose")}
        ready -= {row["goal"] for row in self.db.conditions()}
        deferred = self.deferred_drafts(self.db, tasks)
        config = self.db.info()["config"]
        traces = []
        for job in jobs:
            task, ws = job["goal"], job["workspace"]
            args = dict(agent=job["agent"], instruction=job["instruction"])
            self._authorize(self._project, "task.assign", task, ws, args, plan=plan)
            validate("task.assign", args)
            if (
                task not in ready
                or task not in self._project.targets
                or not self.roles.can_prove(job["agent"], task, ws)
            ):
                raise RunError("只能将可领取且已固定声明的任务分配给有权限的执行者")
            if task in deferred:
                raise DispatchWait("原辅助稿已保留，待前提完成后再派工")
            matches = matching_statements(self._project, task, config, plan)
            preset = preset_candidates(self._project, task, config, plan)
            traces.append(
                dict(
                    run_id=self.db.id,
                    call_id=secrets.token_hex(12),
                    actor="system:scheduler" if automatic else self.actor.name,
                    actor_type="system" if automatic else self.actor.kind,
                    role=self.actor.role,
                    task=task,
                    tool="task.assign",
                    channel="runtime" if automatic else self._channel,
                    **({"matching_statements": matches} if matches else {}),
                    **({"preset_candidates": [v["decl"] for v in preset["preset_candidates"]]} if preset else {}),
                    **({"early_parent": job["early_parent"]} if automatic and "early_parent" in job else {}),
                )
            )
        goals = [j["goal"] for j in jobs]
        conflict = next(
            dispatch_conflicts(
                self._project.targets,
                tasks,
                goals,
                pending,
                proposed=proposal_interfaces(self._project, pending),
            ),
            None,
        )
        if conflict:
            key, other, kind, resource = conflict
            if other in goals:
                raise RunError(f"{key} 与 {other} 的 {kind} {resource} 冲突，不能同时派工")
            raise DispatchWait(f"{key} 等待 {other} 交接 {kind} {resource}")
        return self.db.assign(jobs, traces=traces, hints=hints)

    def tools(self, *, task=None, workspace=None):
        return self.call("role.tools", task=task, workspace=workspace)

    def _authorize(self, project, tool, task, workspace, args, *, plan=None):
        # Resolve the *actual* resource, including implicit targets and refs,
        # before checking a grant. A caller cannot relabel another workspace.
        bound = None
        if task is not None and tool != "role.revoke":
            plan = plan or project.load_plan()
            if not isinstance(task, str) or not plan.contains(project.goal, task):
                scoped = self.actor.name.startswith(("director:", "manager:"))
                if not (
                    self.actor.role == "manager"
                    and tool == "task.context"
                    and args.get("view") == "interfaces"
                    and (not scoped or plan.contains(project.goal, self.actor.name.partition(":")[2]))
                    and isinstance(task, str)
                    and task in project.targets
                    and task in project.archived_targets(plan)
                ):
                    resource = str(task)[:100]
                    raise RunError(f"{tool} 请求的任务 {resource} 未登记或不在当前范围内")
            target = project.targets.get(task)
            if target:
                bound = target["workspace"]
            else:
                ref = plan.items[task].get("proof")
                if ref:
                    bound = ref.partition("#")[0]
        if tool == "plan.bind" and isinstance(args.get("ref"), str):
            bound = args["ref"].partition("#")[0]
        if bound and workspace is not None and workspace != bound:
            raise RunError("工作区与实际任务不匹配")
        workspace = bound or workspace
        if workspace is None and (tool in _FILE or tool == "proof.declare"):
            if len(project.workspaces) != 1:
                raise RunError("请指定一个工作区")
            workspace = project.workspaces[0]
        if workspace is not None and tool != "role.revoke" and workspace not in project.workspaces:
            raise RunError("工作区不属于本轮")
        self.roles.authorize(self.actor, tool, task=task, workspace=workspace)
        if tool == "plan.bind" and isinstance(args.get("ref"), str):
            self._check_reference(project, plan, args["ref"])
        if tool in ("task.refute", "plan.replan", "plan.route"):
            if not self.actor.name.startswith(("director:", "manager:")) and (
                "",
                "",
            ) not in self.roles.scopes(self.actor):
                raise RunError("另建检验需要整轮 Manager 权限")
            if task in self.db.info()["config"].get("fixed", []):
                raise RunError("不能改动预设模板的任务结构")
        if tool in ("plan.split", "plan.replan", "plan.route") and isinstance(args.get("children"), list):
            new = {c["id"] for c in args["children"] if isinstance(c, dict) and isinstance(c.get("id"), str)}
            for ref in args["children"]:
                if tool == "plan.route" and isinstance(ref, dict) and isinstance(ref.get("uses"), list):
                    for key in ref["uses"]:
                        if isinstance(key, str) and key not in new:
                            self._authorize(
                                project, "task.context", key, None, {"view": "interfaces"}, plan=plan
                            )
                if isinstance(ref, str):
                    if "#" in ref:
                        self.roles.authorize(self.actor, tool, task=task, workspace=ref.partition("#")[0])
                        self._check_reference(project, plan, ref)
                    elif tool == "plan.route":
                        try:
                            self._authorize(
                                project, "task.context", ref, None, {"view": "interfaces"}, plan=plan
                            )
                        except RunError:
                            if ref not in plan.items and ref not in project.targets:
                                found = prior_dependencies(project, task, self.db.info()["config"], ref)
                                if len(found) == 1:
                                    link, decl = next(iter(found.items()))
                                    raise RunError(
                                        f"历史依赖请在 route.reuse 填 {link}，或直接派工让 Prover "
                                        f"用 leanblock.use 调用 {decl}。仅保留实际调用。"
                                    ) from None
                            raise
                    else:
                        self._authorize(project, "plan.show", ref, None, {}, plan=plan)
        if task is None and workspace and tool in ("plan.show", "plan.next", "plan.check", "verify.status"):
            raise RunError("按工作区查询计划时请同时指定任务")
        return workspace

    def call(self, name, /, *, task=None, workspace=None, **args):
        """Return JSON-compatible data. No method accepts caller identity as input."""
        origin = "automatic" if self._project is not None else "direct"
        return self._call(name, origin, task=task, workspace=workspace, **args)

    def _model_call(self, name, /, **args):
        return self._call(name, "model", **args)

    def _preview_proof(self, draft, proof):
        """Trial of an unsaved main body, bound to the Prover's current read."""
        if (
            not self._project or self.actor.role != "prover" or not self.actor.job_id
            or self._taking or self._submission or not self.task or not self.workspace
            or draft.get("task") != self.task or draft.get("workspace") != self.workspace
            or type(draft.get("revision")) is not int or draft["revision"] < 0
            or not draft.get("base") or draft.get("deferred") or draft.get("stale")
        ):
            raise RunError("当前分工或草稿不可临时试检，请先回读并核对输入")
        return self._call("lean.check", "model", (draft["revision"], draft["base"]), proof=proof)

    def _preview_assignment(self, task, workspace):
        job = self._check_assignment(task, workspace)
        if (
            not job or job["id"] != self.actor.job_id or job["state"] != "assigned"
            or job["workspace"] != workspace or task != self.task or workspace != self.workspace
        ):
            raise RunError("仅当前分工可临时试检本项正文")

    def _call(self, name, origin, trial=None, /, *, task=None, workspace=None, **args):
        # A continuation consumes its handle before invoking the underlying tool.
        self._forget_bundle()
        if self._closed:
            raise RunError("会话已关闭")
        task = self.task if task is None else task
        if (
            name == "reference.acquire"
            and task is None
            and self.actor.name.startswith(("manager:", "director:"))
        ):
            task = self.actor.name.partition(":")[2]
        workspace = self.workspace if workspace is None else workspace
        for key in ("grant", "as_role"):
            if args.get(key) == "director":
                args[key] = "manager"
        spec = TOOLS.get(name) if isinstance(name, str) else None
        actor = self.actor
        call_id = secrets.token_hex(12)
        trace = dict(
            run_id=self.db.id,
            call_id=call_id,
            actor=actor.name,
            actor_type=actor.kind,
            role=actor.role,
            task=task if isinstance(task, str) else None,
            tool=name if spec else "unknown",
            channel=self._channel,
        )
        details = dict(
            workspace=workspace if isinstance(workspace, str) else None,
            origin=origin,
            outer_wait_ms=self._outer_wait_ms,
        )
        self._outer_wait_ms = 0
        if origin == "model":
            details.update(model_receipt(self.db.id, actor.name))
            if type(args.get("revision")) is int:
                details["requested_revision"] = args["revision"]
            if type(self._revision) is int:
                details["commission_revision"] = self._revision
        if actor.job_id is not None:
            details["job_id"] = actor.job_id
        outcome, receipt = "denied", {}
        started = monotonic()
        try:
            if not spec or actor.role not in spec.roles:
                raise RunError(f"角色 {actor.role} 无权使用该工具")
            external = self._project is None
            exclusive = (spec.writes and name != "run.control") or name in _LEAN
            if name in ("file.list", "file.search", "file.read", "lean.search"):
                exclusive = args.get("library", "all" if name == "lean.search" else "project") != "project"
            # The signed worker assignment pins the task and workspace. Recheck
            # it in SQLite, without opening a mutable plan during integration.
            independent = (
                not external
                and actor.job_id is not None
                and task == self.task
                and workspace == self.workspace
                and independent_read(name, args, paper=self._paper)
            )
            # Manager actions already hold the supervisor's read/write guard.
            guard = (
                self._queue.read()
                if self._queue and not independent and actor.role != "manager"
                else nullcontext()
            )
            with guard, self.db.lock() if external and exclusive else nullcontext():
                if external and spec.writes and self.db.info()["config"].get("revision", 1) != self._revision:
                    raise RunError("委托版本已变更，请重新打开会话")
                admitted = monotonic()
                details["queue_ms"] = round((admitted - started) * 1000)
                needs_project = name != "role.revoke" and (
                    name not in _RUN_ONLY or task is not None or workspace is not None
                )
                project = self._project
                if not project and needs_project:
                    project = ProofProject.open(
                        self.db.project,
                        recover=False,
                        timeout=self._timeout,
                        background_cache=self.db.background_cache,
                    )
                    # A manual verifier owns the physical run lock. Its
                    # downstream processes still share the project's limit.
                    if name in ("verify.run", "proof.submit"):
                        config = self.db.info()["config"]
                        project.lean_queue = ToolQueue(config.get("lean_slots", 0))
                        project.configure_audit(self.db, config)
                loaded = monotonic()
                details["load_ms"] = round((loaded - admitted) * 1000)
                # Only share with a read completed inside this guard. A writer
                # must re-open the plan after locking and recovering its files.
                snapshot = None
                if independent:
                    self.roles.authorize(actor, name, task=task, workspace=workspace)
                    resolved = workspace
                else:
                    if task is not None and name in (
                        "task.context",
                        "task.refute",
                        "role.tools",
                        "plan.route",
                        "proof.read",
                        "proof.edit",
                        "lean.check",
                        "lean.goals",
                        "lean.types",
                        "lean.definition",
                        *BLOCK_TOOLS,
                    ):
                        snapshot = project.load_plan()
                    resolved = self._authorize(project, name, task, workspace, args, plan=snapshot)
                details["workspace"] = resolved
                if external and spec.writes and name not in _ADMIN:
                    if self.db.info()["state"] in FINISHED:
                        raise RunError("本轮已结束，无法更改证明")
                    if any(d["state"] == "pending" for d in self.db.decisions()):
                        raise RunError("请先处理等待确认的决策")
                if name == "task.refute":
                    details["refutation_policy"] = "closed_premises"
                    if snapshot.goals[task].get("children"):
                        config = self.db.info()["config"]
                        basis = self._route_reads.get(task)
                        if (
                            config.get("revision", 1) != self._revision
                            or (basis and basis != project.route_basis(snapshot, task))
                            or any(d["state"] == "pending" for d in self.db.decisions())
                        ):
                            raise RunError("委托、前提或待决状态已变化，请先核对当前任务")
                        affected = {task, *snapshot.parents[task]}
                        if any(j["goal"] in affected for j in self.db.pending()) or any(
                            j["goal"] == task for j in self.db.conditions()
                        ):
                            raise RunError("本层或承载方仍有在途作业，不能并行冻结原命题")
                if name in ("proof.edit", "proof.submit", "task.propose", *BLOCK_TOOLS):
                    self._check_assignment(task, resolved)
                outcome = "failed"
                validate(name, args)
                if (
                    name == "task.refute" and not external and origin == "model"
                    and actor.kind == "llm" and actor.role == "manager" and actor.name == "manager:" + task
                    and self._channel == "codex"
                    and len(snapshot.parents.get(task, ())) > 1
                ):
                    config = self.db.info()["config"]
                    if (
                        config.get("management") == "layered"
                        and type(self._revision) is int and self._revision > 0
                        and type(config.get("revision")) is int and config["revision"] == self._revision
                        and not self.db.pending() and not self.db.conditions()
                        and not any(d["state"] == "pending" for d in self.db.decisions())
                    ):
                        # Private policy, never accepted from tool arguments.
                        args = dict(args, _protected=frozenset(config.get("fixed", ())))
                if trial is not None:
                    # Never admit these internal controls from a public tool payload.
                    if name != "lean.check" or origin != "model" or set(args) != {"proof"}:
                        raise RunError("临时试检只接受主证明正文")
                    if not args["proof"].strip():
                        raise RunError("临时试检须提供非空的 tactic 正文")
                    reject_commands(args["proof"], body=True)
                    self._preview_assignment(task, resolved)
                    args = dict(args, revision=trial[0], base=trial[1], _preview_only=True)
                if name in ("lean.check", "lean.goals") and "proof" in args:
                    details["preview"] = True
                details["auth_ms"] = round((monotonic() - loaded) * 1000)
                op = project.operation(**trace) if project else nullcontext({})
                with attributed(**trace, **details), op as receipt:
                    checking = name == "proof.edit" and args.get("check")
                    if name in ("verify.run", "proof.submit", "lean.search") or name in _LEAN:
                        self.db.event("tool_started", actor.name)
                    executing = monotonic()
                    try:
                        result = self._execute(project, name, task, resolved, workspace, args, snapshot)
                    except LeanInputsChanged:
                        # Checking releases the read lease. Re-authorize the query on
                        # the new plan and rebuild the preview once, never replay a write.
                        if trial is not None or self._taking:
                            raise RunError("试检期间依赖发生变化，请重新回读完整稿") from None
                        if not self._queue or name not in _LEAN:
                            raise
                        snapshot = project.load_plan()
                        self._authorize(project, name, task, resolved, args, plan=snapshot)
                        self._lean_timing["lookup_retries"] = 1
                        result = self._execute(project, name, task, resolved, workspace, args, snapshot)
                    finally:
                        details["execute_ms"] = round((monotonic() - executing) * 1000)
                        details.update(self._lean_timing)
                        self._lean_timing.clear()
                    if name == "task.context" and origin == "automatic" and not args:
                        source = self._paired_read(project, snapshot, task, result)
                        if source:
                            result["_paired_read"] = source
                    if name == "task.context" and args.get("view") == "interfaces":
                        hashes = result.pop("_hashes", None)
                        if hashes is not None:
                            details.update(interface_hashes=hashes, interface_version=result["version"])
                    if name in _LEAN or checking:
                        stats = result["check"] if checking else result
                        details.update(
                            {
                                k: stats[k]
                                for k in (
                                    "ok",
                                    "reused",
                                    "version",
                                    "cold_reason",
                                    "input_scope",
                                    "editor_ms",
                                    "coalesced",
                                    "diagnostic_stage",
                                    "retry_after_s",
                                    "backend",
                                    "release_reason",
                                    "input_hash",
                                    "error_region",
                                )
                                if k in stats
                            }
                        )
                        if origin == "interface_preflight":
                            details["preflight"] = probe_status(stats)
                        if checking:
                            details["check"] = True
                            details["base"] = result["base"]
                    details.update(_result_stats(name, args, result))
                    if name == "proof.edit" and "confirm" in args:
                        details["replacement_confirmed"] = True
                    if name in ("proof.edit", "proof.read", *BLOCK_TOOLS):
                        details["revision"] = result["revision"]
                    if name in BLOCK_TOOLS and "decl" in args:
                        details["decl"] = args["decl"]
                    if name == "leanblock.use" and "decls" in args:
                        details["terms"] = len(args["decls"])
                    if name in ("actor.register", "role.grant", "role.revoke"):
                        details.update(subject=args["name"], grant=args.get("grant"))
                    if name == "actor.register":
                        details["subject_type"] = args["kind"]
                    if name == "run.control":
                        details["request"] = args["request"]
                    if name == "decision.resolve":
                        details.update(number=args["number"], decision=args["state"])
                    if name == "task.assign":
                        details.update(assignee=args["agent"], job_id=result["id"])
                    if name == "task.block":
                        details["reason"] = args["reason"]
                    if (
                        name == "task.refute" and not external and origin == "model"
                        and actor.kind == "llm" and actor.role == "manager" and actor.name == "manager:" + task
                    ):
                        from .refutation_notice import fingerprint

                        details["refutation_digest"] = fingerprint(
                            self.db.id, self._revision, call_id, snapshot, project.targets, task, args["reason"]
                        )
                    if name == "plan.split":
                        # Capture each layer, including later extensions and reuse.
                        details["children"] = [c if isinstance(c, str) else c["id"] for c in args["children"]]
                outcome = "unchanged" if name == "proof.edit" and result.get("unchanged") else "success"
                return result
        except Exception as exc:
            if isinstance(exc, draft_intent.ReplacementRequired):
                outcome = "waiting"
                details["edit_stage"] = "confirm"
            elif isinstance(exc, draft_intent.ReadBackRequired):
                outcome = "waiting"
                details["edit_stage"] = "readback"
            else:
                details["error_type"] = type(exc).__name__
            if name == "proof.edit" and outcome == "failed" and "auth_ms" not in details:
                details["edit_stage"] = "validation"
            if isinstance(exc, DraftChanged):
                details["draft_changed"] = exc.current["changed"]
            if isinstance(exc, RouteBusy) and origin == "model" and actor.name.startswith("manager:"):
                outcome = "waiting"
            if isinstance(exc, DiagnosticUnavailable):
                details.update(diagnostic_stage=exc.phase, editor_ms=exc.timing, retry_after_s=exc.retry)
            if isinstance(exc, VerificationLimit):
                details["detail"] = "核验进程被终止或内存不足" if exc.memory else str(exc)[:240]
            raise
        finally:
            details.update({k: v for k, v in receipt.get("timing", {}).items() if k.startswith("lean_")})
            self.db.event(
                "tool_call",
                actor.name,
                **trace,
                **details,
                outcome=outcome,
                duration_ms=round((monotonic() - started) * 1000),
                operations=receipt.get("operations", []),
            )
            if (
                self._project is None
                and outcome not in ("denied", "waiting", "unchanged")
                and spec
                and spec.writes
                and name not in _ADMIN
                and not self.db.owned()
            ):
                save_review(self.db)

    def _paired_read(self, project, plan, key, context):
        """An ID only, from the scoped Manager's own task.context snapshot."""
        manager = context.get("manager") or {}
        source = manager.get("refutes")
        if not isinstance(source, str) or not source or self.actor.name != "manager:" + key:
            return None
        target = context.get("target") or {}
        original = plan.goals.get(source, {})
        config = self.db.info()["config"]
        version = config.get("revision", 1)
        if (
            self.actor.role != "manager" or config.get("management") != "layered"
            or type(version) is not int or version != self._revision or source in config.get("fixed", ())
            or manager.get("goal") != key or context["task"].get("id") != key
            or key != source + "-refutation" or target.get("refutes") != source
            or context.get("assignment") or context.get("existing")
            or plan.goals[key].get("blocked") or plan.goals[key].get("proof")
            or plan.states.get(key) == "done" or plan.states.get(source) != "blocked"
            or not original.get("blocked") or original.get("proof")
            or key in plan.retired or source in plan.retired
            or not set(plan.parents[key]).intersection(plan.parents[source])
        ):
            return None
        try:
            if project._negative(plan, key) != project.targets[key]:
                return None
            self._authorize(project, "task.context", source, target["workspace"], {}, plan=plan)
        except (RunError, ProofError, KeyError, TypeError, ValueError):
            return None
        return source

    def _execute(self, p, tool, task, ws, requested_ws, args, snapshot=None):
        if tool in ("scope.show", "scope.assign", "delivery.show"):
            if task is not None or ws is not None:
                raise RunError("本轮委托与交付不接受局部任务或工作区参数")
            if tool == "scope.assign":
                return assign(self.db, p, self.actor.name, **args)
            return mandate(self.db) if tool == "scope.show" else delivery(self.db)
        if tool == "role.tools":
            tools = self.roles.tools(self.actor, task=task, workspace=ws)
            if task and not self._can_extend(p, task, snapshot):
                return [t for t in tools if t["name"] not in BLOCK_TOOLS]
            return tools
        if tool == "log.query":
            return self._log(task, ws, args)
        if tool in _ADMIN:
            return self._admin(tool, task, requested_ws, args)
        if tool in ("plan.show", "plan.next", "plan.check", "verify.status"):
            focus = p
            if task and task != p.goal:
                focus = ProofProject(
                    p.root, p.plan.relative_to(p.root), task, timeout=p.timeout, cancel=p.cancel, log=p.log
                )
                focus.targets = p.targets
            if tool == "plan.show":
                result = focus.show()
                if task and ("", "") not in self.roles.scopes(self.actor):
                    result["goals"] = {task: result["goals"][task]}
                return result
            report = focus.next() if tool == "plan.next" else focus.check()
            if task and ("", "") not in self.roles.scopes(self.actor):
                report = self._filter_report(report, task)
            return report
        if tool == "task.context":
            snapshot = snapshot or p.load_plan()
            if args.get("view") == "interfaces":
                return self._interfaces(p, task, args.get("since", ""), snapshot)
            if args.get("since"):
                raise RunError("since 仅适用于接口视图")
            if args.get("view") == "history":
                from .prior_index import page

                if (self.actor.role != "manager" or self.actor.name != "manager:" + task
                        or self.db.info()["config"].get("revision", 1) != self._revision):
                    raise RunError("只有当前任务的规划者能查询历史候选")
                return page(self.db, p, snapshot, task, args.get("query", ""), args.get("offset", 0))
            # Keep explicit CLI/Python inventory reads intact. Codex can request
            # file.list or indexed lean.search instead of walking every module.
            context = p.context(task, list_files=self._channel != "codex", plan=snapshot)
            if args.get("view") == "parent":
                from .model_view import parent_page

                return parent_page(context["task"], args.get("offset", 0))
            manager = manager_context(self.db, p, task, reusable=self.actor.role == "manager", plan=snapshot)
            if manager:
                context["manager"] = manager
                if self.actor.role == "manager":
                    self._route_reads.pop(task, None)
                    if snapshot.states[task] in ("waiting", "compose"):
                        self._route_reads[task] = p.route_basis(snapshot, task)
            # Also cover direct dispatch and jobs resumed from an earlier run.
            # Never trust a suggestion saved at assignment time as evidence.
            if context["target"] and (
                self.actor.role == "prover" or self.actor.role == "manager" and not manager
            ):
                config = self.db.info()["config"]
                context.update(preset_candidates(p, task, config, snapshot))
                interfaces = []
                matches = matching_statements(p, task, config, snapshot, interfaces=interfaces)
                if matches:
                    context["matching_statements"] = matches
                    context["matching_interfaces"] = interfaces
                    context["reuse_hint"] = (
                        "先核对同签名或写法相近的已有声明能否直接调用，确认类型与前提后可用 leanblock.use "
                        "按全名导入，须实际调用且仍须满足全部指定依赖。"
                    )
            if ws and ("", "") not in self.roles.scopes(self.actor):
                context["workspaces"] = {ws: context["workspaces"][ws]}
            pending = next((j for j in self.db.pending() if j["goal"] == task), None)
            if pending:
                context["assignment"] = {k: pending[k] for k in ("id", "agent", "state", "instruction")}
            return context
        if tool == "reference.acquire":
            from .acquisition import request

            return request(
                self.db,
                args["query"].strip(),
                actor=self.actor.name,
                goal=task or "",
                defer=self._queue is not None,
            )
        if tool.startswith("reference."):
            from .references import lookup

            return lookup(self.db, dict(args, action=tool.partition(".")[2]), self.actor.name, task=task)
        if tool.startswith("source."):
            return self._source(p, task, tool, args)
        if tool in _FILE - {"lean.goals", "lean.check"}:
            folder = p._workspace(ws)
            if tool == "file.list":
                return self._lean.files(folder, **args)
            if tool == "file.read":
                return self._lean.read(folder, **args)
            if tool in ("lean.definition", "lean.types"):
                if args.get("mode") == "source":
                    return self._lean.definition(folder, **args)
                query = self._lean.types if tool == "lean.types" else self._lean.definition
                return self._lookup(p, task, ws, query, args, snapshot)
            return self._lean.search(
                folder, **{"library": "all" if tool == "lean.search" else "project", **args}
            )
        if tool == "proof.previous":
            return self._previous_draft(task, ws, p.targets.get(task), args.get("revision"))
        if tool == "verify.run":
            if ws:
                p.verify(ws)
                return p.next()
            return p.accept(partial=args.get("partial", False))
        if tool in (
            "proof.edit",
            "proof.read",
            "proof.submit",
            "lean.check",
            "lean.goals",
            "lean.diagnostics",
            *BLOCK_TOOLS,
        ):
            return self._draft(p, tool, task, ws, args, snapshot)
        if tool == "task.assign":
            if not self.roles.can_prove(args["agent"], task, ws):
                raise RunError("执行者未获此任务的 prover 授权或超出本轮名额")
            if not p.context(task)["target"] or not any(
                t["id"] == task and t["action"] in ("prove", "compose") for t in p.next()["ready"]
            ):
                raise RunError("只能派发当前可领取且已固定声明的任务")
            if any(j["goal"] == task for j in self.db.conditions()) or any(
                j["goal"] == task or j["workspace"] == ws or j["agent"] == args["agent"]
                for j in self.db.pending()
            ):
                raise RunError("目标、工作区或执行者仍有未交接任务")
            return self.db.assign([dict(goal=task, workspace=ws, **args)])[0]
        if tool == "task.release":
            job = next((j for j in self.db.pending() if j["goal"] == task), None)
            if not job or job["state"] != "assigned":
                raise RunError("只有尚未交付的分工可以交回")
            self.db.job(job, "released", args.get("reason", "交回分工"))
            return dict(id=job["id"], state="released")
        if tool == "task.propose":
            # A proposal cannot alter the mandate, revoke a binding or prove a
            # counterexample. Only its assigned task and current inputs count.
            category = args.get("category")
            if not category:
                self.db.event("proposal", self.actor.name, goal=task, message=args["message"])
                return dict(task=task, proposed=True)
            plan = snapshot or p.load_plan()
            deps = [(k, plan.states[k], p.targets.get(k, {}).get("header")) for k in plan.premises(task)]
            base = p.base(task) if task in p.targets else plan.items[task]
            digest = hashlib.sha256(
                encode(
                    [self._revision, task, base, deps, category, " ".join(args["message"].split())]
                ).encode()
            ).hexdigest()
            with self.db.connect(write=True) as db:
                if db.execute(
                    "SELECT 1 FROM events WHERE kind='proposal' "
                    "AND json_extract(data,'$.signature')=? LIMIT 1",
                    (digest,),
                ).fetchone():
                    return dict(task=task, proposed=False, duplicate=True)
                record(db, "proposal", self.actor.name, goal=task, signature=digest, **args)
            return dict(task=task, proposed=True, category=category)
        pending = self.db.pending()
        if any(j["goal"] == task for j in pending):
            raise RunError("请在更改此目标前交回分工")
        if tool == "plan.route":
            previous = snapshot.items[task].get("children", [])
            before = set(p.targets)
            # Only the scheduler can certify an automatic job as unstarted.
            # Keep its assignment unless a checked replacement actually detaches it.
            protected = {
                j["goal"] for j in pending if j["state"] != "assigned" or j["id"] not in self._route_idle
            }

            def review(plan, removed, detached):
                config = self.db.info()["config"]
                basis = self._route_reads.get(task)
                if (
                    detached is not None
                    or basis
                    and not args.get("target")
                    and all(isinstance(k, str) for k in args["children"])
                ):
                    if config.get("revision", 1) != self._revision or basis != p.route_basis(plan, task):
                        raise RunError("本层路线或前提已变化，请先用 task.context 核对当前任务")
                retiring = removed
                if detached is not None:
                    retiring = removed | detached
                    branch = {task, *previous} | retiring
                    if any(j["goal"] in branch for j in self.db.pending()):
                        raise RunError("本层还有在途分工，不能收缩直接依赖")
                    scope = mandate(self.db) or {}
                    if retiring.intersection(config.get("fixed", ())) or any(
                        item["goal"] in retiring for item in scope.get("items", ())
                    ):
                        raise RunError("不能移除受保护的委托项或预设项")
                for source in (config.get("revision_contract") or {}).get("sources", ()):
                    if source["mode"] in ("direct", "required") and any(
                        source["proof"] == plan.items[k].get("proof")
                        or source["decl"] == p.targets.get(k, {}).get("decl")
                        for k in retiring
                    ):
                        raise RunError("修改路线须保留委托指定的调用 " + source["decl"])

            route = p.route(task, protected=protected, _review=review, **args)
            stale = set(route["detached"]) | {task}
            for job in pending:
                if job["goal"] in stale:
                    self.db.job(job, "superseded", "新路线已生效，取消未开始的分工")
            for job in self.db.conditions():
                if job["goal"] in stale:
                    # The check is obsolete. Only an unchanged body may be tried again,
                    # on the same caller after removing a blocked premise.
                    old = job["result"]
                    if (
                        job["goal"] == task
                        and old.get("condition_key")
                        and set(route["children"]) < set(previous)
                        and not mentions_removed(old.get("proof") or "", p.targets, route["removed"])
                        and any(
                            k in old.get("premises", ()) and snapshot.items[k].get("blocked")
                            for k in route["removed"]
                        )
                    ):
                        old = dict(old, retry_route=route["version"])
                    self.db.job(job, "invalidated", args.get("reason") or "所在路线已变更", old)
            current, report = p.frontier()
            goals = current.view(p.goal)["goals"]
            children_info = [
                dict(id=k, **{f: goals[k][f] for f in ("statement", "kind", "source") if f in goals[k]})
                for k in route["children"]
                if k in goals
            ]
            self.db.event(
                "route",
                self.actor.name,
                goal=task,
                previous=previous,
                children_info=children_info,
                declared=sorted(set(p.targets) - before),
                reason=args.get("reason", ""),
                **{k: v for k, v in route.items() if k not in ("routes", "descendants")},
            )
            self.db.frontier(report)
            self._route_committed = True
            if route["removed"] and current.parents.get(task):
                from .blocked import revisit_waits

                revisit_waits(self.db, p, current, changed=task)
            return route
        if tool == "plan.split":
            report = p.split(task, **args)
        elif tool == "plan.replan":
            previous = p.show(task)["goals"][task]["children"]
            report = p.replan(task, **args)
            self.db.event(
                "replanned",
                self.actor.name,
                goal=task,
                previous=previous,
                children=p.show(task)["goals"][task].get("children", []),
                detail=args["via"],
            )
        elif tool == "plan.bind":
            report = p.bind(task, **args)
        elif tool == "task.block":
            report = p.block(task, **args)
            # A failed check is not a counterexample. Report the unresolved
            # original to all current consumers, not just the check's host.
            source = p.targets.get(task, {}).get("refutes", task)
            plan = p.load_plan()
            manager = (
                manager_context(self.db, p, source, plan=plan) if plan.items[source].get("blocked") else None
            )
            from .blocked import issue_detail

            reason = issue_detail(task, source, args["reason"])
            # Keep the diagnosis when a manager returns a blocked branch to
            # its direct consumers. Never infer a category from free text.
            categories = {i["category"] for i in (manager or {}).get("issues", []) if i.get("category")}
            fields = {"category": categories.pop()} if len(categories) == 1 else {}
            parents = (manager or {}).get("parents", [])
            if parents:
                # One journal change for all direct consumers, even on a shared check.
                with self.db.connect(write=True) as db:
                    for parent in parents:
                        record(db, "issue_opened", self.actor.name, goal=parent, source=source,
                               detail=reason, **fields)
        elif tool == "task.refute":
            report = p.refute(task, **args)
        elif tool == "task.resume":
            report = p.resume(task)
        elif tool == "proof.declare":
            p.declare(task, dict(workspace=ws, **args))
            report = p.next()
        else:
            raise RunError("没有对应的工具实现")
        self.db.frontier(report)
        if ("", "") not in self.roles.scopes(self.actor):
            return dict(task=task, applied=True)
        return report

    def _admin(self, tool, task, workspace, args):
        if tool == "actor.register":
            token = self.roles.register(self.actor, **args)
            return dict(**args, token=token)
        if tool == "role.list":
            return self.roles.list(self.actor, include_internal=True)
        if tool in ("role.grant", "role.revoke"):
            change = self.roles.grant if tool == "role.grant" else self.roles.revoke
            change(self.actor, args["name"], args["grant"], task=task, workspace=workspace)
            return dict(**args, task=task, workspace=workspace)
        if tool == "decision.resolve":
            self.db.resolve(args["number"], args["state"], args.get("note", ""))
            self.db.state("paused", "已记录决策，等待 resume")
        elif args["request"] == "recheck":
            from .runtime import launch

            if len(args) != 1:
                raise RunError("重验不接受派工或预算参数")
            launch(self.db, recheck=True)
        elif args["request"] == "resume":
            from .runtime import launch

            if "plan_task" in args and self.actor.name != "local":
                raise RunError("仅本地 Owner 可单独恢复规划分支")
            launch(
                self.db,
                args.get("extra_turns", 0),
                fresh=args.get("fresh", False),
                fresh_task=args.get("fresh_task"),
                **({"plan_task": args["plan_task"]} if "plan_task" in args else {}),
            )
        else:
            if args.keys() & {"extra_turns", "fresh", "fresh_task", "plan_task"}:
                raise RunError("只有 resume 可追加预算或重建会话")
            self.db.control(args["request"])
        if self.db.info()["state"] not in LIVE:
            save_review(self.db)
        return dict(state=self.db.info()["state"])

    def _log(self, task, workspace, args):
        limit = args.get("limit", 100)
        if not 1 <= limit <= 500:
            raise RunError("limit 范围为 1 至 500")
        sql = "SELECT * FROM events WHERE kind='tool_call' AND id>?"
        values = [args.get("after", 0)]
        for key, value in (
            ("task", task),
            ("workspace", workspace),
            ("actor", args.get("by")),
            ("role", args.get("as_role")),
            ("call_id", args.get("call_id")),
            ("tool", args.get("tool")),
            ("outcome", args.get("outcome")),
        ):
            if value is not None:
                sql += f" AND json_extract(data,'$.{key}')=?"
                values.append(value)
        rows = self.db.rows(sql + " ORDER BY id LIMIT ?", (*values, limit))
        events = [dict(id=r["id"], time=r["time"], **json.loads(r["data"])) for r in rows]
        for item in events:
            item.pop("interface_hashes", None)
        return events

    def _interfaces(self, project, task, since, plan):
        """One level of signatures, without enumerating files, drafts or previous routes."""
        scopes = self.roles.scopes(self.actor)
        shared = ("", "") in scopes or self.actor.name.startswith(("director:", "manager:"))

        archived = task in plan.detached
        if archived:
            allowed = project.archived_targets(plan) | {k for k, _, _ in plan.walk(project.goal)}

        def visible(key):
            if archived and key not in allowed:
                return False
            if shared:
                return True
            ws = (
                project.targets.get(key, {}).get("workspace")
                or plan.items[key].get("proof", "").partition("#")[0]
            )
            return any((not t or key == t) and (not w or ws == w) for t, w in scopes)

        active = {
            r["goal"]: r["state"]
            for r in self.db.rows(
                "SELECT goal,state FROM jobs WHERE state IN ('assigned','delivered','applying','conditional')"
            )
        }
        entries = {}
        for key in (task,) if archived else (task, *plan.premises(task)):
            if key != task and not visible(key):
                continue
            item = plan.items[key]
            target = project.targets.get(key, {})
            row = {k: target[k] for k in ("workspace", "file", "decl", "header") if k in target}
            if not target and item.get("proof"):
                # A bound existing lemma has no runtime target. Only expose its signature.
                _, node = plan._resolve(item["proof"])
                ws = item["proof"].partition("#")[0]
                row.update(decl=node.lean_decl_name, file=node.lean_file, workspace=ws)
                if node.lean_file and node.lean_decl_name:
                    path = inside(project._workspace(ws), node.lean_file)
                    if path.is_file():
                        row["header"] = source_header(path.read_text(encoding="utf8"), node.lean_decl_name)
            if not row.get("header"):
                row["statement"] = item["statement"][:240]
            if key in active:
                row["activity"] = active[key]
            state, kind = plan.states[key], item.get("kind", "claim")
            reuse = "unavailable"
            if row.get("decl") and not target.get("refutes") and key not in plan.retired:
                if state == "done":
                    reuse = "verified"
                elif state in ("split", "waiting", "prove", "compose"):
                    reuse = "await_definition" if kind == "definition" else "premise"
            if archived:
                row["detached"] = True
                if reuse != "unavailable" and key + "-refutation" not in project.targets:
                    reuse = "detached"
                else:
                    reuse = "unavailable"
            row.update(
                state=state,
                kind=kind,
                reuse=reuse,
                dependencies=[k for k in plan.premises(key) if visible(k)],
            )
            entries[key] = row

        # A cursor survives a CLI restart. Only fingerprints belong in the journal.
        def digest(value):
            return hashlib.sha256(encode(value).encode()).hexdigest()[:16]

        scope = digest([self.db.id, self.actor.name, self.actor.role, scopes, task])
        hashes = {key: digest(row) for key, row in entries.items()}
        version = scope + "." + digest(hashes)
        result = dict(task=task, version=version, delta=True, interfaces={}, removed=[])
        if since == version:
            return result
        prior = None
        if since.startswith(scope + ".") and len(since) == len(version):
            rows = self.db.rows(
                """SELECT json_extract(data,'$.interface_hashes') AS hashes
                    FROM events WHERE kind='tool_call' AND agent=? AND json_extract(data,'$.task')=?
                    AND json_extract(data,'$.interface_version')=? ORDER BY id DESC LIMIT 1""",
                (self.actor.name, task, since),
            )
            if rows and rows[0]["hashes"]:
                prior = json.loads(rows[0]["hashes"])
        result.update(
            delta=prior is not None,
            _hashes=hashes,
            interfaces={k: row for k, row in entries.items() if prior is None or prior.get(k) != hashes[k]},
            removed=[k for k in prior or () if k not in entries],
        )
        return result

    @staticmethod
    def _filter_report(report, task):
        for key in ("ready", "blocked"):
            report[key] = [entry for entry in report[key] if entry["id"] == task]
        return report

    def _source(self, project, task, tool, args):
        path = self.db.path / "input" / "paper.tex"
        if path.is_file() and not path.is_symlink():
            return source_lookup(path, tool, args)
        if self._paper:
            raise RunError("未找到本轮原文副本")
        goal = task or project.goal
        excerpt = project.targets.get(goal, {}).get("context")
        if not isinstance(excerpt, str) or not excerpt:
            excerpt = project.show(goal)["goals"][goal]["statement"]
        return source_lookup(None, tool, args, text=excerpt, source=goal)

    def _check_assignment(self, task, workspace):
        if any(job["goal"] == task for job in self.db.conditions()):
            raise RunError("该目标已有条件证明，正在等待依赖核验")
        for job in self.db.pending():
            if self.actor.job_id is not None and job["id"] != self.actor.job_id:
                continue
            if job["goal"] == task or job["workspace"] == workspace:
                if (
                    job["agent"] != self.actor.name
                    or job["goal"] != task
                    or self.actor.job_id not in (None, job["id"])
                    or (self._project is None and job["state"] != "assigned")
                ):
                    raise RunError("已有其他分工或交付中的候选，请先交接")
                return job
        if self.actor.job_id is not None:
            raise RunError("分工已结束")
        return None

    def _bundle_row(self, db, state="assigned"):
        """Check the sealed worker, assignment and entire source in the same transaction."""
        a = self.actor
        if (
            not self._project
            or a.role != "prover"
            or not a.job_id
            or self.roles._active(db, a) != [(self.task, self.workspace)]
        ):
            raise RunError("仅当前分工的执行者能接手草稿")
        job = db.execute("SELECT * FROM jobs WHERE id=?", (a.job_id,)).fetchone()
        run = db.execute("SELECT config,state FROM run").fetchone()
        version = json.loads(run["config"]).get("revision", 1)
        if (
            job["state"] != state
            or run["state"] in FINISHED
            or type(self._revision) is not int
            or type(version) is not int
            or version < 1
            or version != self._revision
            or db.execute("SELECT 1 FROM jobs WHERE goal=? AND state='conditional'", (self.task,)).fetchone()
        ):
            raise RunError("分工或委托已变化")
        row = db.execute("SELECT * FROM drafts WHERE task=?", (self.task,)).fetchone()
        if not row:
            raise RunError("原稿已不存在")
        return dict(job), dict(row)

    def _edit_changes(self, draft, revision, changes):
        """A real, anchored main edit is a new draft, never confirmation of an unchanged one."""
        proof = model_view.apply_changes(draft, revision, changes)
        if model_view.bundled(draft):
            with self.db.connect() as db:
                snapshot = self._bundle_row(db)
                row = self.read_draft(db, self.task)
            if (
                proof.strip() == row["proof"].strip()
                or any(draft.get(k) != v for k, v in row.items() if k != "diagnostics")
            ):
                raise RunError("多文件稿的版本或内容已变化，或未实际修改主文")
            self._edit_source = snapshot, proof
        try:
            return self._model_call("proof.edit", revision=revision, base=draft["base"], proof=proof, check=True)
        finally:
            self._edit_source = None

    def _guard_edit(self, db, task, proof, parts, blocks, base):
        snapshot, expected = self._edit_source
        row = snapshot[1]
        if (
            task != self.task or self._bundle_row(db) != snapshot or proof != expected or base != row["base"]
            or parts != json.loads(row["parts"] or "[]") or blocks != json.loads(row["blocks"] or "{}")
        ):
            raise RunError("局部编辑前原稿、分工或辅助发生变化")
        if row["author"] != self.actor.name:
            preserve_legacy_handoffs(db, self._revision)
            digest = archive_handoff(db, self._revision, task, row["revision"], encode(row))
            if db.execute("SELECT changes()").fetchone()[0] != 1:
                raise RunError("未能保存本次编辑的原稿")
            record(db, "draft_edited", self.actor.name, task=task, source_author=row["author"],
                   source_revision=row["revision"], revision=row["revision"] + 1,
                   source_hash=digest, commission_revision=self._revision)
            if db.execute("SELECT changes()").fetchone()[0] != 1:
                raise RunError("未能记录本次编辑来源")

    def _forget_bundle(self):
        self._bundle = self._bundle_page = None

    @staticmethod
    def _same_bundle_read(previous, current):
        """Diagnostics are not part of the paged text. Only compare this way before trial."""
        job, row = previous
        other_job, other = current
        return (
            job == other_job and row.keys() == other.keys()
            and all(value == other[key] for key, value in row.items() if key != "diagnostics")
        )

    def _read_bundle(self, *, paged=False, cursor=None):
        """Only the next page in this worker's uninterrupted read can lead to a receipt."""
        pending = getattr(self, "_bundle_page", None)
        self._forget_bundle()
        if cursor is not None and (not paged or not pending or cursor != pending[0]):
            raise RunError("整稿续页已失效，请从头读取。")
        self._reading_bundle = True
        try:
            view = self._model_call("proof.read")
        finally:
            self._reading_bundle = False
        if (
            not model_view.foreign_bundle(view, self.actor.name) or not view.get("text")
            or not all(isinstance(view.get(k), list) for k in ("parts", "modules", "reuse"))
        ):
            raise RunError("仅能接手其他作者保存的完整、当前多模块稿")
        with self.db.connect() as db:
            if not db.in_transaction:
                db.execute("BEGIN")
            snapshot = self._bundle_row(db)
            saved = self.read_draft(db, self.task)
        if any(view.get(k) != v for k, v in saved.items() if k != "diagnostics"):
            raise RunError("原稿已变化，请重新读取")
        source = hashlib.sha256(view["text"].encode()).hexdigest()
        from .protocol import bounded_result

        token = secrets.token_hex(12)
        if cursor is None:
            content = {
                k: view[k] for k in ("task", "author", "revision", "base", "proof", "parts", "reuse", "modules")
            }
            reply = dict(receipt=token, **content)
            if not bounded_result("proof.read", reply)["truncated"]:
                self._bundle = token, snapshot, source
                return view, reply
            if not paged:
                raise RunError("完整稿超出回读上限，本次不能确认接手。")
            text, offset = encode(content), 0
        else:
            _, previous, digest, text, offset = pending
            if digest != source or not self._same_bundle_read(previous, snapshot):
                raise RunError("整稿或分工已变化，请从头读取。")
        page = model_view._page(text, offset, 21000)
        more = page["next_offset"] is not None
        reply = dict(revision=view["revision"], base=view["base"], length=len(text), **page)
        reply["cursor" if more else "receipt"] = token
        if bounded_result("proof.read", reply)["truncated"]:
            raise RunError("整稿续页超出回读上限，本次不能确认接手。")
        if more:
            self._bundle_page = token, snapshot, source, text, page["next_offset"]
        else:
            self._bundle = token, snapshot, source
        return view, reply

    def _keep_bundle(self, args):
        """A one-use confirmation by this worker. No passed diagnosis is carried forward."""
        offer = self._bundle
        self._forget_bundle()
        if not offer:
            raise RunError("请先完整回读草稿")
        receipt, snapshot, source = offer
        _, old = snapshot
        if type(args.get("revision")) is not int or args != dict(
            keep="bundle", revision=old["revision"], base=old["base"], receipt=receipt
        ):
            raise RunError("确认与本次读取不符")
        with self.db.connect() as db:
            if not db.in_transaction:
                db.execute("BEGIN")
            current = self._bundle_row(db)
            if not self._same_bundle_read(snapshot, current):
                raise RunError("整稿或分工已变化，请从头读取。")
        # Pin the latest complete row for the strict trial, write and source archive.
        self._taking = current
        try:
            check = self._call("lean.check", "bundle_check")
            if (
                check.get("ok") is not True
                or check.get("input_hash") != source
                or any(check.get(k) != old[k] for k in ("task", "revision", "base"))
            ):
                raise RunError("完整稿试检未通过或输入已变化，未重存")
            return self._model_call(
                "proof.edit",
                revision=old["revision"],
                base=old["base"],
                proof=old["proof"],
                parts=json.loads(old["parts"]),
                check=False,
            )
        finally:
            self._taking = None

    def _saved(self, task):
        with self.db.connect() as db:
            return self.read_draft(db, task)

    @staticmethod
    def deferred_drafts(journal, tasks):
        """A provisional editor cannot replace an unpublished bundle."""
        pending = {t["id"] for t in tasks if t.get("premises")}
        if not pending:
            return set()
        with journal.connect() as db:
            if not any(r["name"] == "blocks" for r in db.execute("PRAGMA table_info(drafts)")):
                return set()
            rows = db.execute(
                """SELECT task FROM drafts WHERE blocks != '' AND task IN (SELECT value FROM json_each(?))
                   AND (json_array_length(blocks, '$.modules') > 0 OR json_array_length(blocks, '$.reuse') > 0)""",
                (encode(sorted(pending)),),
            )
            return {row["task"] for row in rows}

    @staticmethod
    def read_draft(db, task):
        """Read within the caller's transaction when validating a publication."""
        if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='drafts'").fetchone():
            row = db.execute("SELECT * FROM drafts WHERE task=?", (task,)).fetchone()
            if row:
                data = dict(row)
                data["parts"] = json.loads(data.get("parts") or "[]")
                data.update(json.loads(data.pop("blocks", None) or "{}"))
                data.setdefault("base", None)
                return data
        return dict(
            task=task, revision=0, author=None, updated=None, proof="", diagnostics=None, parts=[], base=None
        )

    def _previous_draft(self, task, workspace, target, revision=None):
        # Only an explicit, scoped local read. No history in normal views or diagnostics.
        if self.actor.name != "local" or not target:
            raise RunError("仅本地所有者可查看已登记目标的历史草稿")
        with self.db.connect() as db:
            db.execute("BEGIN")
            return draft_history.previous(
                db, self.db.id, self._revision, task, workspace, target["decl"], revision=revision
            )

    @staticmethod
    def _publishing_bundle(db, task, workspace, draft):
        # Called inside the diagnostics write transaction after the revision check.
        rows = db.execute(
            "SELECT result FROM jobs WHERE state='applying' AND goal=? AND workspace=? AND agent=? LIMIT 2",
            (task, workspace, draft["author"]),
        ).fetchall()
        if len(rows) != 1 or not rows[0]["result"]:
            return False
        try:
            result = json.loads(rows[0]["result"])
        except (ValueError, TypeError):
            return False
        return (
            isinstance(result, dict) and not result.get("premises")
            and type(result.get("revision")) is int
            and all(k in result and result[k] == draft.get(k)
                    for k in ("revision", "base", "proof", "parts", "modules", "reuse"))
        )

    def _save_draft(
        self, task, proof, revision, diagnostics=None, *, parts=None, base=None, blocks=None, reserve=None,
        preserve=None, adding_reuse=False, edit=None, legacy=True, manager_view=None,
    ):
        with self.db.connect(write=True) as db:
            if adding_reuse or (preserve and not self._taking):
                run = db.execute("SELECT config,state FROM run").fetchone()
                version = json.loads(run["config"]).get("revision", 1)
                if run["state"] in FINISHED or type(version) is not int or version != self._revision:
                    raise RunError("委托版本已变更，请重新打开会话")
                if self.actor.job_id is not None and not db.execute(
                    "SELECT 1 FROM jobs WHERE id=? AND goal=? AND agent=? AND state='assigned'",
                    (self.actor.job_id, task, self.actor.name),
                ).fetchone():
                    raise RunError("分工已变化")
            db.execute("""CREATE TABLE IF NOT EXISTS drafts(
                task TEXT PRIMARY KEY, revision INTEGER NOT NULL, author TEXT,
                updated TEXT NOT NULL, proof TEXT NOT NULL, diagnostics TEXT, parts TEXT, base TEXT)""")
            columns = {r["name"] for r in db.execute("PRAGMA table_info(drafts)")}
            for column in ("parts", "base", "blocks"):
                if column not in columns:
                    db.execute(f"ALTER TABLE drafts ADD COLUMN {column} TEXT")
            fields = "revision,author,updated,base" + (",proof,parts,blocks" if preserve else "")
            old = db.execute(f"SELECT {fields} FROM drafts WHERE task=?", (task,)).fetchone()
            if revision != (old["revision"] if old else 0):
                head = dict(old) if old else dict(revision=0, base=None)
                raise DraftChanged("草稿已变更，请重新读取后再提交", head, head["base"] or base, "revision")
            if self._edit_source and diagnostics is None:
                self._guard_edit(db, task, proof, parts, blocks, base)
            if self._taking:
                if self._bundle_row(db) != self._taking:
                    raise RunError("试检期间草稿或分工已变化")
                source = self._taking[1]
                if (
                    diagnostics is not None
                    or proof != source["proof"]
                    or base != source["base"]
                    or encode(parts) != source["parts"]
                    or encode(blocks) != source["blocks"]
                ):
                    raise RunError("重存必须与原稿逐字一致")
                preserve_legacy_handoffs(db, self._revision)
                digest = archive_handoff(db, self._revision, task, revision, encode(source))
                record(
                    db,
                    "draft_handoff",
                    self.actor.name,
                    source_author=source["author"],
                    source_revision=revision,
                    revision=revision + 1,
                    source_base=base,
                    source_hash=digest,
                    commission_revision=self._revision,
                )
            if diagnostics is None:
                if edit is not None:
                    if (old and preserve and not self._edit_source and not self._taking
                            and (draft_history.bundled(preserve, old, parts, blocks)
                                 or draft_intent.large_reduction(old["proof"], proof))):
                        draft_intent.require_intent(
                            self.db.id, self._revision, task, preserve, self.actor, old,
                            proof, parts, blocks, base, edit,
                        )
                    elif "confirm" in edit:
                        raise RunError("当前写入没有待确认的整稿变更。")
                if preserve and old:
                    draft_history.preserve(
                        db, self.db.id, self._revision, task, preserve, old, proof, parts, blocks, legacy=legacy,
                    )
                updated = db.execute(
                    """INSERT OR REPLACE INTO drafts
                              (task,revision,author,updated,proof,parts,base,blocks) VALUES(?,?,?,?,?,?,?,?)""",
                    (
                        task,
                        revision + 1,
                        self.actor.name,
                        now(),
                        proof,
                        encode(parts or []),
                        base,
                        encode(blocks) if blocks else None,
                    ),
                )
                if updated.rowcount != 1:
                    raise RunError("未能保存草稿，已取消本次写入")
                if reserve and self.actor.job_id is not None:
                    return bool(
                        db.execute(
                            """SELECT 1 FROM drafts d JOIN jobs j ON j.goal=d.task,
                                              json_each(d.blocks,'$.modules') AS m
                                              WHERE j.workspace=? AND j.id<>? AND j.state IN ('assigned','delivered','applying')
                                              AND json_extract(m.value,'$.decl')=? LIMIT 1""",
                            (self.workspace, self.actor.job_id, reserve),
                        ).fetchone()
                    )
            elif old:
                # A parallel Manager lookup must not invalidate the verifier's
                # full-row snapshot. Return its result without changing that row.
                if manager_view and self._publishing_bundle(db, task, *manager_view):
                    diagnostics["diagnostics_saved"] = False
                    diagnostics["notice"] = "此稿正在核验，本次诊断仅随调用返回，未覆盖已存诊断。"
                    return
                db.execute("UPDATE drafts SET diagnostics=? WHERE task=?", (encode(diagnostics), task))
            else:
                db.execute(
                    """INSERT INTO drafts(task,revision,updated,proof,diagnostics)
                              VALUES(?,0,?,'',?)""",
                    (task, now(), encode(diagnostics)),
                )

    def _can_extend(self, project, task, plan=None):
        return (
            task in project.targets
            and not project.targets[task].get("refutes")
            and task not in self.db.info()["config"].get("fixed", [])
            and not project.premises(task, plan)
        )

    def _check_reference(self, project, plan, ref):
        """Apply the same commission boundary to node references and named imports."""
        sources = (self.db.info()["config"].get("revision_contract") or {}).get("sources", ())
        if not sources:
            return
        if any(s.get("proof") == ref and s["mode"] == "exclude" for s in sources):
            raise RunError("委托已排除此声明或其依赖")
        current = plan or project.load_plan()
        try:
            _, node = current._resolve(ref)
        except (ValueError, OSError) as exc:
            raise RunError("历史引用未登记或已失效") from exc
        self._check_reuse(ref.partition("#")[0], [node.lean_decl_name], current)

    def _check_reuse(self, workspace, names, plan):
        """Check the whole dependency chain against the frozen commission."""
        contract = self.db.info()["config"].get("revision_contract") or {}
        sources = contract.get("sources", ())
        if not sources:
            return
        excluded = {s["decl"] for s in sources if s["mode"] == "exclude"}
        by_ref = {s["proof"]: s for s in sources if s.get("proof")}
        pinned = {s["decl"]: ref for ref, s in by_ref.items()}
        ws = plan.projects[workspace]
        keys = {key for n in ws.nodes.values() if n.lean_decl_name in names for key in ws.closure(n.id)}
        for key in keys:
            dep = ws.nodes[key]
            ref = f"{workspace}#{key}"
            src = by_ref.get(ref)
            if dep.lean_decl_name in excluded or excluded.intersection(ws.states[key].external or ()):
                raise RunError("委托已排除此声明或其依赖")
            if pinned.get(dep.lean_decl_name, ref) != ref or (
                src and (
                    src["decl"] != dep.lean_decl_name
                    or src.get("header_hash", dep.header_hash) != dep.header_hash
                )
            ):
                raise RunError("委托指定的声明已变化")

    def _edit_block(self, project, task, tool, args, blocks, parts, plan):
        if not self._can_extend(project, task, plan):
            raise RunError("预设或否定声明不能扩展")
        if tool == "leanblock.reset":
            added = {part["decl"] for part in blocks["modules"]}
            blocks.update(modules=[], reuse=[])
            return [p for p in parts if p["decl"] not in added]
        if tool == "leanblock.use":
            names = args["decls"] if "decls" in args else [args["decl"]]
            if "decls" in args and set(names).intersection(blocks["reuse"]):
                raise RunError("请只传入草稿尚未复用的声明")
            blocks["reuse"] = list(dict.fromkeys([*blocks["reuse"], *names]))
            if len(blocks["reuse"]) > 8:
                raise RunError("每份草稿最多复用 8 个声明，请只保留实际调用项")
            return parts
        name = args["decl"]
        modules = blocks["modules"]
        index = next((i for i, m in enumerate(modules) if m["decl"] == name), len(modules))
        prior = project.extended(task, modules[:index], blocks["reuse"], plan=plan)
        modules[index : index + 1] = [new_block(prior, tool, name, args["signature"])]
        return [p for p in parts if p["decl"] != name] + [dict(decl=name, body=args["body"])]

    def _checking(self, workspace, kind):
        if not self._queue:
            return nullcontext()
        return self._queue.checking(self._lean, (workspace, kind), timing=self._lean_timing)

    def _editor_revision(self, project, task, target):
        initial = project.editor_base(task, target)
        if initial is None:
            return None

        def current():
            with self._queue.read() if self._queue else nullcontext():
                return project.editor_base(task, target)

        return initial, current

    def _header_failure(self, task, target):
        """Coordinator-only check. Never use an agent's prose or a proof-body
        error as evidence that a declaration itself cannot elaborate."""
        ws = target["workspace"]
        text = target["header"].rstrip() + "\n  skip\n"
        # The caller holds a read lease. Release it while using the normal
        # Lean slot and keep the timing off the next model tool result.
        timing = {}
        revision = self._editor_revision(self._project, task, target)
        with self._queue.checking(self._lean, (ws, "draft"), timing=timing):
            try:
                check = self._lean.check(self._project._workspace(ws), target["file"], text, revision=revision)
            except ProofError:
                return None
        issue = _interface_error(self._project, task, target, (), text, text.count("\n"), check)
        self.db.event("interface_checked", "system:verifier", goal=task, **timing)
        if (
            issue
            and issue["location"].get("decl") == target["decl"]
            and issue["error"].startswith(ELABORATION_ERRORS)
        ):
            return issue["error"]

    def _lookup(self, project, task, ws, query, args, plan):
        """Use the draft's import graph for both type and definition queries."""
        folder = project._workspace(ws)
        target = project.targets.get(task, {})
        header = target.get("header", "")
        if header and (pending := project.premises(task, plan)):
            header = project.provisional(task, pending, "", plan=plan)
        revision = None
        if self._queue and header and target["workspace"] == ws:
            probe = dict(target, header=header)

            def current():
                with self._queue.read():
                    return project.base(task, probe)

            revision = (project.base(task, probe), current)
        elif not self._queue and header and target["workspace"] == ws:
            revision = self._editor_revision(project, task, dict(target, header=header))
        with self._checking(ws, "type"):
            return query(folder, header=header, revision=revision, **args)

    def _probe_failure(self, project, task, draft, params, revision, result, deadline):
        """Diagnose a saved version only, in the existing read/Lean slot."""
        base, current = revision
        root, _, text = params

        def cancelled():
            return (
                (self._lean.cancel is not None and self._lean.cancel.is_set())
                or (project.cancel and project.cancel())
                or self.db.requested() != "run"
            )

        def guard():
            latest = self._saved(task)
            fields = ("revision", "base", "proof", "parts", "modules", "reuse")
            if any(latest.get(k) != draft.get(k) for k in fields):
                raise DraftChanged("诊断期间草稿已更新", latest, latest["base"], "revision")
            if current() != base:
                raise LeanInputsChanged("诊断期间依赖发生变化")

        guard()
        probe = heartbeat.diagnose(root, text, deadline, cancelled)
        if probe["status"] == "interrupted":
            raise RunError("诊断已中断")
        guard()
        result["heartbeat_probe"] = probe
        self._lean_timing.update(
            heartbeat_limit=probe["limit"],
            heartbeat_status=probe["status"],
            heartbeat_ms=probe["duration_ms"],
            heartbeat_errors=len(probe.get("diagnostics", ())),
        )

    def _draft(self, project, tool, task, ws, args, plan):
        draft = self._saved(task)
        # The saved input observed by this tool may differ from the version
        # requested by the model. Report it even when the edit is rejected.
        self._lean_timing["input_revision"] = draft["revision"]
        premises = project.premises(task, plan)
        deferred = premises and (draft.get("modules") or draft.get("reuse"))
        temporary = tool == "lean.check" and args.get("_preview_only") is True
        if deferred:
            if temporary:
                raise RunError("原辅助稿等待依赖，不能脱离辅助临时试检")
            # The draft may be the only copy. Keep the old bundle available for
            # inspection, outside the conditional source and its diagnostics.
            if tool in ("proof.edit", "proof.submit", *BLOCK_TOOLS):
                raise RunError("原辅助稿只读，待前提完成后请重新读取、检查并保存全部正文")
            draft["deferred"] = {
                k: draft[k] for k in ("revision", "base", "modules", "reuse", "parts") if k in draft
            }
            draft["deferred"]["premises"] = premises
            draft["notice"] = "原辅助稿保存在 deferred，未参与条件预览。前提完成后重新读取并核验。"
            draft.update(modules=[], reuse=[], parts=[], diagnostics=None)
        revision = draft["revision"]
        if args.get("revision", revision) != revision:
            head = project.extended(task, draft.get("modules", []), draft.get("reuse", []), plan=plan)
            base = project.base(task, head)
            changes = ["revision"]
            if args.get("base", base) != base:
                changes.append("base")
            raise DraftChanged("草稿已变更，请重新读取后再提交", draft, base, *changes)
        if tool == "lean.diagnostics" and not draft["diagnostics"]:
            return dict(task=task, revision=revision, result=None)
        proof = args.get("proof", draft["proof"])
        parts = args.get("parts", draft["parts"])
        source = self._submission if self._submission and tool == "proof.submit" else draft
        blocks = {k: source.get(k, []) for k in ("modules", "reuse")}
        adding_reuse = tool == "leanblock.use"
        if adding_reuse:
            if model_view.foreign_bundle(draft, self.actor.name):
                raise RunError("请先接手原辅助稿再复用声明")
            # A revised plan may have only historical sources. Share this call's
            # evidence snapshot for both the old and new imports and exclusions.
            if ws not in plan.projects:
                root = project._workspace(ws)
                if inside(root, ".tenon/nodes.json").is_file():
                    try:
                        plan.projects[ws] = WorkspaceEvidence(root)
                    except (ValueError, OSError, KeyError, TypeError) as exc:
                        raise RunError("无法核对本工作区的声明和核验记录") from exc
            # Adding imports changes base. Compare the observed inputs *before* extending.
            if "base" in args or draft["base"] is not None:
                head = project.extended(task, **blocks, plan=plan) if any(blocks.values()) else None
                before = project.base(task, head)
                if args.get("base", before) != before or draft["base"] not in (None, before):
                    raise DraftChanged("复用前草稿输入已变化，请重新核对并保存正文", draft, before, "base")
        if tool in BLOCK_TOOLS:
            blocks = {k: list(v) for k, v in blocks.items()}
            parts = self._edit_block(project, task, tool, args, blocks, parts, plan)
        try:
            target = project.extended(task, **blocks, plan=plan)
        except UnavailableReuse as exc:
            if tool == "lean.diagnostics":
                return dict(task=task, revision=revision, result=None, stale=True)
            if tool != "proof.read":
                raise
            # Keep the source readable even if it cannot currently be rendered.
            project._new_claim(task, early=True, plan=plan)
            draft.pop("diagnostics")
            return dict(
                draft,
                workspace=ws,
                file=project.targets[task]["file"],
                text="",
                first_proof_line=None,
                stale=True,
                unavailable_reuse=exc.missing,
                notice="复用证据失效，已保留原稿。请恢复核验记录后重读。leanblock.reset 会撤回全部自加项。",
            )
        if adding_reuse:
            self._check_reuse(ws, blocks["reuse"], plan)
        base = project.base(task, target)
        if not adding_reuse and args.get("base", base) != base:
            if self._submission:
                raise StaleCandidate("声明、依赖或编译环境已更新，请在新版本上重试")
            raise DraftChanged("候选基准版本已过期，请重新读取任务", draft, base, "base")
        reading_bundle = tool == "proof.read" and getattr(self, "_reading_bundle", False)
        if reading_bundle and premises:
            raise RunError("条件稿不能确认接手")
        if self._taking:
            if premises or base != self._taking[1]["base"]:
                raise RunError("前提或原稿基准已变化")
            render(target, proof, parts, required=True)
            with self.db.connect() as db:
                if self._bundle_row(db) != self._taking:
                    raise RunError("回读后草稿或分工已变化")
        stale = draft["base"] is not None and draft["base"] != base
        if temporary and stale:
            raise DraftChanged("草稿依据的输入已变化，请重新核对", draft, base, "base")
        if stale and tool in ("proof.submit", "proof.edit"):
            missing = {p["decl"] for p in draft["parts"]} - {p["decl"] for p in parts}
            if "proof" not in args or (target.get("modules") and ("parts" not in args or missing)):
                raise DraftChanged(
                    "草稿依据的输入已变化，请重新读取、检查并保存所有正文", draft, base, "base"
                )
        # Full edits are persisted before the optional check. A blank preview
        # must not replace a real draft, even when checking under new inputs.
        if tool == "proof.edit" and draft["proof"].strip() and not proof.strip():
            raise RunError("不能用空正文清空已有草稿。请用 proof.read 核对，空白试检请用 lean.check。")
        if tool == "proof.submit":
            from_draft = "proof" not in args and "parts" not in args
            if "parts" in args and "proof" not in args:
                raise RunError("直接提交多文件候选时请同时提供主证明")
            author = (draft["author"] if from_draft else None) or self.actor.name
            if (
                from_draft
                and self._submission
                and (
                    author != self.actor.name
                    or self._submission["proof"] != proof
                    or self._submission.get("parts", []) != parts
                )
            ):
                raise StaleCandidate("已提交的草稿内容或作者已变化，请重新读取")
            candidate = dict(
                proof=proof,
                parts=parts,
                base=base,
                author=author,
                revision=revision if from_draft else None,
                **blocks,
            )
            if self._project is not None:
                return self._integrate(project, task, self.actor.job_id, candidate)
            return self._manual_submit(project, task, ws, candidate, args.get("message") or "已提交候选")
        project._new_claim(task, early=True, plan=plan)
        project._validate(task, project.targets[task], plan=plan)
        if premises:
            text = project.provisional(task, premises, proof, plan=plan)
        else:
            rendered = render(target, proof, parts, required=True) if reading_bundle else render(target, proof, parts)
            text = preview(target, rendered)
        if tool == "lean.diagnostics":
            saved = json.loads(draft["diagnostics"])
            if (
                stale
                or (saved.get("task"), saved.get("revision"), saved.get("base")) != (task, revision, base)
                or saved.get("input_hash") != hashlib.sha256(text.encode()).hexdigest()
            ):
                return dict(task=task, revision=revision, result=None, stale=True)
            if "cursor" in args:
                saved = model_view.probe_page(saved, args["cursor"], args["offset"])
            return dict(task=task, revision=revision, result=saved)
        first_line = len(target["header"].rstrip().splitlines()) + 1
        if premises:
            first_line = text.partition(":= by\n")[0].count("\n") + 2
        if target.get("modules"):
            tail = target["header"].rstrip().splitlines()[-1]
            first_line = text.rpartition(tail + "\n")[0].count("\n") + 2
        if tool in ("proof.read", "proof.edit", *BLOCK_TOOLS):
            # An older caller may repeat a save after losing its receipt.
            # An identical, unversioned bundle is evidence of the current bytes
            # only. Never infer a successful trial or sign it as another author.
            unchanged = (
                tool == "proof.edit" and "revision" not in args and not stale and revision
                and (project.targets[task].get("modules") or model_view.bundled(draft))
                and draft["base"] == base and proof == draft["proof"] and parts == draft["parts"]
            )
            if unchanged:
                if args.get("check") or draft["author"] != self.actor.name:
                    raise draft_intent.ReadBackRequired(
                        "无稿号的内容与现稿一致，未另存或试检。请用 proof.read 核对版本和作者，"
                        "查看已有诊断请用 lean.diagnostics，需要新试检请显式调用 lean.check。"
                    )
                draft["unchanged"] = True
            elif tool != "proof.read":
                if (
                    not self._taking and self.actor.job_id and draft.get("author")
                    and draft["author"] != self.actor.name
                    and (model_view.bundled(draft) or target.get("modules"))
                    and all(draft.get(k, []) == v for k, v in blocks.items())
                    and render(target, draft["proof"], draft["parts"]) == render(target, proof, parts)
                ):
                    raise RunError("多文件稿无实际变化，请先完整回读后确认接手。")
                # Keep the last displaced long body even across subsequent short edits.
                preserve = len(draft["proof"]) >= 2000 and bool(draft["proof"].strip())
                # Independent of slot eligibility, protect bundles of every size,
                # including the transition in and out of the last dynamic module.
                original = project.targets[task]
                bundle = original.get("modules") or model_view.bundled(draft) or tool in BLOCK_TOOLS or parts
                contested = self._save_draft(
                    task,
                    proof,
                    revision,
                    parts=parts,
                    base=base,
                    blocks=blocks,
                    preserve=original if preserve or bundle else None,
                    legacy=preserve,
                    edit=args if tool == "proof.edit" else None,
                    adding_reuse=adding_reuse,
                    reserve=args.get("decl") if tool.endswith(".create") else None,
                )
                draft = self._saved(task)
                revision += 1
                if draft["revision"] != revision:
                    raise DraftChanged("保存后草稿已被更新", draft, draft["base"], "revision")
                if contested:
                    draft["notice"] = "同名提案已暂存，提交候选后由 Manager 裁决。"
            draft.pop("diagnostics")
            draft["stale"] = bool(deferred or stale) and tool == "proof.read"
            draft["base"] = base
            view = dict(**draft, workspace=ws, file=target["file"], text=text, first_proof_line=first_line)
            if not args.get("check"):
                return view
            # No check starts while the writer is still awaiting explicit intent.
            self.db.event("tool_started", self.actor.name)
        # The draft transaction is closed. Keep the original text and base, and
        # attach diagnostics only if no competing edit advanced the revision.
        params = (project._workspace(ws), target["file"], text)

        def current_base():
            with self._queue.read() if self._queue else nullcontext():
                return project.base(task, target)

        options = dict(modules=target.get("modules", []), revision=(base, current_base))
        # The editor only sees an in-memory draft. Do not hold up publications
        # during LSP startup. Recheck both the inputs and the saved revision.
        with self._checking(ws, "draft"):
            deadline = monotonic() + self._timeout
            try:
                if self._project is None:
                    project.build(task)
                if tool == "lean.goals":
                    result = self._lean.goals(
                        *params, line=args.get("line", first_line), column=args.get("column", 3), **options
                    )
                else:
                    result = self._lean.check(*params, **options)
                    # Never re-run a full declaration on each edit. Only the saved
                    # draft can request a supplemental check, with no supplied code.
                    if heartbeat.masked(result) and not deferred and not self._taking:
                        if tool == "proof.edit":
                            result["heartbeat_probe"] = dict(status="available", tool="lean.check")
                        elif (
                            tool == "lean.check"
                            and "proof" not in args
                            and revision
                            and draft["base"] == base
                            and proof == draft["proof"]
                            and parts == draft["parts"]
                        ):
                            self._probe_failure(
                                project, task, draft, params, options["revision"], result, deadline
                            )
            except LeanInputsChanged as exc:
                if tool != "proof.edit":
                    raise
                # This edit was already persisted. Do not attach the obsolete
                # diagnostics, nor re-save the text against a new declaration.
                raise DraftChanged("检查期间依赖发生变化", self._saved(task), current_base(), "base") from exc
            except ProofError as exc:
                if tool != "proof.edit":
                    raise
                result = dict(ok=False, diagnostics=[], error=str(exc)[-4000:])
                if isinstance(exc, DiagnosticUnavailable):
                    result.update(diagnostic_stage=exc.phase, editor_ms=exc.timing, retry_after_s=exc.retry)
            if tool == "proof.edit":
                result["first_goal"] = self._first_goal(result, params, options, first_line)
        if self._queue and (latest := project.base(task, target)) != base:
            if tool == "proof.edit":
                raise DraftChanged("检查期间依赖发生变化", self._saved(task), latest, "base")
            raise LeanInputsChanged("检查期间依赖发生变化")
        if not result.get("ok") and tool != "lean.goals":
            if error := _interface_error(project, task, target, premises, text, first_line, result):
                result["interface_error"] = error
            first = min(
                (
                    d["line"]
                    for d in result.get("diagnostics", ())
                    if d.get("severity") == "error" and d.get("line")
                ),
                default=None,
            )
            if first:
                result["error_region"] = (
                    "proof"
                    if first >= first_line
                    else "modules"
                    if target.get("modules")
                    else "conditional_header"
                    if premises
                    else "header"
                )
        result["input_hash"] = hashlib.sha256(text.encode()).hexdigest()
        if temporary:
            # Never attach a speculative result to the saved version, even for identical text.
            self.roles.authorize(self.actor, tool, task=task, workspace=ws)
            self._preview_assignment(task, ws)
            latest = self._saved(task)
            for key in ("revision", "base", "proof", "parts", "modules", "reuse", "author"):
                if draft.get(key) != latest.get(key):
                    raise DraftChanged("临时试检期间草稿已变化", latest, base, "revision")
        # An explicit body is a query, even if it renders exactly like the
        # saved draft. Only a check without a body can refresh its diagnostics.
        if tool in ("lean.check", "lean.goals") and "proof" in args:
            return dict(
                result, preview=True, saved=False, submitted=False, diagnostics_saved=False,
                notice="仅临时试检，原稿及诊断未变。采用时须显式保存并重新检查。",
                task=task, revision=None, source_revision=revision, base=base,
            )
        current = not deferred and proof == draft["proof"] and parts == draft["parts"]
        result.update(task=task, revision=revision if current else None, base=base)
        if current and not self._taking and self.db.info()["state"] not in FINISHED:
            manager_view = None
            if (
                self._queue is not None and self._project is not None and self.actor.role == "manager"
                and tool in ("lean.check", "lean.goals") and revision and parts and draft["base"] == base and base
            ):
                manager_view = (ws, draft)
            self._save_draft(task, proof, revision, diagnostics=result, base=base, manager_view=manager_view)
        if tool == "proof.edit":
            return dict(view, check=result)
        return result

    def _first_goal(self, result, params, options, first_line):
        # Lean usually includes the unsolved goal in the error. Ask the same
        # warm document at the error position only when that text is absent.
        error = next((d for d in result.get("diagnostics", ()) if d.get("severity") == "error"), None)
        if not error:
            return None
        for section in error.get("message", "").split("\n\n"):
            if "⊢" in section:
                return section
        if error.get("line", 0) < first_line:
            return None
        try:
            info = self._lean.goals(*params, line=error["line"], column=error.get("column", 1), **options)
        except ProofError:
            return None
        return info["goals"][0] if info["goals"] else None

    def _integration_details(self, target, task, job_id, candidate, call_id):
        fingerprint = hashlib.sha256(encode(candidate).encode()).hexdigest()
        assignment = self.db.rows(
            """SELECT data FROM events WHERE kind='assigned'
                                     AND json_extract(data,'$.job')=? ORDER BY id DESC LIMIT 1""",
            (job_id,),
        )
        assigned_by = json.loads(assignment[0]["data"]).get("actor") if assignment else None
        return dict(
            actor="system:runtime",
            actor_type="system",
            role="runtime",
            channel="runtime",
            run_id=self.db.id,
            task=task,
            job_id=job_id,
            assigned_by=assigned_by,
            call_id=call_id,
            submitter=self.actor.name,
            author=candidate["author"],
            revision=candidate["revision"],
            base=candidate["base"],
            candidate=fingerprint,
            workspace=target["workspace"],
            verifier="system:verifier",
            files=list(dict.fromkeys(m["file"] for m in (*target.get("modules", []), target))),
        )

    def _bundle_publication_guard(self, candidate):
        """Bind a saved multipart delivery across the unlocked, staged Lean build."""
        with self.db.connect() as db:
            snapshot = self._bundle_row(db, "applying")
            draft = self.read_draft(db, self.task)
        if json.loads(snapshot[0]["result"] or "null") != self._submission or any(
            draft.get(k) != candidate[k]
            for k in ("revision", "author", "base", "proof", "parts", "modules", "reuse")
        ):
            raise StaleCandidate("多模块交付与当前分工或草稿不一致")

        def recheck():
            with self.db.connect() as db:
                if self._bundle_row(db, "applying") != snapshot:
                    raise StaleCandidate("核验期间分工或草稿发生变化")

        return recheck

    def _integrate(self, project, task, job_id, candidate):
        blocks = {k: candidate[k] for k in ("modules", "reuse") if candidate.get(k)}
        target = project.extended(task, **blocks)
        details = self._integration_details(
            target, task, job_id, candidate, project._call.get()[0]["call_id"]
        )
        self.db.event("integration_started", "system:runtime", **details)
        try:
            submit = self._submitter or project.submit
            if self._submitter and self._submission and candidate.get("revision") and candidate["parts"]:
                blocks["before_publish"] = self._bundle_publication_guard(candidate)
            report = submit(
                task, candidate["proof"], parts=candidate["parts"], base=candidate["base"], **blocks
            )
        except Exception as exc:
            self.db.event("integration_failed", "system:runtime", error_type=type(exc).__name__, **details)
            raise
        publication = {
            k: v for k, v in project._call.get()[1].get("timing", {}).items() if not k.startswith("lean_")
        }
        self.db.event("integrated", "system:runtime", **details, **publication)
        return report

    def _manual_submit(self, project, task, workspace, candidate, message):
        # This method runs under the same physical run lock as the supervisor.
        # A client can submit a candidate but cannot choose the verdict.
        target = project.extended(task, candidate.get("modules", []), candidate.get("reuse", []))
        if conflicts(project, [dict(workspace=workspace, goal=task, result=candidate)]):
            raise RunError("新声明与已有名称或文件冲突，请复用已有项或重新命名")
        project._validate(task, target)
        render(target, candidate["proof"], candidate["parts"], required=True)
        job = self._check_assignment(task, workspace)
        if not job:
            job = self.db.assign(
                [
                    dict(
                        goal=task,
                        agent=self.actor.name,
                        workspace=workspace,
                        instruction="提交已授权任务的候选",
                    )
                ]
            )[0]
        self.db.job(job, "applying", result=dict(candidate, message=message))
        try:
            report = self._integrate(project, task, job["id"], candidate)
        except VerificationLimit as exc:
            # The same external assignee may retry. A delivered job is reserved
            # for the automatic writer and would lock the manual submitter out.
            self.db.job(job, "assigned", str(exc)[:240])
            raise
        except (ProofError, OSError, ValueError) as exc:
            self.db.job(job, "rejected", str(exc)[-4500:])
            raise
        self.db.frontier(report)
        review = any(t["id"] == task and t["action"] == "review" for t in report["ready"])
        self.db.job(job, "awaiting_review" if review else "accepted", message, **acceptance_fields(project, task))
        if report["state"] == "done" and not self.db.pending() and not self.db.messages():
            with Session._internal(self.db, project, "system:verifier") as verifier:
                report = verifier.call("verify.run")
            self.db.frontier(report)
            with attributed(
                actor="system:verifier",
                actor_type="system",
                role="verifier",
                channel="runtime",
                run_id=self.db.id,
            ):
                self.db.state("completed", "Lean 核验、实际引用及下游检查通过")
        return dict(task=task, accepted=not review, state=self.db.info()["state"])
