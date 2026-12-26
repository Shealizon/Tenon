"""One role, one run, one checked path for all task tools."""

from contextlib import nullcontext
import hashlib
import json
import secrets
from time import monotonic

from .declarations import (
    StaleCandidate,
    conditional_location,
    module_imports,
    new_block,
    preview,
    render,
    source_header,
)
from .lean import LeanInputsChanged, LeanTools
from .parallel import ToolQueue, conflicts, dispatch_conflicts, proposal_interfaces
from .proof import ProofError, ProofProject, RouteBusy, VerificationLimit, inside, preview_imports, read
from .report import save_review
from .roles import Roles
from .scheduling import review_errors, unfinished_proof
from .scope import assign, delivery, manager_context, mandate
from .source import source_lookup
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
        self._lean_timing = {}
        self._submission = None
        self._submitter = None
        self._route_idle = frozenset()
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
                    elif tool == "plan.route":
                        self._authorize(project, "task.context", ref, None, {"view": "interfaces"}, plan=plan)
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

    def _call(self, name, origin, /, *, task=None, workspace=None, **args):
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
                if name in ("proof.edit", "proof.submit", "task.propose", *BLOCK_TOOLS):
                    self._check_assignment(task, resolved)
                outcome = "failed"
                validate(name, args)
                details["auth_ms"] = round((monotonic() - loaded) * 1000)
                op = project.operation(**trace) if project else nullcontext({})
                with attributed(**trace, **details), op as receipt:
                    checking = name == "proof.edit" and args.get("check")
                    if name in ("verify.run", "proof.submit", "lean.search") or name in _LEAN or checking:
                        self.db.event("tool_started", actor.name)
                    executing = monotonic()
                    try:
                        result = self._execute(project, name, task, resolved, workspace, args, snapshot)
                    except LeanInputsChanged:
                        # Checking releases the read lease. Re-authorize the query on
                        # the new plan and rebuild the preview once, never replay a write.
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
                    if name in ("proof.edit", "proof.read", *BLOCK_TOOLS):
                        details["revision"] = result["revision"]
                    if name in BLOCK_TOOLS and "decl" in args:
                        details["decl"] = args["decl"]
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
                    if name == "plan.split":
                        # Capture each layer, including later extensions and reuse.
                        details["children"] = [c if isinstance(c, str) else c["id"] for c in args["children"]]
                outcome = "success"
                return result
        except Exception as exc:
            details["error_type"] = type(exc).__name__
            if isinstance(exc, RouteBusy) and origin == "model" and actor.name.startswith("manager:"):
                outcome = "waiting"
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
                and outcome != "denied"
                and spec
                and spec.writes
                and name not in _ADMIN
                and not self.db.owned()
            ):
                save_review(self.db)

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
            # Keep explicit CLI/Python inventory reads intact. Codex can request
            # file.list or indexed lean.search instead of walking every module.
            context = p.context(task, list_files=self._channel != "codex", plan=snapshot)
            if args.get("view") == "parent":
                from .model_view import parent_page

                return parent_page(context["task"], args.get("offset", 0))
            manager = manager_context(self.db, p, task, reusable=self.actor.role == "manager", plan=snapshot)
            if manager:
                context["manager"] = manager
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
            self.db.event("proposal", self.actor.name, goal=task, message=args["message"])
            return dict(task=task, proposed=True)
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
            route = p.route(task, protected=protected, **args)
            stale = set(route["detached"]) | {task}
            for job in pending:
                if job["goal"] in stale:
                    self.db.job(job, "superseded", "新路线已生效，取消未开始的分工")
            for job in self.db.conditions():
                if job["goal"] in stale:
                    self.db.job(job, "invalidated", args.get("reason") or "所在路线已变更")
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
            reason = (
                args["reason"] if source == task else f"{task} 检验未通过，原命题尚未证伪。{args['reason']}"
            )
            for parent in (manager or {}).get("parents", []):
                self.db.event("issue_opened", self.actor.name, goal=parent, source=source, detail=reason)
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

    def _saved(self, task):
        with self.db.connect() as db:
            return self.read_draft(db, task)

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

    def _save_draft(
        self, task, proof, revision, diagnostics=None, *, parts=None, base=None, blocks=None, reserve=None
    ):
        with self.db.connect(write=True) as db:
            db.execute("""CREATE TABLE IF NOT EXISTS drafts(
                task TEXT PRIMARY KEY, revision INTEGER NOT NULL, author TEXT,
                updated TEXT NOT NULL, proof TEXT NOT NULL, diagnostics TEXT, parts TEXT, base TEXT)""")
            columns = {r["name"] for r in db.execute("PRAGMA table_info(drafts)")}
            for column in ("parts", "base", "blocks"):
                if column not in columns:
                    db.execute(f"ALTER TABLE drafts ADD COLUMN {column} TEXT")
            old = db.execute(
                "SELECT revision,author,updated,base FROM drafts WHERE task=?", (task,)
            ).fetchone()
            if revision != (old["revision"] if old else 0):
                head = dict(old) if old else dict(revision=0, base=None)
                raise DraftChanged("草稿已变更，请重新读取后再提交", head, head["base"] or base, "revision")
            if diagnostics is None:
                db.execute(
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

    def _edit_block(self, project, task, tool, args, blocks, parts, plan):
        if not self._can_extend(project, task, plan):
            raise RunError("预设或否定声明不能扩展")
        if tool == "leanblock.reset":
            added = {part["decl"] for part in blocks["modules"]}
            blocks.update(modules=[], reuse=[])
            return [p for p in parts if p["decl"] not in added]
        name = args["decl"]
        if tool == "leanblock.use":
            if name not in blocks["reuse"]:
                blocks["reuse"].append(name)
            return parts
        modules = blocks["modules"]
        index = next((i for i, m in enumerate(modules) if m["decl"] == name), len(modules))
        prior = project.extended(task, modules[:index], blocks["reuse"])
        modules[index : index + 1] = [new_block(prior, tool, name, args["signature"])]
        return [p for p in parts if p["decl"] != name] + [dict(decl=name, body=args["body"])]

    def _checking(self, workspace, kind):
        if not self._queue:
            return nullcontext()
        return self._queue.checking(self._lean, (workspace, kind), timing=self._lean_timing)

    def _header_failure(self, task, target):
        """Coordinator-only check. Never use an agent's prose or a proof-body
        error as evidence that a declaration itself cannot elaborate."""
        ws = target["workspace"]
        text = target["header"].rstrip() + "\n  skip\n"
        # The caller holds a read lease. Release it while using the normal
        # Lean slot and keep the timing off the next model tool result.
        timing = {}
        with self._queue.checking(self._lean, (ws, "draft"), timing=timing):
            try:
                check = self._lean.check(self._project._workspace(ws), target["file"], text)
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
        with self._checking(ws, "type"):
            return query(folder, header=header, revision=revision, **args)

    def _draft(self, project, tool, task, ws, args, plan):
        draft = self._saved(task)
        if (
            tool in ("proof.read", "proof.edit", "lean.check", "lean.diagnostics")
            and (draft.get("modules") or draft.get("reuse"))
            and project.premises(task, plan)
        ):
            # The old job retains its whole bundle. Conditional proofs cannot
            # take unpublished auxiliary modules into a changed set of premises.
            draft.update(modules=[], reuse=[], parts=[], diagnostics=None)
        revision = draft["revision"]
        if args.get("revision", revision) != revision:
            head = project.extended(task, draft.get("modules", []), draft.get("reuse", []))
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
        if tool in BLOCK_TOOLS:
            parts = self._edit_block(project, task, tool, args, blocks, parts, plan)
        target = project.extended(task, **blocks)
        base = project.base(task, target)
        if args.get("base", base) != base:
            if self._submission:
                raise StaleCandidate("声明、依赖或编译环境已更新，请在新版本上重试")
            raise DraftChanged("候选基准版本已过期，请重新读取任务", draft, base, "base")
        stale = draft["base"] is not None and draft["base"] != base
        if (
            stale
            and tool in ("proof.submit", "proof.edit")
            and ("proof" not in args or (target.get("modules") and "parts" not in args))
        ):
            raise DraftChanged("草稿依据的输入已变化，请重新读取、检查并保存所有正文", draft, base, "base")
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
        premises = project.premises(task, plan)
        text = (
            project.provisional(task, premises, proof, plan=plan)
            if premises
            else preview(target, render(target, proof, parts))
        )
        if tool == "lean.diagnostics":
            saved = json.loads(draft["diagnostics"])
            if (
                stale
                or (saved.get("task"), saved.get("revision"), saved.get("base")) != (task, revision, base)
                or saved.get("input_hash") != hashlib.sha256(text.encode()).hexdigest()
            ):
                return dict(task=task, revision=revision, result=None, stale=True)
            return dict(task=task, revision=revision, result=saved)
        first_line = len(target["header"].rstrip().splitlines()) + 1
        if premises:
            first_line = text.partition(":= by\n")[0].count("\n") + 2
        if target.get("modules"):
            tail = target["header"].rstrip().splitlines()[-1]
            first_line = text.rpartition(tail + "\n")[0].count("\n") + 2
        if tool in ("proof.read", "proof.edit", *BLOCK_TOOLS):
            if tool != "proof.read":
                contested = self._save_draft(
                    task,
                    proof,
                    revision,
                    parts=parts,
                    base=base,
                    blocks=blocks,
                    reserve=args.get("decl") if tool.endswith(".create") else None,
                )
                draft = self._saved(task)
                revision += 1
                if draft["revision"] != revision:
                    raise DraftChanged("保存后草稿已被更新", draft, draft["base"], "revision")
                if contested:
                    draft["notice"] = "同名提案已暂存，提交候选后由 Manager 裁决。"
            draft.pop("diagnostics")
            draft["stale"] = stale and tool == "proof.read"
            draft["base"] = base
            view = dict(**draft, workspace=ws, file=target["file"], text=text, first_proof_line=first_line)
            if not args.get("check"):
                return view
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
            try:
                if self._project is None:
                    project.build(task)
                if tool == "lean.goals":
                    result = self._lean.goals(
                        *params, line=args.get("line", first_line), column=args.get("column", 3), **options
                    )
                else:
                    result = self._lean.check(*params, **options)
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
        current = proof == draft["proof"] and parts == draft["parts"]
        result.update(task=task, revision=revision if current else None, base=base)
        if current and self.db.info()["state"] not in FINISHED:
            self._save_draft(task, proof, revision, diagnostics=result, base=base)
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

    def _integrate(self, project, task, job_id, candidate):
        blocks = {k: candidate[k] for k in ("modules", "reuse") if candidate.get(k)}
        target = project.extended(task, **blocks)
        details = self._integration_details(
            target, task, job_id, candidate, project._call.get()[0]["call_id"]
        )
        self.db.event("integration_started", "system:runtime", **details)
        try:
            submit = self._submitter or project.submit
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
        self.db.job(job, "awaiting_review" if review else "accepted", message)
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
