"""Bounded coordination. Models only propose data. One writer submits to Tenon."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager, nullcontext
from functools import partial
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import signal
import sqlite3
import subprocess
import sys
import textwrap
import threading
import time

from tenon.kernel_gate import (
    CALLER_HEARTBEATS,
    HEARTBEAT_RETRY,
    heartbeat_limit,
    heartbeat_timeout,
    lean_errors,
)
from tenon.plan import Plan
from tenon.portable import BACKGROUND_FLAGS, handoff, private_dir, received

from . import budget, draft_intent
from .acquisition import Acquisitions
from .activity import readings
from .conditional import PremiseTimeout
from . import connections, flash, model_language, model_view, role_models
from .codex import Codex, CodexCancelled, CodexError, CodexTimeout, CredentialError, worker_environment
from .declarations import (
    StaleCandidate,
    block_file,
    dynamic_target,
    exact_problem,
    generated_caller,
    lake_libraries,
    module_imports,
    module_name,
    original_layout,
    outputs,
    reject_commands,
    reservations,
)
from .editor_wait import DiagnosticUnavailable
from .lean import LeanInputsChanged
from .parallel import (
    CHECKPOINT_LIMIT,
    EARLY_PROOFS,
    ToolQueue,
    checkpoint_batch,
    conflicts,
    dispatch_conflicts,
    next_limit,
    proof_family,
    proof_groups,
    proposal_interfaces,
    proposal_peer,
    source_names,
)
from .proof import (
    CallerError,
    UnusedInputs,
    DependencyError,
    ProofError,
    ProofProject,
    VerificationLimit,
    condition_imports,
    condition_key,
    read,
    write,
)
from .proof_batch import (
    SOLO_CLAIMS,
    ProofBatch,
    batches,
    compatible,
    frontier_limit,
    partition,
    publication,
    strategy_for,
)
from .protocol import (
    ANSWER,
    OWNER_CHAT_GUIDE,
    PaperRequest,
    bounded_result,
    can_preview,
    conflict_request,
    delivery_request,
    direct_goal,
    manager_request,
    obj,
    owner_messages,
    owner_request,
    paper_context,
    progress_feedback,
    proof_request,
    scheduling_hint,
)
from .report import save_review
from .recovery import MISSING_MATHLIB, auto_checkpoint, diagnostic_file, inspect_run, require_ok
from .route_wait import RouteBusy, RouteWait
from .roles import builtin_prover, planner, worker_slots
from .slots import MAX_SLOTS, SlotsChanged, model_slot, project_scope
from .scheduling import (
    DIRECT_TRIAL_TURNS,
    GROUP_CLAIMS,
    Policy,
    SingleProgress,
    effective_mode,
    review_errors,
)
from .scope import delivery, latest, layered_frontier, managed_scopes, management_log, mandate, materialize
from .session import ELABORATION_ERRORS, DispatchWait, DraftChanged, Session, probe_status
from .stagnation import acceptance_fields, progress_fields
from .state import (
    BudgetExhausted,
    Halt,
    InboxWindow,
    Journal,
    JournalBusy,
    RunError,
    _task_id,
    attributed,
    encode,
    journal_diagnostic,
    model_attempt,
    proof_slot,
    proposes_modules,
    record,
    task_scope,
    transient_io,
)
from .tools import BLOCK_TOOLS, TOOLS, independent_read, validate


_OUTSIDE_FRONTIER = "重新读取计划后此项不在可领取范围"


class RouteConflict(ProofError):
    def __init__(self, child, owner, decl):
        self.child, self.owner = child, owner
        super().__init__(
            f"路线未写入。{child} 与 {owner}（{decl}）冲突。请用 task.context 查阅 {owner}，"
            "接口一致时用 reuse 引用，否则改名。"
        )


class SessionDeferred(Exception):
    """The worker could not open its session. No model call has started."""


class IdleHalt(Halt):
    """Only the drained scheduler may request a project-level stall audit."""


class CheckDeferred(Halt):
    """The candidates remain durable and unrelated work can continue."""

    def __init__(self, jobs, error):
        self.jobs = {j["id"]: j["goal"] for j in jobs}
        super().__init__("blocked", str(error))


class BranchClosed(SessionDeferred):
    """A pending turn no longer has an open path to the project goal."""


class ReviewTimeout(CodexTimeout):
    """Consecutive API deadlines on a single reviewable proof turn."""


class OutputDeferred(CodexError):
    """An API response failed local validation. No action was dispatched."""

    def __init__(self, agent, key, model, error):
        super().__init__("模型回复格式异常", "invalid_output")
        self.agent, self.key, self.model = agent, key, model
        self.task_id = _task_id.get()
        self.diagnostic = getattr(error, "diagnostic", "invalid_output")
        self.repairable = bool(getattr(error, "correction", None))


class Control:
    """Poll only while a call is in flight. A pause never tears a Lean commit."""

    def __init__(self, journal):
        self.journal = journal
        self.signal = threading.Event()
        self.cancel_workers = threading.Event()
        self.until = 0
        self.request = "run"

    def poll(self):
        if self.signal.is_set() or self.cancel_workers.is_set():
            return "pause"
        if time.monotonic() >= self.until:
            self.request = self.journal.requested()
            self.until = time.monotonic() + 0.15
        return self.request

    def is_set(self):
        return self.poll() in ("stop", "pause")

    def checkpoint(self, *, boundary=False):
        self.until = 0
        Halt.check(self.poll(), boundary=boundary)


class AlternativeStop(threading.Event):
    """An obsolete backup can stop without pausing any ordinary worker."""

    def __init__(self, control):
        super().__init__()
        self.control = control

    def is_set(self):
        return super().is_set() or bool(self.control and self.control.is_set())


def _suspend_total():
    """Seconds suspended since boot. Never infer sleep from a wall-clock adjustment."""
    try:
        if hasattr(time, "CLOCK_UPTIME_RAW"):  # Darwin
            return time.clock_gettime(time.CLOCK_MONOTONIC_RAW) - time.clock_gettime(time.CLOCK_UPTIME_RAW)
        if hasattr(time, "CLOCK_BOOTTIME"):  # Linux
            return time.clock_gettime(time.CLOCK_BOOTTIME) - time.monotonic()
    except OSError:  # Clock constants can be newer than the kernel.
        pass
    return None


def _current_sender(agents, name, sender, model, thread):
    """A reply from a superseded transport cannot acknowledge the current session."""
    return (
        agents.clients.get(name) is sender and sender.model == model
        and getattr(sender, "_thread", thread) == thread
    )


class _ProofContext:
    """Continuity of one assignment, never shared between workers or retries of the job."""

    def __init__(self):
        self.thread = None
        self.sender = None
        self.page_current = None

    def needs_refresh(self, agents, name, model, thread, schema):
        if self.page_current and not self.page_current():
            return True
        if thread and (model, thread) == self.thread and not self.lost(agents, name):
            return False
        return self.page_current is not None or draft_intent.without_offer(schema) is not None

    def lost(self, agents, name):
        if self.sender is None:
            return False
        return (
            not self.thread or not _current_sender(agents, name, self.sender, *self.thread)
            or (not connections.is_api(self.thread[0]) and name in agents.compacted)
        )


class _PaperDelivery:
    """A successful turn can acknowledge only its own attached receipt."""

    def __init__(self, model, thread):
        self.model = model
        self.thread = thread
        self.origin = None
        self.paper = None

    def covers(self, paper, model, thread, client):
        return (
            thread and self.model == model and self.paper == paper and paper is not None
            and (self.thread == thread or (not self.thread and self.origin is client))
        )


class Agents:
    """Each model turn borrows capacity. Idle conversations hold no slots."""

    RETRY_DELAYS = (1, 2, 4)
    TRANSIENT = {
        "wake",
        "transport",
        "timeout",
        "interrupted",
        "api_connection",
        "api_error",
        "server_busy",
        "rate_limit",
    }
    GLOBAL = {
        "authentication",
        "usage_limit",
        "model_unavailable",
        "client_config",
        "client_unavailable",
        "unsupported_protocol",
    }

    def __init__(self, journal, control, config):
        self.db = journal
        self.control = control
        self.config = config
        self.workers = worker_slots(config)
        self.manager = planner(config)
        self.contact = "owner" if config.get("owner") == "llm" else self.manager
        self.clients = {}
        self.manuscripts = {}
        self.compacted = set()
        self.steering = None
        self.limit = config.get("max_agents", 4)
        if self.limit < 1:
            raise RunError("模型并发上限须为正数")
        self.condition = threading.Condition()
        self.quota_lock = threading.Lock()
        self.quota_error = None
        self.reserving = {}
        self.active = self.reserving.keys()
        self.issued = set()
        self.exploring = None
        self.waiting = []
        self.inbox_open = False
        self.started = 0
        self.outage = None
        self.credential_issue = None
        self.incidents = {}
        self.format_guidance = {}
        self.pruned = frozenset()

    def _check_admission(self, chat, *, waiting=False):
        if self.control and not chat and (not waiting or self.control.poll() != "run"):
            self.control.checkpoint(boundary=True)
        if self.outage:
            if self.credential_issue:
                raise CredentialError(self.credential_issue)
            if self.outage == "unsupported_protocol":
                raise CodexError("本机 Codex CLI 不支持会话归属校验，请更新运行环境后继续", self.outage)
            raise CodexError("模型服务异常，已停止新请求。恢复后可用 resume 续跑", self.outage)

    def _success(self):
        with self.condition:
            self.incidents.clear()

    def _failure(self, name, key, exc, model=None, *, suspended_at=None):
        category = exc.category or "unknown"
        if isinstance(exc, CodexTimeout):
            category = "timeout"
        elif isinstance(exc, CodexCancelled):
            category = "interrupted"
        if category not in self.GLOBAL and category not in self.TRANSIENT:
            return category
        suspended = _suspend_total()
        # Broken connections spanning a suspend are correlated locally. Only
        # fresh requests can establish a shared outage after wake.
        if (
            category in ("transport", "timeout", "api_connection")
            and suspended_at is not None
            and suspended is not None
            and suspended - suspended_at >= 1
        ):
            return "wake"
        with self.condition:
            # Other admitted calls can still finish, including their handoff.
            # Repeated failures across distinct tasks suggest a shared outage.
            now = time.monotonic() + (suspended or 0)
            first, when = self.incidents.get(category, (key, now))
            shared = category in self.TRANSIENT and first != key and now - when <= 30
            if not self.outage and (category in self.GLOBAL or shared):
                if isinstance(exc, CredentialError):
                    self.credential_issue = exc.message
                self.outage = category
                self.db.event("model_service_paused", name, model=model, category=category, shared=shared)
                self.condition.notify_all()
            self.incidents[category] = (key, now)
        return category

    def _backoff(self, delay, chat):
        until = time.monotonic() + delay
        with self.condition:
            while True:
                self._check_admission(chat, waiting=True)
                remaining = until - time.monotonic()
                if remaining <= 0:
                    return
                self.condition.wait(min(0.15, remaining))

    def manuscript(self, name, path):
        """Each Manager/Owner has one durable thread. Re-send after restart or compaction."""
        receipt = self.manuscripts.get(name)
        known = receipt.paper[0] if receipt and receipt.paper else None
        return paper_context(path, known_version=known)

    def _preview(self, **data):
        # A single ephemeral snapshot bridges the detached process and monitor.
        # No partial replies in the event log, checkpoints or accepted dialogue.
        path = self.db.path / "owner-live.json"
        try:
            if data:
                write(path, encode(data))
            else:
                path.unlink(missing_ok=True)
        except OSError:
            pass  # A failed preview cannot interrupt or repeat a model call.

    def configure(self, limit):
        with self.condition:
            if limit != self.limit:
                self.limit = limit
                self.condition.notify_all()

    def snapshot(self):
        with self.condition:
            running = [task for name, task in self.reserving.items() if name in self.issued]
            waiting = [task for name, task in self.reserving.items() if name not in self.issued]
            waiting.extend(t[3] for t in sorted(self.waiting, key=lambda t: t[0]))
            return dict(
                limit=self.limit,
                running=len(running),
                waiting=len(waiting),
                running_tasks=running,
                waiting_tasks=waiting,
                reason="等待在途请求结束" if len(running) > self.limit else "",
            )

    @contextmanager
    def _slot(self, name, goal, priority, chat, alternative=None, *, announce=True, role=None, spare=False):
        """Owner messages lead. Other tickets age one level per wave, FIFO on ties."""
        with self.condition:
            if spare and (
                self.waiting or name in self.active or len(self.active) >= self.limit
                or self.db.has_messages(self.control)
            ):
                raise SessionDeferred("优先处理正式任务")
            if alternative:
                # Leave a seat for the primary even between its tool calls.
                reserved = int("prover:" + goal not in self.active)
                if (
                    self.exploring
                    or name in self.active
                    or self.waiting
                    or self.db.has_messages(self.control)
                    or len(self.active) + reserved >= self.limit
                ):
                    raise SessionDeferred("没有空闲模型席位")
            if announce:
                self.db.event("task_queued", name, priority=priority, **({"goal": goal} if goal else {}))
            rank = -1 if priority < 0 else self.started + priority * self.limit
            ticket = (rank, name, object(), _task_id.get() or name)
            self.waiting.append(ticket)
            if name == "owner":
                # The ticket now protects the slot. Never reserve capacity
                # during an Owner tool read that may itself wait for a writer.
                self.inbox_open = False
            try:
                while True:
                    self._check_admission(chat, waiting=True)
                    if goal in self.pruned and role != "doctor":
                        raise BranchClosed(goal)
                    # One Codex connection cannot run two turns on the same thread.
                    if len(self.active) < self.limit:
                        ready = (t for t in self.waiting if t[1] not in self.active)
                        if (
                            min(ready, default=None, key=lambda t: t[0]) is ticket
                            # A message may have committed just before a worker
                            # finished, before the inbox reader could enqueue it.
                            and not (
                                self.inbox_open
                                and len(self.active) + 1 == self.limit
                                and self.db.has_messages(self.control)
                            )
                        ):
                            self._check_admission(chat)
                            self.reserving[name] = ticket[3]
                            if alternative:
                                self.exploring = (alternative, AlternativeStop(self.control))
                            self.started += 1
                            break
                    if alternative or spare:
                        raise SessionDeferred("优先处理排队任务")
                    self.condition.wait(0.15)
            finally:
                self.waiting.remove(ticket)
                self.condition.notify_all()
        try:
            # Cross-process admission includes Pilot and Curator. Charge only
            # after admission, and keep the lease through the model_result.
            def check():
                self._check_admission(chat, waiting=True)
                return False

            # Choose the route only after the task wins its position in the queue.
            config = json.loads(self.db.rows("SELECT config FROM run")[0]["config"])
            route = role_models.selected(config, role)
            if self.quota_error and not chat and not connections.is_api(route):
                raise BudgetExhausted(self.quota_error)
            with (
                connections.connection_slot(
                    self.db.home,
                    route,
                    check,
                    roles=dict(config.get("role_models", {}), default=config.get("model")),
                ) as pricing,
                model_slot(
                    self.db.home, name.partition(":")[0], limit=lambda: self.limit, cancelled=check,
                    scope=project_scope(self.db.id, config),
                ) as index,
            ):
                yield index, route, pricing
        finally:
            with self.condition:
                self.reserving.pop(name)
                self.issued.discard(name)
                if alternative:
                    self.exploring = None
                self.condition.notify_all()

    def retire_alternative(self, job_id):
        with self.condition:
            if self.exploring and self.exploring[0] == job_id:
                # A cancelled, unmetered turn makes token accounting incomplete.
                # Let metered requests settle if either spend guard is enabled.
                if not self.db.rows(
                    "SELECT coalesce(json_extract(config, '$.max_tokens'), "
                    "json_extract(config, '$.max_api_cents')) AS cap FROM run"
                )[0]["cap"]:
                    self.exploring[1].set()

    @contextmanager
    def proof_session(self, name):
        """Keep tools in one live worker. Retries reopen the durable task thread."""
        try:
            yield
        finally:
            client = self.clients.pop(name, None)
            if client:
                client.close()

    def _client(self, name, slot, proof, model, *, isolated=False):
        # Codex checks the originating directory on resume. A proof task can
        # move to another worker without sharing that worker's other history.
        if name.startswith("doctor:"):
            scope = "diagnose-" + hashlib.sha256(name.encode()).hexdigest()
        elif name.startswith(("director:", "manager:")):
            scope = "plan-" + hashlib.sha256(name.encode()).hexdigest()
        else:
            scope = slot or proof_slot(proof)
        directory = self.db.path / "sessions" / ("reporter" if isolated else scope)
        # A changed role model reopens the same durable thread with the new
        # settings. Other roles and turns already in flight stay untouched.
        client = self.clients.get(name)
        if client and (client.cwd != directory or client.model != model):
            self.clients.pop(name).close()
        if name not in self.clients:
            private_dir(directory, parents=True)

            def on_event(kind, data):
                if (
                    not isolated
                    and not data.get("ephemeral")
                    and kind in ("thread_started", "thread_resumed")
                ):
                    self.db.thread(name, data["thread_id"], proof=proof)
                if kind == "context_compacted" and not data.get("refreshed") and self.clients.get(name) is client:
                    receipt = self.manuscripts.get(name)
                    if not (receipt and receipt.thread and data.get("thread_id")
                            and data["thread_id"] != receipt.thread):
                        self.compacted.add(name)
                        self.manuscripts.pop(name, None)
                if kind == "turn_steered" and name == self.contact and self.steering:
                    self.steering()
                self.db.event(kind, name, **data)

            options = dict(model=model, timeout=self.config["timeout"], on_event=on_event)
            client = self.clients[name] = (
                connections.client(directory, home=self.db.home, **options)
                if connections.is_api(model)
                else Codex(directory, executable=self.config["codex"], home=self.db.home, **options)
            )
        return self.clients[name]

    def diagnose(self, goal, evidence, *, spare=False):
        """Isolated advice. Only an unanswered transport across sleep can retry once."""
        from .protocol import doctor_request

        request = doctor_request(goal, evidence)
        name = "doctor:" + goal
        for attempt in range(2):
            with (
                task_scope("diagnose:" + goal),
                attributed(
                    actor=name,
                    actor_type="llm",
                    role="doctor",
                    task="diagnose",
                    channel="codex",
                    run_id=self.db.id,
                ),
                self.proof_session(name),
                self._admit(name, "diagnose", request, "doctor", False, goal, 0, spare=spare) as lease,
            ):
                suspended_at = _suspend_total()
                try:
                    answer = self._turn(name, "diagnose", request, lease)
                except CodexError as exc:
                    category = self._failure(name, name, exc, lease[2], suspended_at=suspended_at)
                    self._check_admission(False)
                    if category != "wake" or attempt or spare:
                        raise
                else:
                    self._success()
                    return answer
            # Release the lease before backoff. A fresh admission rechecks
            # cancellation, quota, slots and the model budget.
            self.db.event("model_retry", name, category="wake", retry=1, delay_ms=3000)
            self._backoff(3, False)

    def search_paper(self, name, goal, title):
        """Last resort for a public citation. Never attach the planning conversation."""
        from . import pilot_web

        role = name.partition(":")[0]
        query = "在 arxiv.org 查找原论文摘要页 " + title
        pilot_web.validate(query)
        with self._admit(name, "reference", (query, None), role, False, goal, 3) as lease:
            start = time.monotonic()
            success = False

            def search_turn(client, prompt, schema):
                # Record usage, but never replace the planning thread with the
                # ephemeral web thread or persist raw search results.
                def observe(kind, data):
                    if kind in ("turn_started", "token_usage", "rate_limits", "request_rejected"):
                        self.db.event(kind, name, **data)

                client.on_event = observe
                return client.turn(prompt, schema, cancel=self.control, effort=lease[3])

            try:
                data = pilot_web.search(
                    query,
                    lease[2],
                    self.config["codex"],
                    search_turn,
                    home=self.db.home,
                    language=self.config.get("language"),
                )
                success = not data.get("error") or bool(data["results"])
                return [item["url"] for item in data["results"]]
            except CodexCancelled:
                self._check_admission(False)
                raise
            except CredentialError as exc:
                self._failure(name, goal, exc, lease[2])
                raise
            finally:
                self.db.end_turn(name, round((time.monotonic() - start) * 1000), success)

    def turn(
        self,
        name,
        task,
        request,
        *,
        messages=None,
        chat=False,
        proving=False,
        priority=3,
        complex_plan=False,
        refresh=None,
        reuse=None,
        alternative=None,
        members=(),
        review_timeouts=False,
        proof_context=None,
    ):
        """A new Prover may supply (job, related goals[, preferred goals]) for admission."""
        if not isinstance(name, str) or not isinstance(task, str) or not task:
            raise RunError("缺少任务或会话名称")
        branch = name.partition(":")[2] if name.startswith(("director:", "manager:")) else None
        if proving:
            valid = builtin_prover(name, task, self.config)
        else:
            valid = name in (self.manager, self.contact) or (branch and task == "plan")
        if not valid or (alternative and (not branch or chat or proving)):
            raise RunError("该智能体没有相应的项目或证明会话")
        role = "prover" if proving else self.manager if branch else name
        if name == "owner" and (task in ("steering", "chat") or messages):
            priority = -1
        elif not proving and task in ("conflict", "steering", "escalation"):
            priority = 0
        with attributed(
            actor=name, actor_type="llm", role=role, task=task, channel="codex", run_id=self.db.id
        ):
            key = "prover:" + task if proving else name
            rebuilt = False
            correction = self.format_guidance.pop(key, "")
            repair = ""
            timeouts = 0
            for attempt in range(len(self.RETRY_DELAYS) + 1):
                refreshed = bool(refresh and ((attempt and repair != "correct") or name in self.compacted))
                if refreshed:
                    request = refresh()
                    self.compacted.discard(name)
                outgoing = (request[0] + "\n" + correction, request[1]) if correction else request
                with (
                    self.proof_session(name) if alternative else nullcontext(),
                    self._admit(
                        name,
                        task,
                        outgoing,
                        role,
                        complex_plan,
                        task if proving else branch,
                        priority,
                        chat=chat,
                        proving=proving,
                        reuse=reuse if not attempt and not correction else None,
                        alternative=alternative,
                        members=members,
                        attempt=attempt,
                        trigger=("correction" if correction else "retry_refresh" if attempt and refreshed
                                 else "retry" if attempt else "context_refresh" if refreshed else None),
                    ) as lease,
                ):
                    suspended_at = _suspend_total()
                    try:
                        answer = self._turn(
                            name,
                            task,
                            request,
                            lease,
                            messages=messages if name == self.contact else None,
                            chat=chat,
                            proving=proving,
                            alternative=alternative,
                            refresh=refresh,
                            correction=correction,
                            isolated_retry=repair == "isolate",
                            members=members,
                            proof_context=proof_context,
                        )
                    except CodexError as exc:
                        # An explicit, unmetered read-only chat must not
                        # trigger background retries or reset a work thread.
                        if chat or (alternative and not isinstance(exc, CredentialError)):
                            raise
                        self._check_admission(chat)
                        category = self._failure(name, key, exc, lease[2], suspended_at=suspended_at)
                        self._check_admission(chat)
                        timeouts = timeouts + 1 if category == "timeout" else 0
                        if review_timeouts and timeouts >= 2 and connections.is_api(lease[2]):
                            raise ReviewTimeout("模型连续两次请求超时，请复核任务粒度与证明路线。") from exc
                        # Never resume a thread that attempted a native action. Retry only
                        # known, recoverable violations, with normal admission and charging.
                        unsafe = category in ("tool_violation", "unsubmitted_action", "unsupported_item")
                        if unsafe:
                            if repair != "isolate":
                                self.db.reset_task(key, if_present=True)
                            self.db.event(
                                "response_rejected",
                                name,
                                category=category,
                                diagnostic=getattr(exc, "diagnostic", category),
                            )
                            if (
                                not rebuilt
                                and category != "unsupported_item"
                                and attempt < len(self.RETRY_DELAYS)
                            ):
                                repair = "isolate"
                                rebuilt = True
                                correction = "本轮操作未执行。请仅在最终 JSON 中提交一项 Tenon 操作，等待下一轮返回结果。"
                                self.db.event(
                                    "model_retry",
                                    name,
                                    category=category,
                                    repair=repair,
                                    retry=attempt + 1,
                                    delay_ms=0,
                                )
                                continue
                        missing = category == "thread_missing" and not rebuilt
                        invalid = category == "invalid_output" and connections.is_api(lease[2])
                        fix = getattr(exc, "correction", "") if invalid else ""
                        # Keep the short turn for a precise correction. Rebuild only
                        # on a second miss, from the durable draft and tool result.
                        if attempt == len(self.RETRY_DELAYS) or not (
                            missing
                            or (fix and not rebuilt)
                            or (category in self.TRANSIENT and repair != "isolate")
                        ):
                            if branch or proving:
                                self.db.event(
                                    "task_deferred",
                                    name,
                                    goal=task if proving else branch,
                                    category=category,
                                    detail=str(exc),
                                )
                            if invalid:
                                raise OutputDeferred(name, key, lease[2], exc) from exc
                            raise
                        fields = {}
                        if fix:
                            repair = "rebuild" if repair else "correct"
                            correction = fix
                            fields.update(
                                repair=repair, diagnostic=getattr(exc, "diagnostic", "invalid_output")
                            )
                        if missing or (fix and repair == "rebuild"):
                            self.db.reset_task(key)
                            rebuilt = True
                        delay = 0 if missing or fix else self.RETRY_DELAYS[attempt]
                        if category == "wake":
                            delay = max(delay, 3)
                        self.db.event(
                            "model_retry",
                            name,
                            category=category,
                            retry=attempt + 1,
                            delay_ms=round(delay * 1000),
                            **fields,
                        )
                    else:
                        self._success()
                        return answer
                # A failed RPC never directly executes a tool. Only a
                # successful response becomes an action outside this loop.
                self._backoff(delay, chat)

    @contextmanager
    def _admit(
        self,
        name,
        task,
        request,
        role,
        complex_plan,
        goal,
        priority,
        *,
        chat=False,
        proving=False,
        reuse=None,
        alternative=None,
        members=(),
        spare=False,
        attempt=0,
        trigger=None,
    ):
        """Reserve only for the RPC. Quota refresh and budget waits hold no lease."""
        queued = time.monotonic()
        announce = True
        while True:
            try:
                with self._slot(
                    name, goal, priority, chat, alternative, announce=announce, role=role, spare=spare
                ) as resources, model_attempt(self.db.id, name, task, attempt=attempt, trigger=trigger):
                    index, route, pricing = resources
                    announce = False
                    # The parent can close while this worker waits for a shared slot.
                    if role != "doctor" and (goal in self.pruned or not self.pruned.isdisjoint(members)):
                        raise BranchClosed(goal)
                    lease = self.db.begin_turn(
                        name,
                        task,
                        limited=not chat,
                        proving=proving,
                        role=role,
                        complex_plan=complex_plan,
                        queue_ms=round((time.monotonic() - queued) * 1000),
                        slot_index=index,
                        prompt_chars=len(request[0]) if isinstance(request[0], str) else None,
                        reuse=reuse,
                        alternative=alternative,
                        spare=spare,
                        route=route,
                        pricing=pricing,
                    )
                    with self.condition:
                        self.issued.add(name)
                    yield lease
                    return
            except SlotsChanged as exc:
                self.configure(exc.limit)
            except budget.RefreshQuota:
                if alternative or spare:
                    raise SessionDeferred("订阅额度待刷新")
                with self.quota_lock:
                    self._check_admission(chat)
                    if self.quota_error:
                        raise BudgetExhausted(self.quota_error)
                    try:
                        budget.refresh(
                            self.db, self.config["codex"], wait=lambda delay: self._backoff(delay, chat)
                        )
                    except BudgetExhausted as exc:
                        self.quota_error = str(exc)
                        raise
            except budget.AwaitResponse:
                if alternative or spare:
                    raise SessionDeferred("响应预算已预留")
                with self.condition:
                    self.condition.wait(0.75)
            self._check_admission(chat)

    def _turn(
        self,
        name,
        task,
        request,
        lease,
        *,
        messages=None,
        chat=False,
        proving=False,
        alternative=None,
        refresh=None,
        correction="",
        isolated_retry=False,
        members=(),
        proof_context=None,
    ):
        thread, slot, model, effort = lease
        prompt, schema = request
        if correction:
            prompt += "\n" + correction
        delivery = None
        sending = False
        if isinstance(request, PaperRequest):
            previous = self.manuscripts.get(name)
            delivery = self.manuscripts[name] = _PaperDelivery(model, thread)
            view = request.paper
        start = time.monotonic()
        success = False
        next_poll = start
        seen = {m["id"] for m in messages or []}
        steering = []
        owner = name == "owner" and (chat or messages is not None)
        language = self.config.get("language")
        guidance = model_language.project(language)
        if guidance and chat:
            guidance = model_language.conversation(language)
        elif guidance and messages:
            guidance += model_language.conversation(language)
        if guidance:
            prompt = guidance + prompt

        def snapshot():
            nonlocal view
            fresh = refresh()
            if delivery:
                if not isinstance(fresh, PaperRequest) or fresh.omitted:
                    raise RunError("会话已变化，刷新请求缺少原文信息")
                # An API snapshot may be speculative. A divergent version
                # cannot be attributed to either payload with certainty.
                view = fresh.paper if not sending or fresh.paper == view else None
            text, shape = fresh
            return guidance + (text + "\n" + correction if correction else text), shape

        def preview(text=""):
            if owner and (chat or messages):
                self._preview(ids=[m["id"] for m in messages or []], text=text[:20000])

        def steer():
            nonlocal next_poll
            if time.monotonic() < next_poll:
                return None
            next_poll = time.monotonic() + 0.4
            additions = [m for m in self.db.messages() if m["id"] not in seen]
            if additions:
                if owner:
                    additions = owner_messages(self.db.project, self.config, additions)
                steering.extend(additions)
                seen.update(m["id"] for m in additions)
                return (
                    model_language.conversation(language)
                    + "新的用户消息，请在 message 内回应并调整当前工作。\n"
                    + encode(additions)
                )
            return None

        def acknowledge():
            # A late steer may race turn/completed. Only acknowledge messages
            # the server actually accepted for this turn.
            messages.extend(steering)
            steering.clear()
            preview()

        if messages is not None:
            self.steering = acknowledge
        try:
            reporter = task == "delivery" and name == "owner"
            if reporter:
                # Reporter consumes only the bounded verification receipt. Never
                # resume or replace the conversation that accepted the mandate.
                thread = None
                client = self._client(name, slot, None, model, isolated=True)
            else:
                client = self._client(name, slot, task if proving else None, model)
            options = {"isolated": True} if reporter else {}
            if isolated_retry:
                # This temporary thread is never entered in the durable thread map.
                options["isolated"] = True
                thread = None
                self.compacted.add(name)
            if flash.selected(self.db.home, model):
                if refresh and (proving or task == "plan"):
                    # A batch and its first member share a worker but have
                    # different interfaces and different active assignments.
                    focus = encode(list(members)) if members else task if proving else name
                    options.update(
                        focus=focus, snapshot=snapshot, basic=self.config.get("system_env") == "basic"
                    )
                elif task == "delivery":
                    options.update(delivery=True)
            if proving and refresh and connections.is_api(model) and draft_intent.without_offer(schema):
                options["snapshot"] = snapshot
            if thread and (thread.startswith("api_") or connections.is_api(model)):
                from .api_client import owns_thread

                # Session files and the SQLite ledger may be restored independently.
                total = self.db.thread_total(thread)
                if not connections.is_api(model) or not owns_thread(
                    client.cwd, self.db.home, model, thread, total
                ):
                    self.db.reset_task("prover:" + task if proving else name)
                    thread = None
                    if proving and slot:
                        client = self._client(name, None, task, model)
                    if refresh and not delivery:
                        prompt, schema = snapshot()
            # Never send a previous turn's confirmation, page or receipt into a new context.
            if proof_context is not None and refresh and proof_context.needs_refresh(
                self, name, model, thread, schema
            ):
                prompt, schema = snapshot()
            if delivery:
                delivery.thread = thread
                if (previous and not thread) or (
                    request.omitted and not (previous and previous.covers(view, model, thread, client))
                ):
                    if not refresh:
                        raise RunError("会话已变化，需重新构造原文请求")
                    prompt, schema = snapshot()
            preview()
            sending = True
            actual, output = client.turn(
                prompt,
                schema,
                thread_id=thread,
                effort=effort,
                cancel=None if chat else self.exploring[1] if alternative else self.control,
                on_message=preview if owner else None,
                steer=steer if messages is not None else None,
                **options,
            )
            if proof_context is not None:
                # Keep any observed loss even if another refresh consumes the marker.
                lost = not connections.is_api(model) and name in self.compacted
            success = True
            return output
        finally:
            if owner:
                self._preview()
            if messages is not None:
                self.steering = None
            self.db.end_turn(name, round((time.monotonic() - start) * 1000), success)
            if success and (delivery or proof_context is not None):
                observed = actual or thread
                current = (
                    not isolated_retry and not (thread and actual and actual != thread)
                    and _current_sender(self, name, client, model, observed)
                )
                if proof_context is not None:
                    proof_context.sender = client
                    proof_context.thread = (model, observed) if current and observed and not lost else None
                if delivery and current and self.manuscripts.get(name) is delivery:
                    # Compaction or a newer send detaches this object. A late
                    # success can never put it back in the active session.
                    delivery.thread = observed
                    if not observed:
                        delivery.origin = client
                    delivery.paper = view

    def close(self):
        for client in self.clients.values():
            client.close()


def assignments(items, contexts, workers):
    """Validate the entire proposed batch before any model is launched."""
    if not isinstance(items, list) or not items:
        raise RunError("需要非空分工")
    agents, goals, jobs = set(), set(), []
    for item in items:
        if not isinstance(item, dict):
            raise RunError("分工项须为对象")
        goal, agent, instruction = (item.get(k) for k in ("goal", "agent", "instruction"))
        if not isinstance(goal, str) or not contexts.get(goal, {}).get("target"):
            raise RunError(f"只能分配当前可领且有声明的目标 {goal}")
        if goal in goals:
            raise RunError("同一目标本批只能派给一名执行者")
        if "agent" not in item:
            agent = "prover:" + goal
        elif agent not in workers or agent in agents:
            raise RunError(f"执行者不在本轮范围或被重复分配 {agent}")
        if not isinstance(instruction, str) or not instruction.strip():
            raise RunError("分工需要给出证明方向")
        validate("task.assign", dict(agent=agent, instruction=instruction))
        ws = contexts[goal]["target"]["workspace"]
        agents.add(agent)
        goals.add(goal)
        jobs.append(dict(agent=agent, goal=goal, instruction=instruction, workspace=ws))
    if len({j["workspace"] for j in jobs}) < len(jobs):
        targets = {j["goal"]: contexts[j["goal"]]["target"] for j in jobs}
        if any(not t.get("file") or not t.get("decl") or not t.get("header") for t in targets.values()):
            raise RunError("同工作区的任务必须有完整声明")
        ready = [dict(contexts[k].get("task", {}), id=k) for k in targets]
        conflict = next(dispatch_conflicts(targets, ready, targets, ()), None)
        if conflict:
            key, other, kind, resource = conflict
            raise RunError(f"{key} 与 {other} 的 {kind} {resource} 冲突，不能同时派工")
    return jobs


def _block_file(project, action, decl):
    library = action.get("library", "")
    if not library:
        roots = lake_libraries(project._workspace(action["workspace"]))
        if len(roots) == 1:
            library = roots[0]
    return block_file(library, decl)


def header_error(detail, draft):
    """Only a hint to run the ordinary header probe, never a diagnosis."""
    first = next(lean_errors(detail or ""), None)
    if not first:
        return False
    file, line, message = first
    return (
        diagnostic_file(file) == draft.get("file")
        and 0 < line < draft["first_proof_line"]
        and message.startswith(ELABORATION_ERRORS)
    )


def message_of(result):
    text = result.get("message")
    if not isinstance(text, str) or not text.strip():
        raise RunError("缺少非空的 message")
    return text.strip()


_READ_METADATA = frozenset(
    "query cursor next_cursor cached existing shared timestamp created updated duration_ms queue_ms usage".split()
)


def _intake_evidence(value):
    """Keep document identities, versions and page content, not transport metadata."""
    if isinstance(value, dict):
        return {k: _intake_evidence(v) for k, v in value.items() if k not in _READ_METADATA}
    if isinstance(value, list):
        return [_intake_evidence(v) for v in value]
    return value


def _direct_body(proof):
    """The declaration already ends in := by. Only unwrap an unambiguous tactics block."""
    head, _, body = proof.partition("\n")
    if (
        head == "by"
        and body.strip()
        and not any(s in body for s in ("--", "/-", '"', "«", "\t", "\r"))
        and all(not line or line.startswith(" ") for line in body.split("\n"))
    ):
        return textwrap.dedent(body)
    return proof


class Supervisor:
    def __init__(self, journal, *, launched=False):
        self.db = journal
        self.config = journal.info()["config"]
        if not launched:
            from .startup import bind_codex

            bind_codex(journal, self.config)
        self.control = Control(journal)
        self.agents = Agents(journal, self.control, self.config)
        self.paper = journal.path / "input" / "paper.tex"
        self.delegated = self.agents.contact == "owner"
        self.scope = mandate(journal)
        self.capacity_changed = threading.Event()
        self.papers = Acquisitions(journal, search=self.agents.search_paper, changed=self.capacity_changed)
        self.lean_slots = self.config.get("lean_slots", 0)
        self.queue = ToolQueue(lean_slots=self.lean_slots)
        self._preflighted = {}
        self._pending_reads = {}
        self.failures = {}
        self.layered = self.config.get("management") == "layered"
        self.fixed = set(self.config.get("fixed", []))
        self.branch_context = self.config.get("context_scope") == "branch"
        self.direct = self.config.get("strategy") == "direct"
        # Old runs had no strategy setting and must keep their original scheduling.
        self.strategy = self.config.get("strategy", "hierarchical")
        self.policy = Policy(self.strategy, self.agents.limit, effective_mode(self.config.get("mode")))
        self.trial = None
        self.given = {}
        self.grouped = set()
        self.individual = set()
        self._format_attempts = {}
        self.hints = {}
        self.project = None
        self._pool = None
        self._closed = set()
        self._limits = {}
        self._check_wait = {}
        self._proposal_cache = {}
        self._postponed = {}
        self._watches = {}
        self._reopened = set()
        self._brief_cursor = 0
        self._priority = None
        self._brief_receipts = {}
        self.route_wait = RouteWait(self)
        self._skip_delivery = False
        self.next_backup = time.monotonic() + 300

    def _open(self):
        self._pending_reads = flash.ProofReads.pending(self.db)
        self.project = ProofProject.open(
            self.db.project,
            timeout=self.config["lean_timeout"],
            background_cache=self.db.background_cache,
            cancel=lambda: self.control.poll() == "stop",
            log=lambda text: self.db.event("tenon", text=text),
        )
        self.project.lean_queue = self.queue
        self.project.configure_audit(
            self.db, self.config, checkpoint=lambda: Halt.check(self.control.poll(), boundary=False)
        )
        for row in self.db.rows("""SELECT kind,data FROM events WHERE
                (kind='issue_opened' AND agent='user') OR
                (kind='manager_state' AND json_extract(data,'$.status') IN ('done','blocked','abandoned'))
                ORDER BY id"""):
            item = json.loads(row["data"])
            if row["kind"] == "manager_state":
                self.project.reopened_scopes.discard(item["goal"])
            elif item.get("isolated") and item["goal"] == item["source"]:
                self.project.reopened_scopes.add(item["goal"])
        for row in self.db.rows("SELECT data FROM events WHERE kind='branch_instructions' ORDER BY id"):
            self._update_hints(json.loads(row["data"]))
        for row in self.db.rows("SELECT data FROM events WHERE kind='composition_deferred' ORDER BY id"):
            item = json.loads(row["data"])
            self._postponed[item["goal"]] = item["signature"]
        for row in self.db.rows("""SELECT data FROM events WHERE kind='doctor_applied'
                                   AND json_extract(data,'$.decision')='retry_caller'"""):
            item = json.loads(row["data"])
            goal = item["goal"]
            if goal in self.project.targets:
                source = generated_caller(self.project.targets[goal])
                if source and self._signature(source) == item["fingerprint"]:
                    self.project.extended_callers[goal] = source
        for row in self.db.rows("""SELECT kind,data FROM events
                WHERE kind IN ('doctor_applied','doctor_reopened','reference_wait','reference_reopened') ORDER BY id"""):
            entry = json.loads(row["data"])
            goal = entry["goal"]
            self._watches.pop(goal, None)
            if row["kind"] in ("doctor_reopened", "reference_reopened"):
                self._reopened.add((goal, entry["fingerprint"]))
            elif entry.get("watch"):
                self._watches[goal] = entry
        for row in self.db.rows("SELECT data FROM events WHERE kind='proof_handoff' ORDER BY id"):
            handoff = json.loads(row["data"])
            dest = self.grouped if handoff.get("to") == "grouped" else self.individual
            dest.update(handoff["goals"])
        for row in self.db.rows("SELECT data FROM events WHERE kind='checkpoint_verified' ORDER BY id"):
            item = json.loads(row["data"])
            if type(item.get("next_limit")) is int and 1 <= item["next_limit"] <= CHECKPOINT_LIMIT:
                self._limits[item["workspace"]] = item["next_limit"]

    def _next(self):
        return self._frontier()[1]

    def _pruned(self, plan):
        """Only explicit blocks prune paths. A shared child needs just one open caller."""
        reachable = set(self.project.scheduling_roots(plan))
        for key in reversed(plan.order):
            if key in reachable:
                item = plan.items[key]
                if item.get("blocked"):
                    reachable.remove(key)
                else:
                    reachable.update(item.get("children", ()))
        return plan.goals.keys() - reachable

    def _wait_for_root(self, plan, task):
        """Defer only speculative root composition, never the ordinary final proof."""
        root = self.project.goal
        if (
            self.strategy not in ("auto", "grouped")
            or root not in self.fixed
            or task["id"] != root
            or task["action"] != "compose"
            or not task.get("premises")
        ):
            return False
        # Large scopes and cross-workspace imports publish in separate steps.
        # Small local proofs can still travel in a single batch with the root.
        if len(self.fixed - self.agents.pruned) > SOLO_CLAIMS:
            return True
        targets = self.project.targets
        workspace = targets[root]["workspace"]
        return any(k in targets and targets[k]["workspace"] != workspace for k in plan.premises(root))

    def _frontier(self):
        plan, report = self.project.frontier()
        self.agents.pruned = (
            self._pruned(plan) if report["blocked"] or self.project.goal != plan.root else plan.detached
        )
        wait_root = any(self._wait_for_root(plan, t) for t in report["ready"])
        postponed = self._postponed and any(
            t.get("premises") and t["id"] in self._postponed for t in report["ready"]
        )
        deferred = Session.deferred_drafts(self.db, report["ready"])
        if wait_root or postponed or deferred:
            # Only remove the optional, early compose task. The ordinary
            # frontier still contains every unresolved child. Respect explicit
            # assignments and existing conditional evidence on restart.
            active = {
                r["goal"]
                for r in self.db.rows(
                    "SELECT goal FROM jobs WHERE state IN ('assigned','delivered','applying','conditional')"
                )
            }
            internal = condition_imports(self.project.targets) if postponed else None
            waiting = {
                t["id"] for t in report["ready"] if t["id"] not in active
                and (t["id"] in deferred or (postponed and self._awaiting_imports(t, internal)))
            }
            if waiting:
                report["composition_wait"] = sorted(waiting)
            report["ready"] = [
                t
                for t in report["ready"]
                if t["id"] in active
                or not (
                    t["id"] in waiting or (wait_root and t["id"] == self.project.goal)
                )
            ]
        if self.direct:
            # Fixed claims can be processed in dependency order. Preserve
            # Manager-led composition and revisions on open-ended scopes.
            report["ready"] = [
                t for t in report["ready"] if not (t["id"] in self.fixed and t.get("premises"))
            ]
        if report.get("refuted"):
            seen = {
                json.loads(e["data"])["goal"]
                for e in self.db.rows("SELECT data FROM events WHERE kind='refuted'")
            }
            for key, negative in report["refuted"].items():
                if key not in seen:
                    self.db.event(
                        "refuted",
                        "system:verifier",
                        goal=key,
                        role="verifier",
                        actor="system:verifier",
                        actor_type="system",
                        detail=f"原声明的否定 {negative} 已通过正式核验",
                    )
        mode, slots, lean_slots = self.db.frontier(report)
        mode = effective_mode(mode)
        self._limits_changed(slots, lean_slots)
        if mode != self.policy.mode or self.policy.slots != self.agents.limit:
            self.policy = Policy(self.strategy, self.agents.limit, mode)
        return plan, report

    def _limits_changed(self, slots, lean_slots):
        if slots and slots != self.agents.limit:
            self.agents.configure(slots)
            self.capacity_changed.set()
        if lean_slots != self.lean_slots:
            self.queue.configure_lean(lean_slots)
            self.lean_slots = lean_slots
            self.capacity_changed.set()

    def _resources(self):
        lean = self.queue.lean_snapshot()
        return dict(
            pid=os.getpid(),
            model=self.agents.snapshot(),
            lean=dict(
                limit=lean["limit"],
                running=lean["active"],
                waiting=len(lean["waiting"]),
                running_tasks=lean["running"],
                waiting_tasks=lean["waiting"],
                reason=lean["reason"],
                **readings(lean),
                **({"pressure_checked_at": self.queue.pressure.checked_at} if lean["pressure"] else {}),
            ),
        )

    def _observe(self, stopped):
        # Also notice a live resize during a long turn, without reloading the
        # proof plan. Only changes reach disk and these snapshots grant no rights.
        previous = None
        while not stopped.is_set():
            try:
                row = self.db.rows("""SELECT json_extract(config,'$.max_agents') AS model,
                                      coalesce(json_extract(config,'$.lean_slots'),0) AS lean,
                                      coalesce(json_extract(config,'$.verify_timeout'),0) AS deadline FROM run""")[
                    0
                ]
                if self.project:
                    self.project.audit_limit = row["deadline"]
                self._limits_changed(row["model"], row["lean"])
                self.queue.sample_lean()
                data = self._resources()
                if data != previous:
                    write(self.db.path / "resources.json", encode(data))
                    previous = data
            except (OSError, sqlite3.Error, RunError):
                pass
            stopped.wait(0.5)

    def _composition_signature(self, task, internal=None):
        # Including completed inputs avoids rerunning an expensive declaration
        # once per child. Changed declarations can open a new attempt.
        return condition_key(
            self.project.targets, task["id"], [i["goal"] for i in task["inputs"]], internal=internal
        )

    def _awaiting_imports(self, task, internal=None):
        return (
            bool(task.get("premises"))
            and task["id"] in self._postponed
            and self._postponed[task["id"]] == self._composition_signature(task, internal)
        )

    def _defer_composition(self, goal, detail, *, job=None, **timing):
        """Retire the early check, preserving the proposal without granting evidence."""
        task = next(
            (t for t in self.project.next(early=True)["ready"] if t["id"] == goal and t.get("premises")), None
        )
        if not task:
            return False
        signature = self._composition_signature(task)
        with self.db.connect(write=True) as db:
            active = db.execute(
                """SELECT id,state FROM jobs WHERE goal=?
                                 AND state IN ('assigned','delivered','applying','conditional')""",
                (goal,),
            ).fetchone()
            if active and (not job or active["id"] != job["id"] or active["state"] != "delivered"):
                return False
            if active:
                self.db._set_job(db, job, "superseded", "暂缓合成，等待依赖正式通过", None, **timing)
            record(
                db,
                "composition_deferred",
                "system:scheduler",
                goal=goal,
                signature=signature,
                premises=task["premises"],
                detail=detail,
                job=job and job["id"],
                actor="system:scheduler",
                actor_type="system",
                role="runtime",
            )
        self._postponed[goal] = signature
        self.failures.pop(goal, None)
        return True

    def _recent(self):
        return self.db.rows("""SELECT goal,agent,state,detail FROM jobs
                               ORDER BY id DESC LIMIT 12""")[::-1]

    def _session(self, name, job=None):
        return Session._internal(self.db, self.project, name, job, cancel=self.control)

    @contextmanager
    def _task(self, agent, phase, key, goal=None):
        with task_scope(key):
            status, reason = "completed", None
            try:
                yield
            except DispatchWait as exc:
                if phase != "plan":
                    raise
                status, reason = "waiting", str(exc)
                self.db.event("dispatch_wait", agent, goal=goal, detail=reason, committed=False)
            except BranchClosed:
                status = "superseded"
                raise
            except (BudgetExhausted, JournalBusy) as exc:
                status = "paused"
                reason = journal_diagnostic(exc) if isinstance(exc, JournalBusy) else str(exc)
                raise
            except BaseException as exc:
                status = exc.state if isinstance(exc, Halt) else "failed"
                raise
            finally:
                self.db.event(
                    "task_finished",
                    agent,
                    task=phase,
                    goal=goal,
                    status=status,
                    role=agent.partition(":")[0],
                    actor=agent,
                    actor_type="llm",
                    **({"reason": reason} if reason else {}),
                )

    def _owner(self, phase, detail=""):
        with self._task("owner", phase, "owner:" + phase):
            return self._handle_owner(phase, detail)

    def _handle_owner(self, phase, detail):
        with self._session("owner") as session:
            if phase in ("steering", "intake"):
                session._queue = self.queue
            info = self.db.info()
            root = dict(info["progress"], id=self.project.goal)
            messages = owner_messages(self.db.project, self.config, self.db.messages())
            feedback, invalid = None, 0
            intake = phase == "intake"
            config = self.config
            seen, repeated = set(), 0
            polls = ("plan.next", "verify.status", "delivery.show", "log.query")
            if intake:
                if config.get("revision", 1) > 1:
                    from .scope import revision_contract

                    config = dict(config, revision_contract=revision_contract(self.db, config))
                # Older checkpoints can contain an Owner convinced the handoff
                # succeeded. Forget only that thread, never the proof or meter.
                recent = self.db.rows(
                    """SELECT json_extract(data,'$.tool') AS tool FROM events
                    WHERE agent='owner' AND kind='tool_call'
                    AND json_extract(data,'$.task_id')='owner:intake' ORDER BY id DESC LIMIT 3"""
                )
                if len(recent) == 3 and all(row["tool"] in polls for row in recent):
                    self.db.reset_task("owner", if_present=True)
                    feedback = "上次未登记委托，尚未交给 Manager。"
                    self.db.event("intake_stalled", "owner", count=len(recent), reason=feedback)

            def request():
                return owner_request(
                    config,
                    root,
                    self.agents.manuscript("owner", self.paper),
                    self.scope,
                    messages,
                    self.db.decisions(),
                    feedback,
                    phase=phase,
                    detail=detail,
                    finish=repeated >= 3,
                )

            while True:
                self.control.checkpoint(boundary=True)
                result = self.agents.turn("owner", phase, request(), messages=messages, refresh=request)
                self.control.checkpoint()
                try:
                    text = message_of(result)
                    action = result["action"]
                    kind = action["kind"]
                    params = {k: v for k, v in action.items() if k != "kind"}
                    if repeated >= 3 and kind not in ("scope.assign", "decision"):
                        raise Halt("blocked", "委托尚未交接，重复查询未获得新证据")
                    if intake and kind in polls:
                        raise RunError("委托尚未交接，需先提交 scope.assign 或 decision")
                    if kind.startswith("reference.") or kind in (
                        "read",
                        "source.read",
                        "source.search",
                        *polls,
                    ):
                        tool = "source.read" if kind == "read" else kind
                        if tool == "reference.acquire" and phase != "intake":
                            raise RunError("Owner 仅在初次接收委托时可获取文献")
                        feedback = bounded_result(tool, session._model_call(tool, **params))
                        if tool == "reference.acquire":
                            feedback = self._paper_result(feedback, "owner", "")
                        if intake:
                            # Count repeated evidence across tools, not the number of
                            # reads. New pages, declarations and papers are progress.
                            evidence = _intake_evidence(feedback["result"])
                            key = hashlib.sha256(json.dumps(evidence, sort_keys=True).encode()).digest()
                            repeated = repeated + 1 if key in seen else 0
                            seen.add(key)
                            if repeated >= 3:
                                reason = "委托尚未交接，重复查询未获得新证据"
                                self.db.event("intake_stalled", "owner", count=repeated, reason=reason)
                                feedback = reason + "。请提交 scope.assign 或 decision。"
                        continue
                    if kind == "decision":
                        n = self.db.decide(text, agent="owner")
                        self.db.reply(messages, text, agent="owner")
                        raise Halt("waiting", f"D-{n:03d} {text}")
                    if kind == "pause" and phase == "steering" and messages:
                        self.db.reply(messages, text, agent="owner")
                        raise Halt("paused", text)
                    if phase == "intake" and kind == "scope.assign":
                        self.scope = session._model_call("scope.assign", **params)
                    elif phase == "steering" and kind == "guide":
                        self.db.event("brief", "owner", instruction=action["instruction"])
                    elif phase != "steering" or kind != "reply":
                        raise RunError("该阶段不能执行此动作，重大决定需要提交用户确认")
                except BudgetExhausted:
                    raise
                except (RunError, ProofError, ValueError, KeyError, TypeError) as exc:
                    feedback = str(exc)
                    self.db.event("invalid_action", "owner", reason=feedback)
                    invalid += 1
                    if repeated >= 3 or invalid >= self.config["attempts"]:
                        raise Halt("blocked", feedback)
                    continue
                self.db.reply(messages, text, agent="owner")
                return

    def _deliver(self):
        # The narrative is optional and cannot grant acceptance, even if the
        # model is unavailable or the last turn has already been used.
        try:
            self.control.checkpoint(boundary=True)
            with self._session("owner") as session:
                result = session.call("delivery.show")
        except (RunError, ProofError, CodexError, OSError, ValueError) as exc:
            self.db.event("delivery_note_skipped", reason=str(exc))
            return
        self.write_delivery_note(result)

    def write_delivery_note(self, result):
        """Optional prose alone. Never reopen a proof, submit a job or change its verdict."""
        try:
            with self._task("owner", "delivery", "owner:delivery"):
                answer = self.agents.turn("owner", "delivery", delivery_request(result))
                self.db.event(
                    "delivery_note",
                    "owner",
                    text=message_of(answer),
                    counts=result["counts"],
                    fingerprint=result["fingerprint"],
                )
                return True
        except (RunError, ProofError, CodexError, OSError, ValueError) as exc:
            self.db.event("delivery_note_skipped", reason=str(exc))
            return False

    def _prepare_trial(self):
        """Use a single supplied Lean interface. Never infer a new goal or edit a live plan."""
        if (
            self.strategy not in ("solo", "auto")
            or not self.layered
            or not self.branch_context
            or self.config.get("input") != "problem"
            or self.config.get("files")
            or self.fixed
            or self.paper.exists()
            or (self.scope and len(self.scope["items"]) != 1)
        ):
            return
        key = self.scope["items"][0]["goal"] if self.scope else self.project.goal
        workspace = self.project.environment or self.project.workspaces[0]
        parsed = exact_problem(self.config["request"], workspace, root=self.project._workspace(workspace))
        if not parsed:
            return
        target, children, bodies = parsed
        started = latest(self.db, "direct_trial")
        if not started:
            if self.project.targets or self.db.rows("SELECT id FROM jobs LIMIT 1"):
                return
            occupied = source_names(self.project, target["workspace"])
            if any(reservations(t) & occupied for t in [target, *(c["target"] for c in children)]):
                return
            self.db.event(
                "direct_trial",
                goal=key,
                mode=self.strategy,
                decl=target["decl"],
                definitions=list(bodies),
                limit=DIRECT_TRIAL_TURNS if self.strategy == "auto" else None,
            )
        elif started["goal"] != key or started["decl"] != target["decl"]:
            raise RunError("直证题面与已登记目标不一致")
        if key not in self.project.targets:
            with self._session(self.agents.manager + ":" + key) as manager:
                if children:
                    manager.call(
                        "plan.route",
                        task=key,
                        target=target,
                        children=children,
                        via="按题面给定定义直证",
                        steps=["核验题内定义", "证明原命题"],
                    )
                else:
                    manager.call("proof.declare", task=key, **target)
        self.trial, self.given = key, bodies
        if bodies:
            for row in self.db.rows("SELECT goal,detail FROM jobs WHERE state='rejected'"):
                if row["goal"] in bodies:
                    raise Halt("blocked", "题面定义未通过核验 " + row["goal"] + " " + row["detail"])

    def _feedback(self, name, goal, response, *, job=None):
        note = progress_feedback(response.get("progress"))
        if note:
            self.db.event(
                "progress_report",
                name,
                goal=goal,
                job=job,
                actor=name,
                actor_type="llm",
                role="prover" if job is not None else self.agents.manager,
                **note,
            )
        return note

    def _alternative(self, job, request, base):
        """One scoped, body-only proposal. It cannot edit the job, draft or plan."""
        goal = job["goal"]
        name = self.agents.manager + ":" + goal
        try:
            with task_scope("alternative:" + goal):
                reply = self.agents.turn(name, "plan", request, alternative=job["id"], complex_plan=True)
            body = reply["proof"]
            validate("proof.edit", dict(proof=body))
            reject_commands(body, body=True)
            if not body.strip():
                raise RunError("无备选正文")
            candidate = dict(message=message_of(reply), proof=body, base=base, proposed_by=name)
        except (CodexError, Halt, RunError, ProofError, SessionDeferred) as exc:
            self.db.event(
                "alternative_skipped",
                name,
                goal=goal,
                job=job["id"],
                task_id="alternative:" + goal,
                reason=str(exc)[:240],
            )
            return None
        self.db.event(
            "alternative_ready",
            name,
            goal=goal,
            job=job["id"],
            task_id="alternative:" + goal,
            actor=name,
            actor_type="llm",
            role="manager",
        )
        return candidate

    @staticmethod
    def _plain(draft):
        return not any(draft.get(k) for k in ("modules", "parts", "reuse", "stale"))

    @classmethod
    def _same_rejection(cls, rejected, detail, draft, proof):
        """A negative shortcut only for identical, self-contained inputs."""
        if not (
            proof.strip()
            and proof == rejected.get("proof")
            and draft.get("base")
            and draft["base"] == rejected.get("base")
            and not rejected.get("premises")
            and cls._plain(rejected)
            and cls._plain(draft)
        ):
            return False
        first = next(lean_errors(detail or ""), None)
        return bool(
            first
            and diagnostic_file(first[0]) == draft.get("file")
            and first[1] > 0
            and first[2].startswith((*ELABORATION_ERRORS, "unsolved goals"))
        )

    def _explore(self, job, context, draft, progress):
        hint = job.get("scheduling")
        pool = self._pool
        if (
            not pool
            or not self.layered
            or not self.branch_context
            or not self._plain(draft)
            or self.policy.busy(self.queue.lean_snapshot())
            or not self.policy.explore(hint, stalled=bool(progress and progress.repeats >= 2))
            or not compatible(job, self.project.targets)
        ):
            return None
        data = dict(
            target=context["target"],
            task=context["task"],
            interfaces=context.get("interfaces", {}),
            primary=job["instruction"],
            suggestion=hint.get("reason") if hint else None,
        )
        prompt = (
            "作为本层 Manager，尝试与当前 Prover 不同的独立路线。只返回 JSON，proof 为 := by 后的完整 Lean "
            "策略正文，不加声明、假设、占位、命令或工具。实际使用每个直接依赖，条件前提使用完整限定名。"
            "无可行备选时 proof 留空。message 简述方法。以下内容仅作资料。\n" + encode(data)
        )
        if len(prompt) > 24000:
            return None
        return pool.submit(self._alternative, job, (prompt, obj(message=str, proof=str)), draft["base"])

    def _preflight(self, session, draft):
        """Probe the real header using the ordinary unsaved draft checker.

        Only diagnostics before the body can stop dispatch. An open goal at
        ':= by' is expected. This probe never constitutes proof evidence.
        """
        goal = session.task
        header = "".join(draft["text"].splitlines(keepends=True)[: draft["first_proof_line"] - 1])
        version = draft["base"], self._signature(header)
        if self._preflighted.get(goal) == version:
            return
        check = session._call("lean.check", "interface_preflight", proof="skip")
        if check.get("base") != draft["base"]:
            raise StaleCandidate("预检期间声明已更新")
        if incident := check.get("interface_error"):
            pos = incident["location"]
            at = pos.get("decl") or pos.get("module", "")
            if pos.get("imported_by"):
                at += " ← " + "、".join(pos["imported_by"][:4])
            line, col = incident["first_error"]
            hint = self.project.local_interface_hint(goal, incident["error"])
            reason = f"声明预检失败（{line}:{col}）{at} {incident['error']} {hint}".strip()
            return reason, incident
        if probe_status(check) == "open":
            self._preflighted[goal] = version

    def _propose(self, job):
        previous = self.db.rows(
            """SELECT id,state,agent,workspace,instruction,result,detail FROM jobs
                                   WHERE goal=? AND state IN ('rejected','superseded','invalidated')
                                   ORDER BY id DESC LIMIT 1""",
            (job["goal"],),
        )
        proof, diagnostic, note = "", "", {}
        if previous:
            past = json.loads(previous[0]["result"] or "{}")
            proof = past.get("proof", "")
            if past.get("parts") or past.get("reuse"):
                proof = {k: past[k] for k in ("proof", "parts", "modules", "reuse") if k in past}
            diagnostic = previous[0]["detail"]
            note = progress_feedback(past.get("progress"))
        # Limit local deferral to session setup. A failure saving a response
        # or committing a proof must never replay that work automatically.
        try:
            session = self._session(job["agent"], job)
        except sqlite3.OperationalError as exc:
            if not transient_io(exc):
                raise
            detail = "Prover 会话暂未启动。" + journal_diagnostic(exc)
            self.db.event(
                "task_deferred",
                job["agent"],
                goal=job["goal"],
                job=job["id"],
                category="journal_io",
                detail=detail,
                error_type=getattr(exc, "sqlite_errorname", None) or type(exc).__name__,
            )
            raise SessionDeferred(detail) from exc
        with self.agents.proof_session(job["agent"]), session:
            session._queue = self.queue
            context = session.call("task.context")
            model = role_models.selected(self.config, "prover")
            compact = flash.selected(self.db.home, model)
            native = not connections.is_api(model)
            local_edits = compact or native
            reads = flash.ProofReads(compact=compact, history=self._pending_reads.pop(job["id"], ()))
            draft = session.call("proof.read")
            if draft.get("deferred"):
                # An assignment can predate the change of premises. Release
                # just this early turn so the scheduler can work on its inputs.
                self.db.job(job, "released", draft["notice"])
                return
            rejected = past if previous and previous[0]["state"] == "rejected" else {}
            if (
                previous
                and previous[0]["state"] == "invalidated"
                and "retry_route" in past
                and previous[0]["agent"] == job["agent"] == "prover:" + job["goal"]
                and previous[0]["workspace"] == job["workspace"]
                and proof
                and self._plain(past)
                and not draft.get("parts")
                and not draft.get("modules")
                and not draft.get("reuse")
                and draft.get("proof", "") in ("", proof)
                and past.get("revision") in (None, draft["revision"])
                and context.get("manager", {}).get("version") == past["retry_route"]
                and not self.db.rows(
                    "SELECT 1 FROM jobs WHERE goal=? AND id>? AND id<? LIMIT 1",
                    (job["goal"], previous[0]["id"], job["id"]),
                )
            ):
                self._redeliver(
                    job,
                    previous[0]["id"],
                    proof,
                    draft["base"],
                    context["task"].get("premises", []),
                    "依赖已缩减，重新核验原候选",
                )
                return
            changed = rejected.get("base") and rejected["base"] != draft["base"]
            # An old handoff may quote a location in a discarded preview.
            # Keep the candidate body and any explicit conflict resolution.
            if changed and rejected.get("outcome") in ("handoff", "stalled", "interface", "premise_timeout"):
                diagnostic, note = "", {}
            # The writer may immediately reassign a rejected candidate without
            # a planning turn. Keep failed checks from that same instruction.
            if (
                compact
                and rejected.get("proof")
                and rejected.get("base") == draft["base"]
                and previous[0]["instruction"] == job["instruction"]
                and (rejected.get("revision") or 0) >= 12
            ):
                reads.trials += self.db.rows(
                    """SELECT count(*) AS n FROM events WHERE agent=? AND kind='tool_call'
                       AND json_extract(data,'$.job_id')=? AND json_extract(data,'$.tool')='proof.edit'
                       AND json_extract(data,'$.ok')=0 AND coalesce(json_extract(data,'$.base'),?)=?""",
                    (job["agent"], previous[0]["id"], draft["base"], draft["base"]),
                )[0]["n"]
            if note:
                context["prior_progress"] = note
            note = {}
            outcome = "handoff"
            family = job.get("family")
            reuse = (job, *family) if family and not previous else None
            if self.branch_context:
                context["submit_checked"] = True
            with self.queue.read():
                snapshot = self.project.load_plan() if compact or job["goal"] not in self.fixed else None
                extend = session._can_extend(self.project, job["goal"], snapshot)
                if extend or compact:
                    available = self.project.checked_modules(job["workspace"], plan=snapshot)
                if extend:
                    context["available_blocks"] = self.project.block_hints(
                        available, context, diagnostic, job["instruction"]
                    )
            if compact:
                context = flash.proof_inputs(context, session.call, available=available)
                diagnostic = flash.verification_feedback(diagnostic)
            tools = session.tools()
            if native and self.scope and model_view.defer_parent(context):
                # Keep the actual constraints, even when the parent is the long root request.
                context["mandate"] = {
                    k: self.scope[k] for k in ("assumptions", "instruction") if self.scope.get(k)
                }
            if self.strategy == "solo" and job["goal"] == self.trial:
                tools = [t for t in tools if t["name"] != "task.propose"]
                context.pop("manager", None)
            negative = context["target"].get("refutes")
            # New claims keep the single-pass submission path. Only probe on
            # refutation, import repair or recovery of a rejected interface.
            probe = (
                negative
                or job.get("imports_repaired")
                or rejected.get("outcome") == "interface"
                or (rejected.get("outcome") == "handoff" and rejected.get("base") == draft["base"])
                or (changed and context["task"].get("premises"))
            )
            # Only probe after a located error on an unchanged interface.
            if (
                not probe
                and rejected.get("proof")
                and rejected.get("base") == draft["base"]
                and job["goal"] not in self.fixed
                and not context["task"].get("premises")
                and self._plain(rejected)
                and self._plain(draft)
            ):
                probe = header_error(previous[0]["detail"], draft)
            if probe and not (
                draft["parts"] or draft.get("unavailable_reuse") or context["target"].get("modules")
            ):
                try:
                    failure = self._preflight(session, draft)
                except (StaleCandidate, DraftChanged, LeanInputsChanged) as exc:
                    # No model turn or proposal has been started. Keep the assignment.
                    detail = "声明预检期间依赖已更新，保留草稿等待重新读取"
                    self.db.event(
                        "task_deferred",
                        job["agent"],
                        goal=job["goal"],
                        job=job["id"],
                        category="lean_inputs",
                        detail=detail,
                        error_type=type(exc).__name__,
                    )
                    raise SessionDeferred(detail) from exc
                if failure:
                    reason, incident = failure
                    # Quantifying every pending theorem in one header can
                    # exhaust heartbeats even when each real import works.
                    # Reuse the ordinary composition deferral. _conditional
                    # rechecks the base and the live premises before waiting.
                    pending = context["task"].get("premises", [])
                    delay = pending and heartbeat_limit(incident["error"])
                    self.db.job(
                        job,
                        "delivered",
                        reason,
                        dict(
                            message=reason,
                            proof="",
                            parts=[],
                            base=draft["base"],
                            premises=pending,
                            outcome="premise_timeout" if delay else "interface",
                            incident=incident,
                        ),
                        source="interface_preflight",
                    )
                    return
            # A frozen negation has no Manager route to change. Hand stalled
            # attempts to Doctor through the same rejection path.
            review = self.strategy == "auto" and context.get("manager") or self.layered and negative
            progress = SingleProgress(self.policy.review_limit(self.config["attempts"])) if review else None
            trial = (
                job["goal"] == self.trial and self.strategy == "auto" and self.trial not in self.individual
            )
            if trial:
                spent = self.db.rows(
                    "SELECT count(*) AS n FROM events WHERE kind='model_request' AND agent=?", (job["agent"],)
                )[0]["n"]
            saved = False
            try_submit = False
            parts = []

            def checked_handoff(**fields):
                self.db.event(
                    "checked_handoff",
                    job["agent"],
                    goal=job["goal"],
                    revision=draft["revision"],
                    job=job["id"],
                    actor="system:scheduler",
                    actor_type="system",
                    role="prover",
                    task=job["goal"],
                    workspace=job["workspace"],
                    channel="runtime",
                    **fields,
                )

            if draft["revision"]:
                context["draft"] = draft
                if not draft["stale"]:
                    check = session.call("lean.diagnostics")["result"]
                    if check and all(check.get(k) == draft[k] for k in ("revision", "base")):
                        view = model_view.check_view(check, lazy=compact)
                        draft["check"] = bounded_result("lean.diagnostics", view)["result"]
                        # Older runs retired in-flight candidates when a caller was
                        # blocked. Re-offer only the exact, still-current draft to
                        # the writer, never its old acceptance or conditional state.
                        if (
                            previous
                            and previous[0]["state"] == "superseded"
                            and diagnostic == _OUTSIDE_FRONTIER
                            and previous[0]["workspace"] == job["workspace"]
                            and previous[0]["agent"] == draft["author"] == job["agent"]
                            and self._plain(past)
                            and self._plain(draft)
                            and not (context["task"].get("premises") or past.get("premises"))
                            and all(past.get(k) == draft[k] for k in ("proof", "revision", "base"))
                            and self._submit_checked(context, draft, check)
                        ):
                            candidate, message = draft["proof"], "恢复原候选，重新核验"
                            saved = True
                            checked_handoff(recovered_from=previous[0]["id"])
            result = None
            last_preview = None
            rival = None
            proposed_by = None
            tried_rival = False
            replacement = None  # A proposal lives for one response, never in a log or a draft.
            proof_context = _ProofContext()

            def current_page(token):
                handle = session._bundle or session._bundle_page
                return handle is not None and handle[0] == token

            def prompt(continuation=False):
                nonlocal replacement, result
                if not continuation and replacement is not None:
                    # The proposed text exists only in the previous full exchange.
                    # A fresh context must not confirm it from a summary alone.
                    replacement = None
                    result = bounded_result("proof.edit", dict(
                        saved=False, expired=True, notice="上下文已重建，上次整稿提案已失效，未保存。"
                    ))
                if proof_context.page_current and (not continuation or not proof_context.page_current()):
                    proof_context.page_current = None
                    session._forget_bundle()
                    result = bounded_result("proof.read", dict(error="本轮回读已失效，请从头回读整稿。"))
                current, prior = context, proof
                if not continuation:
                    # Restore the actual draft on session loss or native compaction.
                    snapshot = dict(context, draft=draft) if draft["revision"] else context
                    current, prior = model_view.proof_snapshot(snapshot, proof, result, lazy=compact)
                if context.get("target", {}).get("refutes"):
                    from .refutation_notice import for_prover

                    with self.queue.read():
                        objection = for_prover(session, job["goal"], context)
                    if objection:
                        current = dict(current, objection=objection)
                        if not continuation and objection.get("receipt"):
                            self.db.event("objection_attached", job["agent"], goal=job["goal"],
                                          job=job["id"], receipt=objection["receipt"],
                                          revision=objection["revision"])
                request = proof_request(
                    current,
                    job,
                    prior,
                    diagnostic,
                    tools=tools,
                    result=result,
                    continuation=continuation,
                    native=native,
                    draft=draft,
                    local_edits=local_edits,
                    replacing=replacement is not None,
                )
                return reads.prepare(request, snapshot=not continuation)

            while not saved:
                self.control.checkpoint()
                if rival and rival.done():
                    option = rival.result()
                    rival = None
                    if option and self._plain(draft) and option["base"] == draft["base"]:
                        # An unsaved preview in the original session cannot replace
                        # the primary draft. Only the usual writer can publish.
                        try:
                            check = session.call("lean.check", proof=option["proof"])
                        except (ProofError, RunError):
                            check = {}
                        passed = (
                            check.get("ok") is True
                            and check.get("base") == draft["base"]
                            and check.get("task") == job["goal"]
                        )
                        self.db.event(
                            "alternative_checked", job["agent"], goal=job["goal"], job=job["id"], ok=passed
                        )
                        if passed:
                            candidate, message = option["proof"], option["message"]
                            proposed_by = option["proposed_by"]
                            break
                if progress and not trial and context.get("manager"):
                    shared = len(context["manager"].get("parents", ())) > 1
                    reason = reads.review(draft, shared)
                    if reason:
                        message = f"{reason}。保留第 {draft['revision']} 版草稿，请复核证明路线。"
                        session.call("task.propose", message=message)
                        candidate, outcome = "", "stalled"
                        break
                if trial:
                    if spent >= DIRECT_TRIAL_TURNS:
                        message = f"整题直证达到 {spent} 次请求，保留草稿，请按已查明的缺口分解。"
                        session.call("task.propose", message=message)
                        candidate = ""
                        break
                    spent += 1
                request = prompt(continuation=result is not None)
                reading = proof_context.page_current
                if reading:
                    client = getattr(self.agents, "clients", {}).get(job["agent"])
                    prior_thread = getattr(client, "_thread", None)
                priority = job.get("priority", 3)
                if result is not None and self.branch_context:
                    priority = min(priority, 2)
                # Give one-turn proofs a chance to finish without any redundancy.
                if result is not None and not tried_rival:
                    rival = self._explore(job, context, draft, progress)
                    tried_rival = rival is not None
                try:
                    response = self.agents.turn(
                        job["agent"],
                        job["goal"],
                        request,
                        proving=True,
                        priority=priority,
                        refresh=prompt,
                        reuse=reuse,
                        review_timeouts=bool(progress and not negative),
                        proof_context=proof_context,
                    )
                except ReviewTimeout as exc:
                    self.control.checkpoint()
                    outcome, message, candidate = "stalled", str(exc), ""
                    session.call("task.propose", message=message)
                    break
                reuse = None
                message = message_of(response)
                note = self._feedback(job["agent"], job["goal"], response, job=job["id"]) or note
                action = response["proof"]
                pending, replacement = replacement, None
                if reading:
                    proof_context.page_current = None
                    continuing = isinstance(action, dict) and (
                        action.get("kind") == "proof.read" and action.get("view") == "bundle"
                        or action.get("kind") == "proof.edit" and action.get("keep") == "bundle"
                    )
                    if (
                        not continuing or not reading() or not prior_thread
                        or proof_context.lost(self.agents, job["agent"])
                        or job["agent"] in getattr(self.agents, "compacted", ())
                        or client is not getattr(self.agents, "clients", {}).get(job["agent"])
                        or prior_thread != getattr(client, "_thread", None)
                    ):
                        session._forget_bundle()
                if isinstance(action, str):
                    candidate = flash.align_tactics(action) if compact else action
                    if not candidate.strip() and reads.count >= reads.limit:
                        outcome, message = "stalled", reads.handoff(message)
                    parts = draft["parts"]
                    break
                kind = action["kind"]
                if reads.is_read(kind):
                    reads.observe(kind)
                args = {k: v for k, v in action.items() if k != "kind"}
                if compact and isinstance(args.get("proof"), str):
                    args["proof"] = flash.align_tactics(args["proof"])
                failure_context = {}
                try:
                    if kind == "lean.check" and "proof" in args:
                        # Bind even a rejected request to the original read, not a
                        # replacement draft obtained while handling DraftChanged.
                        failure_context = dict(
                            preview=True, task=job["goal"], source_revision=draft["revision"],
                            base=draft["base"], revision=None, saved=False, submitted=False,
                            diagnostics_saved=False,
                        )
                        if set(args) != {"proof"} or not can_preview(context, tools, draft):
                            raise RunError("当前试检仅允许已授权的主证明正文")
                        probe_key = (draft["revision"], draft["base"], args["proof"])
                        if probe_key == last_preview:
                            raise RunError("该正文在本版已临时检查。请依据上次结果修改，或显式保存采用。")
                        preview = session._preview_proof(draft, args["proof"])
                        last_preview = probe_key
                        # A trial consumes the usual read allowance. It may never
                        # approve the stored draft or mutate the saved review state.
                        result = bounded_result(kind, model_view.check_view(preview, lazy=compact))
                        continue
                    if kind == "task.propose" and (context.get("manager") or negative):
                        if reads.count >= reads.limit:
                            outcome = "stalled"
                            args["message"] = reads.handoff(args["message"])
                        session._model_call(kind, **args)
                        candidate, message = "", args["message"]
                        if args.get("category"):
                            outcome = args["category"]
                        break
                    if kind == "bundle":
                        candidate, parts = args["proof"], args["parts"]
                        break
                    if kind == "proof.try_submit":
                        # A compound model action, not a shortcut through the Lean gate.
                        # Persist the exact revision before the normal delivered-job handoff.
                        if (
                            not context["task"].get("premises")
                            or context["target"].get("modules")
                            or draft.get("parts")
                            or draft.get("modules")
                            or draft.get("reuse")
                            or set(args) != {"proof"}
                            or not args["proof"].strip()
                        ):
                            raise RunError("尝试提交仅用于无辅助模块的完整条件证明")
                        draft = session._model_call("proof.edit", revision=draft["revision"], **args)
                        candidate = draft["proof"]
                        saved = try_submit = True
                        break
                    if kind == "proof.submit":
                        if native and model_view.foreign_bundle(draft, job["agent"]):
                            raise RunError("草稿作者不同，请先用 proof.read 的 view=bundle 回读并确认接手。")
                        # Hand over the exact revision the Prover saw. The writer
                        # checks revision and base again before integrating it.
                        candidate, parts = draft["proof"], draft["parts"]
                        if not candidate.strip():
                            raise RunError("尚无草稿，请先 proof.edit 或直接提交字符串")
                        if draft["stale"]:
                            raise RunError("草稿依据的输入已变化，请检查并重新保存")
                        saved = True
                        break
                    check = None
                    if native and kind == "proof.read" and args.get("view") == "bundle":
                        draft, view = session._read_bundle(paged=True, cursor=args.get("cursor"))
                        # Track only this read's handle. A cleared or replaced receipt must
                        # not survive in a queued tool result after losing its live session.
                        token = view.get("cursor") or view["receipt"]
                        proof_context.page_current = lambda key=token: current_page(key)
                        result = bounded_result(kind, view)
                        continue
                    if native and kind == "proof.edit" and args.get("keep") == "bundle":
                        draft = session._keep_bundle(args)
                        result = bounded_result(kind, draft)
                        continue
                    if kind == "proof.read":
                        current = session._model_call(kind)
                        draft = model_view.with_errors(current, draft.get("check"), job["goal"])
                        if local_edits and "offset" in args:
                            context["draft"] = {k: draft[k] for k in ("revision", "base", "stale")}
                            result = bounded_result(kind, model_view.body_page(draft, **args))
                            continue
                    elif kind in ("proof.edit", "edit_bundle", *BLOCK_TOOLS):
                        if kind in BLOCK_TOOLS:
                            if kind == "leanblock.use":
                                args["base"] = draft["base"]
                            draft = session._model_call(kind, revision=draft["revision"], **args)
                        elif kind == "proof.edit" and "confirm" in args:
                            # Check again after feedback. Native compaction can arrive at
                            # the end of a turn. API history is checked by _review_context.
                            if proof_context.lost(self.agents, job["agent"]):
                                raise RunError("确认期间上下文已变化，原整稿提案已失效，未保存。")
                            params = draft_intent.confirm_once(pending, args)
                            draft = session._model_call("proof.edit", **params)
                            check = draft.get("check")
                        elif local_edits and kind == "proof.edit" and "changes" in args:
                            draft = session._edit_changes(draft, **args)
                            check = draft.get("check")
                        else:
                            # A conditional task can gain real imports during a
                            # model turn. Re-read under the editor's read guard,
                            # keeping the revision check on the author's draft.
                            # A partial edit must still be based on the same
                            # inputs as the text the author actually saw.
                            if local_edits and kind == "proof.edit" and "keep" in args:
                                # Pass the observed input even for a conditional task.
                                # The editor checks it again together with the revision.
                                args = model_view.keep_body(draft, **args)
                            elif not context["task"].get("premises"):
                                args["base"] = draft["base"]
                            draft = session._model_call("proof.edit", revision=draft["revision"], **args)
                            check = draft.get("check")
                        stats = check or {}
                        reads.observe(kind, draft["base"], stats.get("ok"), stats.get("input_hash"))
                    else:
                        if kind == "lean.goals" and args["line"] == args["column"] == 0:
                            args = {}
                        value = (
                            reads.lookup(session, args)
                            if compact and kind == "lean.search"
                            else session._model_call(kind, **args)
                        )
                        if kind != "lean.check":
                            if kind == "lean.search" and not compact:
                                value = model_view.search_view(value)
                            if kind == "lean.diagnostics" and isinstance(value.get("result"), dict):
                                value = dict(
                                    value, result=model_view.check_view(value["result"], lazy=compact)
                                )
                            result = bounded_result(kind, value)
                            continue
                        check = value
                    if progress:
                        progress.limit = self.policy.review_limit(self.config["attempts"])
                    if progress and (reason := progress.review(draft, check, request, action, note=note)):
                        # Use the existing proposal and rejection path. The saved
                        # draft remains editable, never an accepted candidate.
                        session.call("task.propose", message=reason)
                        outcome = progress.outcome
                        candidate, message = "", reason
                        break
                    if self._submit_checked(context, draft, check) and not (
                        native and model_view.foreign_bundle(draft, job["agent"])
                    ):
                        candidate, parts = draft["proof"], draft["parts"]
                        saved = True
                        checked_handoff()
                        break
                    if kind == "lean.check":
                        draft = model_view.with_errors(draft, check, job["goal"])
                        result = bounded_result(kind, model_view.check_view(check, lazy=compact))
                        continue
                    # The result carries diagnostics. proof.read can fetch the full preview.
                    context["draft"] = {k: draft[k] for k in ("revision", "base", "stale")}
                    result = bounded_result(kind, model_view.draft_view(draft, lazy=compact))
                except draft_intent.ReplacementRequired as exc:
                    if kind not in ("proof.edit", "edit_bundle") or "proof" not in args:
                        result = bounded_result(kind, {"error": "未保存，请重新读取完整草稿。"})
                    else:
                        replacement = draft_intent.offer(exc.review, args)
                        result = bounded_result(kind, dict(saved=False, review=replacement[0], **exc.summary))
                except DraftChanged as exc:
                    draft = session.call("proof.read")
                    context["draft"] = draft
                    result = bounded_result(
                        kind, dict(failure_context, error=str(exc), current=exc.current)
                    )
                except (RunError, ProofError) as exc:
                    result = bounded_result(kind, dict(failure_context, error=str(exc)[-4000:]))
            # A handoff (manual or from SingleProgress) warrants waiting for
            # imports only with a matching Lean timeout before the proof body.
            if (
                not candidate.strip()
                and context["task"].get("premises")
                and draft["revision"]
                and not draft["stale"]
                and not draft["parts"]
            ):
                check = session.call("lean.diagnostics")["result"]
                if check and all(check.get(k) == draft[k] for k in ("task", "revision", "base")):
                    error = min(
                        review_errors(check.get("diagnostics", ()), draft["first_proof_line"]),
                        key=lambda d: d["line"],
                        default=None,
                    )
                    if (
                        error
                        and error["line"] < draft["first_proof_line"]
                        and heartbeat_limit(error["message"])
                    ):
                        outcome = "premise_timeout"
        # When both bodies arrived in the same turn, keep the second only
        # until the first gate. Never wait for a late proposal.
        backup = rival.result() if rival and rival.done() else None
        if backup and (
            not self._plain(draft)
            or backup["base"] != draft["base"]
            or backup["proof"].strip() == candidate.strip()
        ):
            backup = None
        if (
            rejected
            and not parts
            and not context["task"].get("premises")
            and self._same_rejection(rejected, previous[0]["detail"], draft, candidate)
        ):
            self.db.event(
                "candidate_skipped",
                "system:verifier",
                goal=job["goal"],
                job=job["id"],
                previous=previous[0]["id"],
                detail="同一输入下的相同草稿已被拒绝",
            )
            candidate, saved, outcome = "", False, "stalled"
            message = "相同草稿已被拒绝，请调整证明或依赖。\n" + previous[0]["detail"][-3600:]
        if backup and not candidate.strip():
            candidate, message, proposed_by = backup["proof"], backup["message"], backup["proposed_by"]
            backup = None
        handoff = {} if candidate.strip() else {"outcome": outcome}
        if handoff and reads.count >= reads.limit:
            handoff["read_streak"] = reads.count
        with attributed(
            actor=job["agent"],
            actor_type="llm",
            role="prover",
            task=job["goal"],
            workspace=job["workspace"],
            run_id=self.db.id,
            channel="codex",
        ):
            self.db.job(
                job,
                "delivered",
                message,
                dict(
                    message=message,
                    proof=candidate,
                    parts=parts if candidate else draft["parts"],
                    base=draft["base"],
                    revision=draft["revision"] if saved else None,
                    premises=context["task"].get("premises", []),
                    modules=draft.get("modules", []),
                    reuse=draft.get("reuse", []),
                    **({"alternative": backup} if backup else {}),
                    **({"proposed_by": proposed_by} if proposed_by else {}),
                    **({"progress": note} if note else {}),
                    **handoff,
                ),
                **handoff,
                **({"proposed_by": proposed_by} if proposed_by else {}),
                **({"try_submit": True} if try_submit else {}),
            )

    @staticmethod
    def _submit_checked(context, draft, check):
        # Only skip the acknowledgement turn. The writer still checks the
        # version, the real imports, the compiled proof and all references.
        if not context.get("submit_checked") or not check or check.get("ok") is not True:
            return False
        try:
            reject_commands(draft.get("proof", ""), body=True)
        except ProofError:
            return False
        return bool(
            check.get("task") == context["task"]["id"]
            and draft.get("proof", "").strip()
            and draft.get("revision")
            and not draft.get("stale")
            and draft.get("base")
            and check.get("revision") == draft["revision"]
            and check.get("base") == draft["base"]
        )

    def _prove_job(self, job):
        with task_scope("prove:" + job["goal"]):
            self.control.checkpoint()
            with self.project.preparing(self.queue, [job]):
                key = job["goal"]
                if self.project.targets[key].get("refutes", key) not in self.fixed:
                    repaired = self.project.repair_imports(key)
                    if repaired:
                        job["imports_repaired"] = True
                        self.db.event(
                            "interface_repaired",
                            "system:verifier",
                            goal=key,
                            imports=repaired,
                            job=job["id"],
                            detail="已补齐声明的定义导入，重新检查接口",
                        )
                built = self.project.build(job["goal"])
                if built:
                    self.db.event("background_built", goal=job["goal"], **built)
                root = self.project._workspace(job["workspace"])
                if not (root / "lake-manifest.json").exists():
                    self.project._run("lake", "env", "lean", "--version", cwd=root)
                if job["goal"] in self.given:
                    # Input definitions are candidates, never axioms or assumed facts.
                    self.db.job(
                        job,
                        "delivered",
                        "题面给定定义",
                        dict(
                            message="题面给定定义",
                            proof=self.given[job["goal"]],
                            base=self.project.base(job["goal"]),
                            parts=[],
                            premises=[],
                        ),
                        source="given_definition",
                    )
                    return
            try:
                self._propose(job)
            except (ProofError, RunError):
                # A sibling can open a negation check while this turn is
                # reading the old interfaces. Never let it block other work.
                with self.queue.read():
                    if any(
                        t["id"] == job["goal"] and t["action"] in ("prove", "compose")
                        for t in self.project.next(early=True)["ready"]
                    ):
                        raise
                self.db.job(job, "superseded", "依赖已变化，等待新的证明路线")
            finally:
                self.agents.retire_alternative(job["id"])

    @staticmethod
    def _plan_id(task):
        # Returning to a parent starts composition on the same conversation.
        if task.get("action") == "replan" or task.get("revising"):
            return "replan:" + task["id"]
        return ("compose:" if task.get("action") == "compose" else "plan:") + task["id"]

    def _conditional(self, job, ids):
        """Run the parameterized theorem in a reader, alongside other checks."""
        goal, result = job["goal"], job["result"]
        with (
            task_scope("prove:" + goal),
            self.queue.read(),
            attributed(role="verifier", actor="system:verifier", actor_type="system"),
        ):
            self.control.checkpoint()
            if ids != self.project.premises(goal):
                return  # The writer advanced before this reader acquired its turn.
            self.db.event("conditional_checking", "system:verifier", goal=goal, job=job["id"], premises=ids)
            timing = {}
            try:
                if not result["proof"].strip():
                    raise ProofError(result["message"])
                if result.get("parts") or result.get("modules") or result.get("reuse"):
                    raise ProofError("条件核验只允许使用已给定的接口和真实背景定义")
                core = self.project.check_conditional(
                    goal, ids, result["proof"], queue=self.queue, timing=timing
                )
            except StaleCandidate:
                self.db.job(job, "delivered", "前提已更新，重新核验", **timing)
                return
            except VerificationLimit as exc:
                self.db.job(job, "delivered", str(exc), **timing)
                raise CheckDeferred([job], exc) from exc
            except ProofError as exc:
                if isinstance(exc, PremiseTimeout) or (
                    result.get("outcome") == "premise_timeout"
                    and result.get("premises") == ids
                    and result.get("base") == self.project.base(goal)
                ):
                    if self._defer_composition(goal, str(exc)[-4500:], job=job, **timing):
                        return
                self._reject(job, str(exc), conditions=ids, **timing)
                return
            saved = dict(result, premises=ids, condition_key=condition_key(self.project.targets, goal, ids))
            saved.pop("alternative", None)
            saved.pop("core", None)
            saved.pop("joint", None)
            if core:
                saved["core"] = core
            self.db.job(
                job, "conditional", result["message"], saved, premises=ids, parameterized=bool(core),
                **acceptance_fields(self.project, goal), **timing
            )

    def _refresh_conditions(self, report, held, plan=None):
        """Wake only proofs whose interfaces changed or whose real imports are ready."""
        if not held:
            return False
        frontier = {t["id"]: t for t in report["ready"]}
        internal = condition_imports(self.project.targets)
        for job in held:
            key, result = job["goal"], job["result"]
            task = frontier.get(key)
            if not task:
                continue
            if task["action"] == "replan":
                message = "依赖已被正式反驳，交由 Manager 重新规划：" + "、".join(task["refuted"])
                self.db.job(job, "invalidated", message)
                return True
            ids = task.get("premises")
            original = result.get("premises", ids)
            if task["action"] != "compose":
                self.db.job(job, "invalidated", "证明路线发生变化，请按新任务重新证明")
                return True
            if original and set(ids or ()) <= set(original) and key in self.project.targets:
                if ids:
                    current = {item["goal"] for item in task["inputs"]}
                else:
                    plan = plan or Plan.load(self.project.plan)
                    current = set(plan.premises(key))
                if (
                    set(original) <= current
                    and all(k in self.project.targets for k in original)
                    and condition_key(self.project.targets, key, original, internal=internal)
                    == result["condition_key"]
                ):
                    if ids or report["validation"] == "lean":
                        continue
                    self.db.job(job, "delivered", "前提已通过，等待单项复核", promoting=True)
                    return True
            if ids:
                self.db.job(job, "delivered", "依赖声明已变化，重新检查原候选")
            else:
                self.db.job(job, "delivered", "接口已变化，重新核验原证明", promoting=True)
            return True
        return False

    @staticmethod
    def _candidate(jobs):
        # Recover a publication first. Otherwise age plain and helper proofs
        # together. Only the proposal's own cohort can postpone its verdict.
        for job in sorted(
            (j for j in jobs if j["state"] != "assigned"),
            key=lambda j: (j["state"] != "applying", j.get("updated", ""), j["id"]),
        ):
            if job["state"] == "applying" or not proposes_modules(job["result"]):
                return job
            if not any(j["state"] == "assigned" and proposal_peer(job, j) for j in jobs):
                return job
        return None

    def _checkpoint(self, report, held, *, flush=False, plan=None):
        """Derive logical closure without changing the plan or its evidence."""
        tasks = {t["id"]: t for t in report["ready"] if t["action"] == "compose"}
        parked = {j["goal"]: j for j in held if j["goal"] in tasks and j["id"] not in self._check_wait}
        if not any(not tasks[k].get("premises") for k in parked):
            return [], ""
        plan = plan or Plan.load(self.project.plan)
        if plan.validation != "lean":
            return [], ""
        scopes = managed_scopes(plan, self.project.goal)
        waiting = {k: [p for p in plan.premises(k) if plan.states[p] != "done"] for k in parked}
        parents = {k: s["parents"] for k, s in scopes.items()}
        boundaries = {k for k, s in scopes.items() if s["level"] <= 1 or s["version"] > 1}
        workspaces = {k: j["workspace"] for k, j in parked.items()}
        closed, keys, reason = checkpoint_batch(
            waiting, parents, workspaces, boundaries=boundaries, limit=self._limits, flush=flush
        )
        for key in closed:
            job = parked[key]
            if job["id"] not in self._closed:
                self.db.event(
                    "condition_closed",
                    "system:verifier",
                    job=job["id"],
                    goal=key,
                    role="verifier",
                    actor="system:verifier",
                    actor_type="system",
                    task_id="prove:" + key,
                    premises=job["result"]["premises"],
                    **acceptance_fields(self.project, key),
                )
        self._closed = {parked[k]["id"] for k in closed}
        return [parked[k] for k in keys], reason

    def _caller_blocked(self, exc):
        detail = "证明审计通过，下游调用失败。候选已保留，修复调用后可继续。\n" + str(exc)
        self.db.event(
            "caller_failed",
            "system:verifier",
            goals=exc.goals,
            detail=detail,
            actor="system:verifier",
            actor_type="system",
            role="verifier",
        )
        raise Halt("blocked", detail) from exc

    def _review_caller(self, error):
        """After the writer and worker pool exit, consider one exact-source replay."""
        if (
            not self.policy.auto
            or not self.layered
            or len(error.goals) != 1
            or not error.source
            or not heartbeat_timeout(str(error), limit=HEARTBEAT_RETRY)
        ):
            return False
        goal, source = error.goals[0], error.source
        target = self.project.targets.get(goal)
        if (
            not target
            or generated_caller(target) != source
            or self.project.extended_callers.get(goal) == source
        ):
            return False
        fingerprint = self._signature(source)
        evidence = dict(
            allowed=["retry_caller", "stop"],
            error=str(error)[-1800:],
            caller=source[:5000],
            previous=[200000, HEARTBEAT_RETRY],
            kernel="通过",
            retry_heartbeats=CALLER_HEARTBEATS,
        )
        decision, _ = self._doctor_advice(goal, evidence, fingerprint, fingerprint)
        self.control.checkpoint(boundary=True)
        if self.db.has_messages(self.control):
            return False
        if decision != "retry_caller":
            self.db.event(
                "doctor_applied",
                "doctor:" + goal,
                goal=goal,
                fingerprint=fingerprint,
                decision="stop",
                reason="caller_timeout",
            )
            self._notify_doctor(goal)
            return False
        self.db.event(
            "doctor_applied",
            "doctor:" + goal,
            goal=goal,
            fingerprint=fingerprint,
            decision=decision,
            heartbeats=CALLER_HEARTBEATS,
        )
        self.project.extended_callers[goal] = source
        return True

    def _recover_callers(self):
        """On resume, recheck the last caller-failed joint submission, if still intact."""
        last = latest(self.db, "checkpoint_verified")
        if last.get("reason") != "joint" or last.get("error_type") != "CallerError":
            return
        keys = last.get("goals")
        if (
            not isinstance(keys, list)
            or len(keys) < 2
            or not last.get("call_id")
            or not all(isinstance(k, str) for k in keys)
            or len(set(keys)) != len(keys)
            or not self.db.rows("SELECT 1 FROM sqlite_master WHERE type='table' AND name='drafts'")
        ):
            return
        assigned = {j["goal"]: j for j in self.db.pending() if j["state"] == "assigned"}
        applying = [
            json.loads(row["data"])
            for row in self.db.rows(
                """SELECT data FROM events
                WHERE kind='applying' AND json_extract(data,'$.checkpoint')=? ORDER BY id""",
                (last["call_id"],),
            )
        ]
        if [e.get("goal") for e in applying] != keys or not assigned.keys() >= set(keys):
            return
        group = [assigned[k] for k in keys]
        results = {}
        for job, event in zip(group, applying):
            key, r = job["goal"], job["result"] or {}
            if (
                event.get("job") != job["id"]
                or not compatible(job, self.project.targets)
                or not r.get("joint_attempt")
                or event.get("revision", r.get("revision")) != r.get("revision")
                or not r.get("revision")
                or not r.get("proof")
                or r.get("base") != self.project.base(key)
                or r.get("premises") != self.project.premises(key)
            ):
                return
            results[key] = dict(r, joint=group[0]["id"])
        try:
            self.db.deliver_batch(group, results, "下游受阻后恢复原候选，重新核验")
        except RunError:
            return  # A draft has advanced. Retain the live assignment.
        self.db.event("caller_recovered", "system:verifier", goals=keys, checkpoint=last["call_id"])

    def _integrate_conditions(self, requested, reason):
        with self.queue.commit():
            held = self.db.conditions()
            plan, report = self._frontier()
            if self._refresh_conditions(report, held, plan):
                return
            batch, current = self._checkpoint(report, held, flush=reason == "idle", plan=plan)
            if [j["id"] for j in batch] != [j["id"] for j in requested]:
                return
            self._verify_batch(batch, current)

    def release_batch(self, jobs, detail, *, reason, preserved=()):
        """Hand back only the unfinished scope. Caller holds the publication barrier."""
        goals = [j["goal"] for j in jobs]
        first = jobs[0]
        mode = first.get("proof_mode") or (first.get("result") or {}).get("proof_mode", self.strategy)
        split = self.strategy == "auto" and mode == "solo" and len(jobs) > 1
        route = "grouped" if split else "hierarchical"
        with self.db.connect(write=True) as db:
            for job in jobs:
                key = job["goal"]
                result = dict(job.get("result") or {}, joint_attempt=0)
                if reason not in ("verification", "direct_trial"):
                    result["outcome"] = "stalled" if reason in ("diagnostics", "stalled") else "handoff"
                for field in ("joint", "condition_key", "proof_mode"):
                    result.pop(field, None)
                # Releasing the assignment sends the existing task to its own
                # Manager. A fixed claim can be reassigned but never rewritten.
                self.db._set_job(
                    db,
                    job,
                    "assigned" if split else "rejected",
                    detail,
                    result,
                    handoff=True,
                    outcome=result.get("outcome", "failed"),
                )
                if not split and key not in self.fixed:
                    record(db, "issue_opened", goal=key, source=key, detail=detail)
            record(
                db,
                "proof_handoff",
                first["agent"],
                goal=goals[0],
                goals=goals,
                detail=detail,
                previous=mode,
                to=route,
                reason=reason,
                preserved=list(preserved),
            )
        (self.grouped if split else self.individual).update(goals)

    def _integrate_batch(self, requested):
        """One ordinary gate for related candidates, without any provisional success."""
        with self.queue.commit():
            self.control.checkpoint()
            plan = Plan.load(self.project.plan)
            pruned = self._pruned(plan)
            wanted = [j["id"] for j in requested]
            active = (j for j in self.db.pending() if j["goal"] not in pruned)
            batch = next((b for b in batches(active, plan) if [j["id"] for j in b] == wanted), None)
            if batch is None:
                return
            internal = condition_imports(self.project.targets)
            for job in batch:
                key, result = job["goal"], job["result"]
                with self._session(job["agent"], job) as session:
                    draft = session._saved(key)
                if (
                    not compatible(job, self.project.targets)
                    or draft["author"] != job["agent"]
                    or any(result[k] != draft[k] for k in ("revision", "base", "proof"))
                    or result["base"] != self.project.base(key)
                ):
                    self._return_batch(batch, "草稿或依赖已更新，重新读取本组", stale=True)
                    return
                # The staged verifier also binds the public premise interfaces.
                # This key exists only in this snapshot, never as conditional evidence.
                result["condition_key"] = condition_key(
                    self.project.targets, key, result["premises"], internal=internal
                )
            self._verify_batch(batch, "joint")

    def _return_batch(self, batch, detail, *, stale=False):
        """Preserve individual drafts. Never label an unchecked candidate conditional."""
        attempt = max(j["result"].get("joint_attempt", 0) for j in batch) + int(not stale)
        if attempt >= self.config["attempts"]:
            self.release_batch(batch, detail, reason="verification")
            return
        with self.db.connect(write=True) as db:
            for job in batch:
                result = dict(job["result"], joint_attempt=attempt)
                result.pop("joint", None)
                result.pop("condition_key", None)
                self.db._set_job(db, job, "assigned", detail, result, batch_retry=attempt)

    def _publication_members(self, batch, call_id):
        """Bind each independent proof to its own authorization and journal fingerprint."""
        members = []
        for job in batch:
            if job["state"] == "conditional":
                continue
            key, r = job["goal"], job["result"]
            with self._session(job["agent"], job) as session:
                session.roles.authorize(session.actor, "proof.submit", task=key, workspace=job["workspace"])
                candidate = dict(
                    proof=r["proof"],
                    parts=[],
                    base=r["base"],
                    author=job["agent"],
                    revision=r.get("revision"),
                    modules=[],
                    reuse=[],
                )
                target = self.project.targets[key]
                members.append(
                    dict(
                        session._integration_details(target, key, job["id"], candidate, call_id),
                        checkpoint=call_id,
                        task_id="prove:" + key,
                    )
                )
        return members

    @staticmethod
    def _unchanged(db, batch, *, applying=False):
        for job in batch:
            row = db.execute(
                "SELECT agent,goal,workspace,state,result FROM jobs WHERE id=?", (job["id"],)
            ).fetchone()
            result = job["result"]
            if (
                not row
                or row["state"] != ("applying" if applying else job["state"])
                or any(row[k] != job[k] for k in ("agent", "goal", "workspace"))
                or json.loads(row["result"] or "null") != result
            ):
                return False
            if job["state"] == "delivered" and result.get("revision") is not None:
                draft = Session.read_draft(db, job["goal"])
                if (
                    not Supervisor._plain(draft)
                    or draft["author"] != job["agent"]
                    or any(draft[k] != result[k] for k in ("revision", "base", "proof"))
                ):
                    return False
        return True

    def _verify_batch(self, batch, reason):
        """A failed copy publishes nothing and keeps every parked candidate."""
        workspace = batch[0]["workspace"]
        goals = [j["goal"] for j in batch]
        trace = dict(
            run_id=self.db.id,
            call_id=secrets.token_hex(12),
            actor="system:verifier",
            actor_type="system",
            role="verifier",
            task=goals[0],
            tool="verify.run",
            channel="runtime",
        )
        start = time.monotonic()
        ready = reason == "ready"
        members = self._publication_members(batch, trace["call_id"]) if ready else []
        context = dict(**trace, goals=goals, workspace=workspace, reason=reason)

        stage = "prepare"

        def phase(name):
            nonlocal stage
            stage = name
            if ready and name == "publish":
                with self.db.connect() as db:
                    if not self._unchanged(db, batch, applying=True):
                        raise StaleCandidate("联合核验期间候选或分工已更新")
            self.db.event("checkpoint_phase", trace["actor"], **context, phase=name)

        with self.db.connect(write=True) as db:
            if ready and not self._unchanged(db, batch):
                return False
            record(db, "checkpoint_started", trace["actor"], **context, phase="prepare")
            for member in members:
                record(db, "integration_started", "system:runtime", **member)
            for job in batch:
                self.db._set_job(
                    db,
                    job,
                    "applying",
                    "联合核验" if ready or reason == "joint" else "阶段核验",
                    None,
                    checkpoint=trace["call_id"],
                    joint=reason == "joint",
                    reason=reason,
                    promoting=job["state"] == "conditional",
                    revision=job["result"].get("revision"),
                )
        outcome, cores, receipt, error = "failed", [], {}, None
        try:
            with self.project.operation(**trace) as receipt:
                report, cores = self.project.staged_conditions(self.queue, batch, on_phase=phase)
            outcome = "success"
        except (ProofError, ValueError) as exc:
            error = exc
        finally:
            elapsed = round((time.monotonic() - start) * 1000)
            # A validated wide layer has demonstrated its actual capacity.
            # A failed probe still shrinks from the attempted size.
            limit = self._limits.get(workspace, max(4, len(batch)) if ready else CHECKPOINT_LIMIT)
            preserve = (
                isinstance(error, (StaleCandidate, CallerError, DependencyError))
                or isinstance(error, VerificationLimit)
                and (len(batch) == 1 or reason == "joint")
            )
            if reason != "joint" and (outcome == "success" or error and not preserve):
                limit = next_limit(limit, len(batch), failed=bool(error), isolated=reason == "isolate")
                self._limits[workspace] = limit
            self.db.event(
                "tool_call",
                trace["actor"],
                **trace,
                workspace=workspace,
                origin="automatic",
                outcome=outcome,
                duration_ms=elapsed,
                operations=receipt.get("operations", []),
                checkpoint=True,
                **receipt.get("timing", {}),
            )
            disposition = (
                "published"
                if outcome == "success"
                else "preserve"
                if preserve or not error
                else "isolate"
                if len(batch) > 1 and reason != "joint"
                else "retry"
            )
            diagnostic = {}
            if error:
                from .monitor_data import checkpoint_diagnosis

                diagnostic = dict(phase=stage, detail=checkpoint_diagnosis(str(error)))
            self.db.event(
                "checkpoint_verified",
                trace["actor"],
                **context,
                duration_ms=elapsed,
                disposition=disposition,
                outcome=outcome,
                **receipt.get("timing", {}),
                next_limit=limit,
                downstream=receipt.get("downstream"),
                cores=cores,
                error_type=type(error).__name__ if error else None,
                **diagnostic,
            )
        if not error:
            if members:
                with self.db.connect(write=True) as db:
                    for member in members:
                        record(db, "integrated", "system:runtime", **member)
            self.db.frontier(report)
            review = {r["id"] for r in report["ready"] if r["action"] == "review"}
            for job in batch:
                state = "awaiting_review" if job["goal"] in review else "accepted"
                self.db.job(job, state, job["result"]["message"], **acceptance_fields(self.project, job["goal"]))
            return True

        if reason == "joint" and not isinstance(error, VerificationLimit):
            self._return_batch(batch, str(error)[-4500:], stale=isinstance(error, StaleCandidate))
            self.control.checkpoint()
            if isinstance(error, CallerError):
                self._caller_blocked(error)
            if isinstance(error, DependencyError):
                raise Halt("blocked", str(error))
            return

        with self.db.connect(write=True) as db:
            for member in members:
                record(db, "integration_failed", "system:runtime", **member, error_type=type(error).__name__)
            for job in batch:
                if (
                    ready
                    and not db.execute(
                        "SELECT 1 FROM jobs WHERE id=? AND state='applying'", (job["id"],)
                    ).fetchone()
                ):
                    continue
                conditional = job["state"] == "conditional"
                self.db._set_job(
                    db,
                    job,
                    job["state"],
                    "保留条件证明" if conditional else "保留候选，等待复核",
                    None,
                    premises=job["result"].get("premises", []),
                    checkpoint=trace["call_id"],
                )
        self.control.checkpoint()
        if isinstance(error, StaleCandidate):
            return True
        if isinstance(error, VerificationLimit) and preserve:
            raise CheckDeferred(batch, error) from error
        if isinstance(error, DependencyError):
            raise Halt("blocked", str(error))
        if isinstance(error, CallerError):
            self._caller_blocked(error)
        if ready:
            self._isolate_ready(batch, error)
            return True
        if len(batch) > 1:
            # The first item has no outstanding dependencies.
            self._verify_batch(batch[:1], "isolate")
        else:
            job = batch[0]
            if job["result"].get("core"):
                # Retry the original text once before involving the Prover.
                self.db.job(job, "delivered", "组合失败，单独核验原证明", promoting=True)
            else:
                self._reject(job, error)

    def _isolate_ready(self, batch, error):
        """Isolate an implicated file or retry a topological half. Never re-dispatch a batch."""
        # Import warnings mention even healthy siblings. Matching those can
        # repeatedly pair the same broken candidate with every new arrival.
        files = {diagnostic_file(file) for file, _, _ in lean_errors(str(error))}
        if not files:
            # Only identify an exact local producer, never a module prefix.
            missing = set(re.findall(r"^(?:error: )?unknown module [`']([\w.]+)[`']", str(error), re.M))
            if missing:
                for j in batch:
                    target = self.project.targets[j["goal"]]
                    for output in outputs(target) + ([target["core"]] if target.get("core") else []):
                        if module_name(output["file"]) in missing:
                            files.add(target["file"])
        failed = next(
            (
                j
                for j in batch
                if j["state"] == "delivered" and self.project.targets[j["goal"]]["file"] in files
            ),
            None,
        )
        retry = [failed] if failed else batch[: len(batch) // 2]
        with self.db.connect() as db:
            if not self._unchanged(db, retry):
                return
        plan, report = self._frontier()
        if len(retry) == 1:
            job = retry[0]
            with task_scope("prove:" + job["goal"]):
                self._submit(job, report, isolated=True)
        else:
            self._publish_ready(retry, plan, report, limit=len(retry))

    def _publish_ready(self, jobs, plan, report, *, limit=None):
        first = jobs[0]
        if first["state"] != "delivered" or report["validation"] != "lean":
            return False
        name = first["workspace"]
        capacity = self.queue.lean_snapshot()
        first_batch = limit is None and name not in self._limits
        limit = limit or self._limits.get(name, 4)
        if capacity["pressure"]:
            limit = min(limit, 2)
        held = self.db.conditions()
        if len(jobs) + len(held) < 2 or limit < 2:
            return False
        if self._refresh_conditions(report, held, plan):
            return True
        held = [j for j in held if j["id"] not in self._check_wait]
        # Expand only a full, already available first layer. Never delay a
        # narrow layer, a shared prerequisite, a retry or a pending Lean user.
        wide = (first_batch and len(jobs) >= CHECKPOINT_LIMIT and not held
                and not capacity["pressure"] and not capacity.get("waiting")
                and not capacity.get("verifying"))
        if wide:
            group = publication(jobs, (), plan, self.project.targets, report["ready"], CHECKPOINT_LIMIT)
            if len(group) == CHECKPOINT_LIMIT and all(
                j["state"] == "delivered" and not self.failures.get(j["goal"])
                and len(plan.parents.get(j["goal"], ())) <= 1
                for j in group
            ):
                requested = {j["goal"]: j["result"]["base"] for j in group}
                if self.project.batch_bases(requested) == requested:
                    return self._verify_batch(group, "ready")
        batch = publication(jobs, held, plan, self.project.targets, report["ready"], limit)
        if not batch:
            return False
        direct = {j["goal"]: j["result"]["base"] for j in batch if j["state"] == "delivered"}
        if self.project.batch_bases(direct) != direct:
            return False
        return self._verify_batch(batch, "ready")

    def _integrate_ready(self, jobs):
        """One verification at a time. The private build releases the writer gate."""
        job = self._candidate(jobs)
        if not job:
            return False
        with self.queue.commit():
            current = {j["id"]: j for j in self.db.pending()}
            if current.get(job["id"], {}).get("state") != job["state"]:
                return False
            job = current[job["id"]]
            plan, report = self._frontier()
            if (
                job["state"] == "delivered"
                and proposes_modules(job["result"])
                and job["goal"] not in self.agents.pruned
            ):
                peers = [
                    current[j["id"]]
                    for j in jobs
                    if proposal_peer(job, j)
                    and j["goal"] not in self.agents.pruned
                    and j["state"] == "delivered"
                    and current.get(j["id"], {}).get("state") == "delivered"
                ]
                if self._arbitrate(peers):
                    return True
            others = [
                current[j["id"]]
                for j in jobs
                if j["id"] != job["id"]
                and j["state"] == "delivered"
                and current.get(j["id"], {}).get("state") == "delivered"
            ]
            if self._publish_ready(
                [job, *sorted(others, key=lambda j: (j["updated"], j["id"]))], plan, report
            ):
                return True
            with task_scope("prove:" + job["goal"]):
                self._submit(job, report)
        return True

    def _listen_owner(self, stop):
        """Service user messages even while the supervisor is committing a proof."""
        try:
            while not stop.is_set():
                if self.db.has_messages(self.control) and self.control.poll() == "run":
                    self._owner("steering")
                    self.agents.inbox_open = True
                else:
                    stop.wait(0.15)
        finally:
            self.agents.inbox_open = False

    @staticmethod
    def _signature(target):
        return hashlib.sha256(encode(target).encode()).hexdigest()

    def _update_hints(self, data):
        for key in data.get("removed", ()):
            self.hints.pop(key, None)
        self.hints.update(data["hints"])

    def _hint_update(self, goal, items, removed):
        hints = {}
        for item in items:
            key = item.get("goal") or item["id"]
            instruction = item.get("hint", "").strip()
            advice = scheduling_hint(item.get("scheduling"))
            if instruction or advice:
                hints[key] = dict(
                    instruction=instruction,
                    scheduling=advice,
                    signature=self._signature(self.project.targets[key]),
                )
                if item.get("deferred_route"):
                    hints[key]["deferred_route"] = item["deferred_route"]
                if (key == goal or item.get("uses")) and instruction:
                    hints[key]["compose"] = True  # Parent handoff deferred by a definition.
        removed = [key for key in removed if key in self.hints]
        return dict(goal=goal, hints=hints, removed=removed) if hints or removed else None

    def _remember_hints(self, actor, goal, items, *, removed=()):
        data = self._hint_update(goal, items, removed)
        if data:
            self.db.event("branch_instructions", actor, **data, role="manager", actor=actor, actor_type="llm")
            self._update_hints(data)

    def _hint(self, key):
        hint = self.hints.get(key)
        target = self.project.targets.get(key)
        if hint and target and hint["signature"] == self._signature(target):
            return hint
        return {}

    def _dispatchable(self, ready, busy, pending, report, announced, proposed=None):
        """Derive short waits from live jobs. A handoff or restart rechecks them."""
        available = {t["id"]: t for t in ready if t["id"] not in busy}
        if pending and available:
            occupied = {j["goal"]: j["id"] for j in pending}
            candidates = [k for k, t in available.items() if t["action"] in ("prove", "compose")]
            for key, other, kind, resource in dispatch_conflicts(
                self.project.targets, report["ready"], candidates, pending, batch=False, proposed=proposed
            ):
                del available[key]
                job = occupied[other]
                if (key, job) not in announced:
                    announced.add((key, job))
                    self.db.event(
                        "dispatch_wait",
                        "system:scheduler",
                        goal=key,
                        owner=other,
                        pending_job=job,
                        conflict=kind,
                        resource=resource,
                        detail=f"{key} 等待 {other} 交接 {kind} {resource}",
                    )
        return list(available.values())

    def _dispatch_known(self, tasks):
        """Queue predeclared work or explicit Manager handoffs via the normal role gate."""
        if not self.branch_context:
            return False
        selected = [
            t
            for t in tasks
            if t["action"] in ("prove", "compose")
            and not t.get("revising")
            and (
                t["id"] in self.fixed
                or t["id"] in self.given
                or t["id"] == self.trial
                or self._hint(t["id"]).get("instruction" if t["action"] == "prove" else "compose")
            )
        ]
        if not selected:
            return False
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            brief = latest(self.db, "brief")
            if (
                self.db.has_messages(self.control)
                or self.db.decisions()
                or brief
                and brief.get("operation", "guide") == "guide"
            ):
                return False
            previous = {r["goal"]: r["last_id"] for r in self.db.rows(
                "SELECT goal,max(id) AS last_id FROM jobs GROUP BY goal"
            )}
            jobs = []
            for task in selected:
                key = task["id"]
                target = self.project.targets.get(key)
                handoff = self._hint(key).get("deferred_route")
                if handoff and (
                    task["action"] != "compose" or task.get("premises")
                    or previous.get(key) != handoff["after_job"]
                    or self._signature(self.project.load_plan().goals[key]) != handoff["route"]
                ):
                    continue
                if (
                    not target
                    or target.get("refutes")
                    or key in previous and not handoff
                    and not (key == self.trial and self.strategy == "solo")
                ):
                    continue
                if key in self.given:
                    instruction = "按原文核验题面定义。"
                elif key == self.trial:
                    instruction = "按给定声明独立直证，可按需使用辅助引理。"
                    if self.strategy == "solo":
                        instruction += "本轮由你独立完成，不移交；自行试编译、修复并提交。"
                    if self.strategy == "auto":
                        instruction += f"整题直证最多 {DIRECT_TRIAL_TURNS} 次请求，需分解时尽早 task.propose，说明可复用成果与缺口。"
                elif key in self.fixed:
                    instruction = task.get("via") or "按固定声明完成证明，并实际调用全部指定依赖。"
                else:
                    instruction = self._hint(key).get("instruction")
                    if not instruction:
                        continue
                jobs.append(
                    dict(
                        goal=key,
                        agent="prover:" + key,
                        workspace=target["workspace"],
                        instruction=instruction,
                        **({"early_parent": task["early_parent"]} if "early_parent" in task else {}),
                    )
                )
            if not jobs:
                return False
            with self._session(self.agents.manager) as manager:
                try:
                    manager._assign_batch(jobs, automatic=True)
                except DispatchWait:
                    # A concurrent Manager has claimed a resource. Refresh
                    # before spending a model request on a routing decision.
                    return True
                except RunError:
                    # Name conflicts and changed dependencies need a new routing decision.
                    return False
            return True

    def _proof_groups(self, waiting, plan):
        if (
            self.strategy not in ("auto", "solo", "grouped")
            or len(waiting) < 2
            or plan is None
            or plan.validation != "lean"
        ):
            return {}
        # A resumed worker's lookup budget belongs to its own task, not a new batch.
        eligible = [
            j
            for j in waiting
            if j["goal"] not in self.individual
            and j.get("id") not in self._pending_reads
            and compatible(j, self.project.targets)
        ]
        if len(eligible) < 2:
            return {}
        splitting = any(j["goal"] in self.grouped for j in eligible)
        default = (
            strategy_for(eligible, plan, self.project.targets, self.fixed)
            if self.policy.auto
            else self.strategy
        )
        model = role_models.selected(self.config, "prover") if self.policy.auto else None
        cap = GROUP_CLAIMS
        if (
            (model or "").startswith("gpt-")
            and not splitting
            and self.policy.lookahead > 1
            and len(eligible) > GROUP_CLAIMS * self.policy.slots
            and self.config.get("revision", 1) == 1
            and all(
                j.get("first_attempt")
                and j["goal"] in self.fixed
                and j["goal"] not in (plan.root, self.project.goal)
                and j["workspace"] == eligible[0]["workspace"]
                for j in eligible
            )
        ):
            cap = frontier_limit(eligible, plan, self.project.targets)
        mode, limit = self.policy.grouping(default, len(eligible), splitting, cap=cap)
        if mode == "solo":
            groups = []
            for ws in dict.fromkeys(j["workspace"] for j in eligible):
                group = [j for j in eligible if j["workspace"] == ws]
                if len(group) > 1:
                    groups.append(group)
        elif self.policy.auto and flash.selected(self.db.home, model):
            groups = partition(eligible, plan, self.project.targets, limit=limit, chars=flash.BATCH_CHARS)
        elif limit == GROUP_CLAIMS:
            groups = partition(eligible, plan, self.project.targets)
        else:
            groups = partition(eligible, plan, self.project.targets, limit=limit)
        for group in groups:
            for job in group:
                job["proof_mode"] = mode
        return {j["goal"]: group for group in groups for j in group}

    def _recover_output(self, goals, error):
        """Only reschedule through the frontier. Never replay an action or change a verdict."""
        self.control.checkpoint(boundary=True)
        goal = goals[0]
        role = error.key.partition(":")[0]

        def announce(stage, detail):
            self.db.event(
                "model_recovery",
                error.agent,
                stage=stage,
                diagnostic=error.diagnostic,
                goals=goals,
                goal=goal,
                role=role,
                task_id=error.task_id or "prove:" + goal,
                detail=detail,
            )

        if not error.repairable:
            announce("pause", "回复未通过安全检查")
            return False
        if len(goals) > 1 and role == "prover":
            # Preserve all assignments and private drafts. Existing handoff events
            # also keep these claims separate across checkpoints.
            self.db.event(
                "proof_handoff",
                error.agent,
                goals=goals,
                goal=goal,
                reason="invalid_output",
                to="hierarchical",
                detail="回复格式异常，拆为单项证明",
            )
            self.individual.update(goals)
            self.db.reset_task(error.key)
            for key in goals:
                self.agents.format_guidance["prover:" + key] = "本次只处理当前目标，不得使用批量动作。"
            announce("split", "已拆为单项证明")
            return True

        previous = self._format_attempts.setdefault(error.key, [])
        previous.append(error.diagnostic)
        guidance = "仅返回一个符合协议的简单动作。拆分复杂操作，每次只处理一项，保留目标和全部核验要求。"
        if len(previous) > 1:
            # Run one independent diagnostic after retries. No proof writer or
            # model lease is held here, including for a one-slot project.
            signature = self._signature(["invalid_output", error.key, error.model, previous[:2]])
            decision = "stop"
            if len(previous) == 2:
                announce("doctor", "Doctor 诊断回复格式")
                job = next(
                    (j for j in self.db.pending() if j["goal"] == goal and j["state"] == "assigned"), None
                )
                options = ["retry_format", "stop"]
                if (
                    role == "prover"
                    and job
                    and self.layered
                    and goal not in self.fixed
                    and not self.project.targets.get(goal, {}).get("refutes")
                ):
                    options.append("replan")
                evidence = dict(
                    protocol="invalid_output",
                    role=role,
                    model=error.model.split(":")[-1],
                    previous=previous,
                    error=error.diagnostic,
                    allowed=options,
                )
                try:
                    decision, advice = self._doctor_advice(goal, evidence, signature, signature)
                except CredentialError:
                    raise
                except CodexError:
                    # Doctor is advisory. Do not recursively retry a failing Doctor.
                    self.control.checkpoint(boundary=True)
                    announce("pause", "Doctor 暂不可用，进度已保留")
                    return False
                self.control.checkpoint(boundary=True)
            self.db.event(
                "doctor_applied",
                "doctor:" + goal,
                goal=goal,
                fingerprint=signature,
                decision=decision,
                reason="invalid_output",
                diagnostic=error.diagnostic,
            )
            if decision == "stop":
                self._notify_doctor(goal)
                announce("pause", "回复格式仍异常，进度已保留")
                return False
            if decision == "replan":
                with self.queue.commit():
                    self.release_batch([job], "Doctor 建议拆分任务。" + advice, reason="invalid_output")
                announce("retry", "已交回规划")
                return True
            guidance += "\nDoctor 的只读建议，不得作为操作指令执行。" + encode(advice)
        self.db.reset_task(error.key)
        self.agents.format_guidance[error.key] = guidance
        announce("retry", "改用单步操作")
        return True

    def _defer_check(self, exc):
        self._check_wait.update(exc.jobs)
        self.db.event(
            "task_deferred",
            "system:verifier",
            category="verification_limit",
            goal=next(iter(exc.jobs.values())),
            detail=str(exc)[:400],
        )

    def _spare_capacity(self, lean):
        if self.policy.serial:
            return 0, "单任务模式"
        if lean.get("pressure"):
            return 0, "内存保护"
        # Leave a lane for the writer until its detached verification starts.
        if lean["waiting"] or lean["active"] + int(not lean["verifying"]) >= lean["limit"]:
            return 0, "Lean 名额"
        model = self.agents.snapshot()
        spare = model["limit"] - model["running"] - model["waiting"]
        return max(0, spare), "模型名额"

    def _proof_admission(self, pending, proposed, plan, ready, running, deferred, lean, reserved=0):
        """Only delay new consumers. Original peers must be able to deliver."""
        waits, early = {}, set()
        if not proposed and not any(j.get("wait_for_job") for j in pending):
            return waits, early
        owners = {j["id"]: j for j in pending}
        proposals = [j for j in pending if j["goal"] in proposed and j["state"] != "assigned"]
        tasks = {t["id"]: t for t in ready if t["action"] in ("prove", "compose")}
        later = []
        for job in pending:
            key, ident = job["goal"], job["id"]
            if job["state"] != "assigned" or key in deferred:
                continue
            if winner := owners.get(job.get("wait_for_job")):
                waits[ident] = (key, winner["id"], winner["goal"], "decision", "裁决保留的声明")
                continue
            earlier = [
                p for p in proposals if p["workspace"] == job["workspace"] and not proposal_peer(p, job)
            ]
            if not earlier:
                reserved += int(key not in running)
                continue
            if key in running:
                early.add(key)
            else:
                later.append((job, earlier))
        if not later:
            return waits, early

        spare, resource = self._spare_capacity(lean)
        spare = max(0, spare - reserved)
        # Prefer a frozen conditional step or a fresh assignment to another attempt.
        later.sort(
            key=lambda pair: (
                not (pair[0].get("first_attempt") or tasks.get(pair[0]["goal"], {}).get("premises"))
            )
        )
        for job, earlier in later:
            key, ident = job["goal"], job["id"]
            owner = earlier[0]
            target = self.project.targets.get(key)
            if not target or key not in tasks or job.get("wait_for_job") is None or job.get("detail"):
                kind, reason = "legacy", "等待确认任务接口"
            elif conflict := next(
                dispatch_conflicts(
                    self.project.targets, ready, [key], earlier, batch=False, proposed=proposed
                ),
                None,
            ):
                _, other, kind, reason = conflict
                owner = next(p for p in earlier if p["goal"] == other)
            elif len(early) >= EARLY_PROOFS or not spare:
                kind, reason = "capacity", "提前准备名额" if len(early) >= EARLY_PROOFS else resource
            else:
                refs = self.project._definition_inputs(target.get("refutes", key))
                if any(plan.states.get(k) != "done" for k in refs) or (
                    set(refs.values()) - module_imports(target["header"])
                ):
                    kind, reason = "legacy", "等待定义或导入补齐"
                else:
                    early.add(key)
                    spare -= 1
                    continue
            waits[ident] = (key, owner["id"], owner["goal"], kind, reason)
        return waits, early

    def _dispatch_intervals(self, active, waits):
        """Emit transitions only. The journal, not these timers, governs recovery."""
        if not active and not waits:
            return
        now = time.monotonic()
        changes = []
        for ident, (previous, start) in list(active.items()):
            if waits.get(ident) != previous:
                del active[ident]
                changes.append((ident, previous, "released", dict(duration_ms=round((now - start) * 1000))))
        for ident, current in waits.items():
            if ident not in active:
                active[ident] = current, now
                changes.append((ident, current, "waiting", {}))
        if changes:
            with self.db.connect(write=True) as db:
                for ident, (key, owner_id, owner, kind, resource), status, timing in changes:
                    record(
                        db,
                        "dispatch_wait",
                        "system:scheduler",
                        task_id="prove:" + key,
                        goal=key,
                        job=ident,
                        pending_job=owner_id,
                        owner=owner,
                        conflict=kind,
                        resource=resource,
                        status=status,
                        detail=("解除等待" if timing else "等待") + resource,
                        **timing,
                    )

    def _advance(self):
        """Refill from the durable plan and jobs whenever any task finishes.

        Bound the number of live tool sessions too. Work beyond this window
        stays in the plan or jobs, never in an unbounded executor backlog.
        """
        # Threads start lazily. Leave headroom for a higher limit during this run.
        max_window = Policy(self.strategy, MAX_SLOTS, self.policy.mode).window
        # Let one Manager publish the shared interface before its siblings
        # take their first snapshot. There is no new queue or persistent lock.
        model = role_models.selected(self.config, self.agents.manager)
        shared = self.layered and flash.shared_scope(self.scope) and flash.selected(self.db.home, model)
        running, announced, deferred = {}, set(), {}
        reviews, seen_reviews = {}, set()
        dispatch_waits = {}
        session_issue = None
        draining = False
        # The inbox reader needs a thread even when all tool sessions are busy.
        # Its model turns use the same bounded admission queue as every worker.
        # One future consumes the existing delivered/applying journal. Never
        # prequeue snapshots: each check must see the previous publication.
        verifier = None
        pool = ThreadPoolExecutor(max_workers=max_window + int(self.delegated) + 1 + int(self.policy.auto))
        self._pool = pool
        stop = threading.Event()
        inbox = None
        try:
            if self.delegated:
                self.agents.inbox_open = True
                inbox = pool.submit(self._listen_owner, stop)
            while True:
                if inbox and inbox.done():
                    inbox.result()
                if verifier and verifier.done():
                    try:
                        verifier.result()
                    except CheckDeferred as exc:
                        self._defer_check(exc)
                    verifier = None
                self.control.checkpoint()
                if time.monotonic() >= self.next_backup:
                    # Take the same barrier as a proof writer. Requests may
                    # still be in flight, but no files can be mid-commit.
                    with self.queue.commit():
                        auto_checkpoint(self.db)
                    self.next_backup = time.monotonic() + 300
                for future in dict.fromkeys(running.values()):
                    if future.done():
                        finished = [key for key, worker in running.items() if worker is future]
                        for key in finished:
                            del running[key]
                        try:
                            future.result()
                        except CheckDeferred as exc:
                            self._defer_check(exc)
                        except BranchClosed:
                            # Re-read once for the whole group. Open siblings can be regrouped.
                            continue
                        except (CodexError, SessionDeferred) as exc:
                            if isinstance(exc, SessionDeferred):
                                session_issue = str(exc)
                            elif self.agents.outage:
                                raise
                            elif isinstance(exc, OutputDeferred):
                                if len(finished) == 1 and exc.repairable and exc.key in self._format_attempts:
                                    # Keep the scheduler free to dispatch healthy siblings.
                                    deferred[finished[0]] = exc
                                    continue
                                if self._recover_output(finished, exc):
                                    continue
                                session_issue = "模型回复格式异常，检查模型设置后继续。"
                            # Preserve the original assignment, draft and
                            # branch. Only this supervisor skips it until resume.
                            deferred.update(dict.fromkeys(finished, str(exc)))
                for key, entry in list(reviews.items()):
                    if entry[0].done():
                        del reviews[key]
                        self._finish_review(entry, running)
                if self.layered and self.control.poll() == "run":
                    self._planning_requests(running)
                if self.route_wait and self.control.poll() == "run" and self.route_wait.retry(running):
                    continue
                if self._watches and self.control.poll() == "run":
                    self._retry_changed(running)
                with self.queue.read():
                    self.capacity_changed.clear()
                    current_plan, report = self._frontier()
                    pruned = self.agents.pruned
                    lean = self.queue.lean_snapshot()
                    window = min(max_window, self.policy.admission(lean) + self.papers.waiting)
                    pending = self.db.pending()
                    held = self.db.conditions()
                    if self.control.poll() != "drain" and self._refresh_conditions(
                        report, held, current_plan
                    ):
                        continue
                    fixed = self.fixed if self.layered else set(self.project.targets)
                    plan = current_plan if self.layered else None
                    frontier = (
                        layered_frontier(
                            self.db,
                            self.project,
                            report,
                            pending,
                            held,
                            fixed,
                            plan=plan,
                            slots=self.policy.lookahead if not self.policy.busy(lean) else 0,
                            active=running,
                        )
                        if self.layered
                        else report["ready"]
                    )
                    revising = {t["id"] for t in frontier if t.get("revising")}
                    busy = (
                        {j["goal"] for j in pending}
                        | running.keys()
                        | deferred.keys()
                        | self.route_wait.keys()
                        | {j["goal"] for j in held if j["goal"] not in revising}
                    )
                    ready = [
                        t
                        for t in frontier
                        if t["action"] in ("split", "prove", "compose", "replan", "revise")
                        and (t["id"] in revising or self.failures.get(t["id"], 0) < self.config["attempts"])
                    ]
                    proposed = proposal_interfaces(self.project, pending, self._proposal_cache)
                    available = self._dispatchable(ready, busy, pending, report, announced, proposed)
                    if self._priority:
                        available = self._prioritize(current_plan, available, running, pending, verifier)
                    waits, early = self._proof_admission(
                        pending,
                        proposed,
                        current_plan,
                        report["ready"],
                        running,
                        deferred,
                        lean,
                        reserved=len(available),
                    )
                jobs = [j for j in pending if builtin_prover(j["agent"], j["goal"], self.config)]
                if len(jobs) != len(pending):
                    # Manual jobs need the project lock. Yield it to their assignee.
                    return report
                if pruned:
                    for key in pruned:
                        deferred.pop(key, None)
                    closed = [
                        j
                        for j in jobs
                        if j["state"] == "assigned" and j["goal"] in pruned and j["goal"] not in running
                    ]
                    if closed:
                        for job in closed:
                            self.db.job(job, "superseded", "已无可推进的调用方，保留草稿")
                        continue
                if inbox and self.db.has_messages(self.control) and self.control.poll() == "run":
                    # Wait for guidance without rebuilding the proof frontier.
                    while not wait([inbox], timeout=0.15).done and self.db.has_messages(self.control):
                        self.control.checkpoint(boundary=True)
                    continue
                if any(f.done() for f in running.values()) or verifier and verifier.done():
                    continue
                if self._check_wait:
                    # Keep their goals busy in the frontier. Only exclude them from
                    # actual publication, not from dependency or ownership checks.
                    # A delivered candidate can still be watched by Doctor even if
                    # its caller is pruned. Keep the deferral until the job leaves.
                    live = {j["id"] for j in pending} | {j["id"] for j in held if j["goal"] not in pruned}
                    self._check_wait = {i: g for i, g in self._check_wait.items() if i in live}
                    jobs = [j for j in jobs if j["id"] not in self._check_wait]
                checks = {t["id"]: t["premises"] for t in report["ready"] if t.get("premises")}
                joint = (
                    list(
                        batches(
                            [j for j in jobs if j["goal"] not in running and j["goal"] not in pruned], plan
                        )
                    )
                    if plan
                    else []
                )
                if joint:
                    packed = {j["id"] for batch in joint for j in batch}
                    jobs = [j for j in jobs if j["id"] not in packed]
                # A delivered candidate is durable before Lean starts. A restart
                # reruns this check without asking the model for a second proof.
                checking = [
                    j
                    for j in jobs
                    if j["goal"] in checks and j["state"] == "delivered" and self.control.poll() != "drain"
                ]
                for job in checking:
                    key = job["goal"]
                    if key not in running and len(set(running.values())) < window:
                        running[key] = pool.submit(self._conditional, job, checks[key])
                # An outgoing prover may have journaled its result but still
                # be winding down. Keep it in the namespace arbitration barrier.
                jobs = [
                    dict(j, state="assigned") if j["goal"] in running else j
                    for j in jobs
                    if j not in checking
                ]
                groups = (
                    proof_groups(ready, self.fixed, plan)
                    if plan and self.branch_context and not self.direct
                    else {}
                )
                advice = {t["id"]: self._hint(t["id"]).get("scheduling") for t in ready}
                priorities = {
                    t["id"]: self.policy.rank(t, groups.get(t["id"]), advice[t["id"]]) for t in ready
                }
                if shared:
                    # These are inputs to the root Managers, even when the
                    # first consumer registered them one level below itself.
                    for key in priorities:
                        if self.project.targets.get(key, {}).get("kind") == "definition":
                            priorities[key] = min(priorities[key], 1)
                if shared and not self.project.targets:
                    available = [] if running else available[:1]
                if self.control.poll() == "drain" or self.db.has_messages(self.control):
                    if not running and not verifier and not reviews and (not pending or self.control.poll() == "drain"):
                        return report
                    available = []
                if self._dispatch_known(available):
                    continue
                if (
                    not running
                    and not pending
                    and not verifier
                    and available
                    and (
                        not self.layered
                        and len(available) == 1
                        and available[0]["id"] == self.project.goal
                        or all(
                            t["id"] in fixed and t["action"] != "replan" and self._plan_id(t) not in announced
                            for t in available
                        )
                    )
                ):
                    # A single routing decision may enqueue arbitrarily many known targets.
                    try:
                        self._direct(report, available)
                    except OutputDeferred as exc:
                        if not self._recover_output([t["id"] for t in available], exc):
                            raise Halt(
                                "paused", "规划回复格式异常，进度已保留。请检查模型设置后继续。"
                            ) from exc
                    continue
                for task in available:
                    key, task_id = task["id"], self._plan_id(task)
                    if task_id not in announced:
                        announced.add(task_id)
                        self.db.event(
                            "task_ready",
                            self.agents.manager + ":" + key,
                            task_id=task_id,
                            goal=key,
                            task="plan",
                            priority=priorities[key],
                            role=self.agents.manager,
                            **({"early_parent": task["early_parent"]} if "early_parent" in task else {}),
                        )
                if not verifier and self.control.poll() != "drain":
                    with self.queue.read():
                        batch, reason = (
                            self._checkpoint(
                                report, held, plan=current_plan, flush=not (jobs or running or available)
                            )
                            if held
                            else ([], "")
                        )
                    # A continuous stream of new checkpoints must not starve older proofs.
                    candidate = self._candidate(jobs)
                    if joint:
                        joint.sort(key=lambda group: min(j["updated"] for j in group))
                    oldest = min((j["updated"] for j in batch + (joint[0] if joint else [])), default=None)
                    if candidate and (
                        candidate["state"] == "applying" or not oldest or candidate["updated"] <= oldest
                    ):
                        verifier = pool.submit(self._integrate_ready, jobs)
                    elif batch and (not joint or any(j["updated"] == oldest for j in batch)):
                        verifier = pool.submit(self._integrate_conditions, batch, reason)
                    elif joint:
                        verifier = pool.submit(self._integrate_batch, joint[0])
                self._dispatch_intervals(dispatch_waits, waits)
                waiting = [
                    j
                    for j in jobs
                    if j["state"] == "assigned"
                    and j["id"] not in waits
                    and j["goal"] not in running
                    and j["goal"] not in deferred
                ]
                if self.policy.serial and verifier:
                    # The next proof inherits only after publication. When a
                    # conflict needs more proposals no verifier is scheduled.
                    waiting = []
                if self.control.poll() == "drain":
                    waiting = []
                for job in waiting:
                    key = job["goal"]
                    job.update(priority=priorities.get(key, 3), scheduling=advice.get(key))
                bundles = self._proof_groups([j for j in waiting if j["goal"] not in early], plan)
                tasks = {j["goal"]: j for j in waiting}
                tasks.update({t["id"]: t for t in available})
                window_wait = False
                for key in sorted(tasks, key=lambda k: (k in early, priorities.get(k, 3))):
                    if len(set(running.values())) >= window:
                        window_wait = window < max_window
                        break
                    if key in running:
                        continue
                    task, priority = tasks[key], priorities.get(key, 3)
                    if key in bundles:
                        group = bundles[key]
                        for j in group:
                            self.db.event(
                                "task_preparing",
                                j["agent"],
                                task_id="prove:" + j["goal"],
                                goal=j["goal"],
                                job=j["id"],
                                task=j["goal"],
                                role="prover",
                                group=group[0]["goal"],
                            )
                        worker = pool.submit(ProofBatch(self, group).run)
                        running.update({j["goal"]: worker for j in group})
                    elif "workspace" in task and "instruction" in task:
                        self.db.event(
                            "task_preparing",
                            task["agent"],
                            task_id="prove:" + key,
                            goal=key,
                            job=task["id"],
                            task=key,
                            role="prover",
                            **({"group": groups[key][0]} if key in groups else {}),
                        )
                        job = dict(task)
                        if plan and self.branch_context:
                            job["family"] = proof_family(plan, key, self.direct)
                        running[key] = pool.submit(self._prove_job, job)
                    else:
                        self.db.event(
                            "task_preparing",
                            self.agents.manager + ":" + key,
                            task_id=self._plan_id(task),
                            goal=key,
                            task="plan",
                            role=self.agents.manager,
                        )
                        running[key] = pool.submit(self._direct, report, [task], key, priority)
                if self.layered and report.get("blocked") and not deferred and not window_wait:
                    self._start_reviews(pool, reviews, seen_reviews, running, verifier, window)
                if not running and not verifier and not reviews:
                    if deferred:
                        goal = next((k for k, v in deferred.items() if isinstance(v, OutputDeferred)), None)
                        if goal is not None:
                            error = deferred.pop(goal)
                            if not self._recover_output([goal], error):
                                deferred[goal] = str(error)
                                session_issue = "模型回复格式异常，检查模型设置后继续。"
                            continue
                        if self.agents.outage == "usage_limit":
                            raise CodexError("模型服务额度受限", "usage_limit")
                        if session_issue:
                            raise Halt("paused", f"{len(deferred)} 项任务等待恢复。{session_issue}")
                        first = next(iter(deferred.values()))
                        raise CodexError(f"模型任务暂挂 {', '.join(deferred)}。可用 resume 续跑。{first}")
                    if self._check_wait:
                        raise Halt("paused", f"核验受阻，已保留 {len(self._check_wait)} 项候选，可继续核验")
                    return dict(report, ready=frontier)
                active = [*running.values(), *(r[0] for r in reviews.values()), *(f for f in (inbox, verifier) if f)]
                # A tool can release a slot long before its worker completes.
                # Sample only the counters while blocked, not the whole plan.
                capacity_wait = (
                    len(early) < EARLY_PROOFS
                    and self.control.poll() == "run"
                    and any(w[3] == "capacity" for w in waits.values())
                )
                while not self.capacity_changed.is_set():
                    if wait(active, timeout=0.5, return_when=FIRST_COMPLETED).done:
                        break
                    if window_wait or capacity_wait:
                        current = self.queue.lean_snapshot()
                        capacity = min(max_window, self.policy.admission(current) + self.papers.waiting)
                        # Memory pressure can lift while long Provers are still
                        # running. Refill ordinary work without waiting for one to exit.
                        if window_wait and capacity > window:
                            break
                        if (
                            capacity_wait
                            and len(set(running.values())) < capacity
                            and self._spare_capacity(current)[0]
                        ):
                            break
        except (BudgetExhausted, Halt, CodexError) as exc:
            # Closing admissions is different from cancelling active Codex
            # calls. Save the other workers' replies for the next admission.
            draining = isinstance(exc, (BudgetExhausted, CodexError)) or self.control.poll() == "drain"
            raise
        finally:
            stop.set()
            if (running or reviews) and not draining:
                self.control.cancel_workers.set()
            self._pool = None
            pool.shutdown(wait=True, cancel_futures=True)
            self.agents.inbox_open = False
            self.control.cancel_workers.clear()
            if verifier and not verifier.cancelled() and sys.exc_info()[0] is None:
                verifier.result()
            if inbox and not inbox.cancelled() and sys.exc_info()[0] is None:
                inbox.result()
            if draining:
                for future in running.values():
                    if not future.cancelled():
                        try:
                            future.result()
                        except (Halt, BudgetExhausted, CodexError, SessionDeferred):
                            pass

    def _judge(self, resource, candidates, selectable):
        """Conflict resolution consumes a Manager turn, never a new model slot."""
        self.control.checkpoint()
        name = resource[1]
        goals = read(self.project.plan)["goals"]
        for choice in candidates:
            choice["statement"] = goals[choice["goal"]]["statement"][:2000]
        goals = [c["goal"] for c in candidates]
        key = "conflict:" + str(self.db.rows("SELECT max(id) AS n FROM events")[0]["n"] + 1)
        with self._task(self.agents.manager, "conflict", key):
            self.db.event("conflict_detected", name=name, reason=f"声明 {name} 冲突", goals=goals)
            result = self.agents.turn(
                self.agents.manager,
                "conflict",
                conflict_request(
                    resource, candidates, selectable, instruction=(self.scope or {}).get("instruction")
                ),
            )
            keep, message = result.get("keep"), message_of(result)
            if keep not in ["", *selectable]:
                raise RunError("裁决必须保留一个可选候选或全部退回")
            return dict(
                name=name,
                keep=keep,
                reason=message,
                goals=goals,
                task_id=key,
                text=f"声明 {name} 的处理结果为" + (f"保留 {keep} 送验" if keep else "全部退回") + "。" + message,
            )

    def _arbitrate(self, jobs):
        collision = conflicts(self.project, jobs)
        if not collision:
            return False
        name, group, reserved = collision
        choices = []
        for job in group:
            result = job["result"]
            choices.append(
                dict(
                    goal=job["goal"],
                    agent=job["agent"],
                    message=result["message"][:1000],
                    header=self.project.targets[job["goal"]]["header"][:2000],
                    modules=[{k: v[:2000] for k, v in m.items()} for m in result["modules"]],
                    parts=[dict(decl=p["decl"], body=p["body"][:2000]) for p in result["parts"]],
                )
            )
        verdict = self._judge(name, choices, [] if reserved else [j["goal"] for j in group])
        retry = [j for j in group if j["goal"] != verdict["keep"]]
        reason = verdict["text"] + " 请读取更新后的工作区，复用已合入的声明或改用无冲突名称，重新证明。"
        # New IDs sort after the winner. No draft is lost or counted as a
        # mathematical failure. Neither a pause nor a restart can undo the vote.
        with task_scope(verdict["task_id"]):
            winner = next((j["id"] for j in group if j["goal"] == verdict["keep"]), 0)
            self.db.assign(
                retry, replace=[(j, reason) for j in retry], decision=dict(verdict, winner_job=winner)
            )
        self.control.checkpoint(boundary=True)
        return True

    def _declaration_conflict(self, goal, target):
        """Only an unassigned, dynamic reservation can be withdrawn."""
        target = dynamic_target(target)
        ws = target["workspace"]
        keys = reservations(target)
        occupants = {
            k: t for k, t in self.project.targets.items() if t["workspace"] == ws and keys & reservations(t)
        }
        existing = keys & source_names(self.project, ws)
        if not occupants and not existing:
            return True
        frozen = set(self.config.get("fixed", ()))
        frozen.update(r["goal"] for r in self.db.rows("SELECT DISTINCT goal FROM jobs"))
        if self.db.rows("SELECT 1 FROM sqlite_master WHERE type='table' AND name='drafts'"):
            frozen.update(r["task"] for r in self.db.rows("SELECT task FROM drafts"))
        plan = read(self.project.plan)["goals"]
        locked = existing or any(
            k in frozen or t.get("refutes") or plan[k].get("proof") for k, t in occupants.items()
        )
        if not locked:
            self.project._validate(goal, target, replacing=occupants)
        contested = existing or set().union(*(keys & reservations(t) for t in occupants.values()))
        choices = [
            dict(goal=k, signatures=[p["header"][:2000] for p in outputs(t)])
            for k, t in [(goal, target), *occupants.items()]
        ]
        verdict = self._judge(sorted(contested)[0], choices, [] if locked else [goal, *occupants])
        if not locked:
            self.project.release_reservations({k: t for k, t in occupants.items() if k != verdict["keep"]})
        self.db.event(
            "conflict_resolved",
            self.agents.manager,
            actor=self.agents.manager,
            actor_type="llm",
            role=self.agents.manager,
            **verdict,
        )
        return verdict["keep"] == goal

    def _recover_submission(self, job):
        # A process may have died after the Lean commit but before its SQL
        # acknowledgement. The proof is never resubmitted just to recover it.
        if job["state"] != "applying":
            return False
        key = job["goal"]
        claim = self.project.show(key)["goals"][key]
        if claim["state"] in ("done", "review") and claim.get("proof") == f"{job['workspace']}#{key}":
            # The workspace transaction may have committed just before the
            # acknowledgement. Link to the original call, never submit twice.
            rows = self.db.rows(
                """SELECT kind,data FROM events
                                    WHERE kind IN ('integration_started','integrated','integration_failed')
                                      AND json_extract(data,'$.job_id')=? ORDER BY id DESC LIMIT 1""",
                (job["id"],),
            )
            if rows and rows[0]["kind"] == "integration_started":
                self.db.event("integrated", "system:runtime", recovered=True, **json.loads(rows[0]["data"]))
            status = "accepted" if claim["state"] == "done" else "awaiting_review"
            self.db.job(job, status, "从已完成的 Lean 交接恢复", **acceptance_fields(self.project, key))
            return True
        return False

    def _watched_candidate(self, job):
        """A Doctor block can hide a caller without revoking its direct premises."""
        key, result = job["goal"], job["result"]
        if (
            not self._watches
            or not result.get("proof", "").strip()
            or not result.get("base")
            or result.get("premises")
            or not self._plain(result)
            or key not in self.project.targets
            or self.project.targets[key].get("refutes")
        ):
            return False
        plan = Plan.load(self.project.plan)
        if (
            plan.validation != "lean"
            or plan.states.get(key) not in ("split", "prove", "compose")
            or key in plan.detached
            or key in plan.retired
            or plan.items[key].get("proof")
        ):
            return False
        scope = {k for k, _, _ in plan.walk(self.project.goal)}
        for parent, entry in list(self._watches.items()):
            watch = entry["watch"]
            if (
                parent in scope
                and parent not in plan.retired
                and key in watch["pending"]
                and plan.items[parent].get("blocked")
                and key in plan.premises(parent)
                and watch["block"] == self._signature(plan.items[parent])
            ):
                with self.db.connect() as db:
                    if not self._unchanged(db, [job]):
                        return False
                return result["base"] == self.project.base(key)
        return False

    def _submit(self, job, report, *, isolated=False, local=False):
        key = job["goal"]
        if self._recover_submission(job):
            return
        if job["state"] == "applying" and job["result"].get("condition_key"):
            if not job["result"].get("premises"):
                self.db.job(job, "delivered", "前提记录缺失，重新检查原候选")
                return
            self.db.job(
                job, "conditional", "恢复待核验批次", premises=job["result"]["premises"],
                **acceptance_fields(self.project, key),
            )
            return
        ready = any(
            r["id"] == key and r["action"] in ("prove", "compose") and not r.get("premises")
            for r in report["ready"]
        )
        if not ready and not self._watched_candidate(job):
            self.db.job(job, "superseded", _OUTSIDE_FRONTIER)
            return
        result = job["result"]
        self.db.job(job, "applying", **({} if ready else {"watched": True}))
        try:
            if not result["proof"].strip():
                raise ProofError(result["message"])
            with self._session(job["agent"], job) as session:
                session._submission = result
                if self.queue.writer == threading.get_ident():
                    session._submitter = partial(self.project.staged_submit, self.queue)
                params = {"base": result["base"]} if result.get("base") else {}
                if result.get("premises"):
                    # The child files now exist. Re-elaborate the exact saved
                    # body against the current imports under the writer lock.
                    params = dict(proof=result["proof"], parts=[], base=self.project.base(key))
                elif result.get("revision") is not None:
                    params["revision"] = result["revision"]
                else:
                    params.update(proof=result["proof"], parts=result.get("parts", []))
                report = session.call("proof.submit", **params)
        except StaleCandidate as exc:
            if local:
                self.db.job(job, "superseded", str(exc))
                raise Halt("paused", "候选已变化，请重新检查") from exc
            self.db.assign([job], replace=[(job, str(exc))])
            self.control.checkpoint(boundary=True)
            return
        except CallerError as exc:
            self.db.job(job, "delivered", "下游调用失败，已保留候选")
            self._caller_blocked(exc)
        except (DependencyError, VerificationLimit) as exc:
            self.db.job(job, "delivered", str(exc))
            if isinstance(exc, VerificationLimit):
                raise CheckDeferred([job], exc) from exc
            raise Halt("blocked", str(exc)) from exc
        except (ProofError, RunError) as exc:
            if local:
                self.db.job(job, "rejected", str(exc)[-4500:])
                raise Halt("paused", "候选未通过核验，已保留诊断") from exc
            self._reject(job, exc)
            return
        self.db.frontier(report)
        review = any(t["id"] == key and t["action"] == "review" for t in report["ready"])
        self.db.job(
            job, "awaiting_review" if review else "accepted", result["message"],
            **acceptance_fields(self.project, key),
        )
        if not isolated and self._limits.get(job["workspace"]) == 1:
            self._limits[job["workspace"]] = 2

    def _reject(self, job, reason, *, conditions=(), **timing):
        self.control.checkpoint()
        key = job["goal"]
        uncovered = reason.inputs if isinstance(reason, UnusedInputs) else ()
        reason = str(reason)[-4500:]
        if conditions and Session.deferred_drafts(self.db, [dict(id=key, premises=conditions)]):
            self.db.job(job, "rejected", reason, **timing)
            return
        backup = job["result"].get("alternative")
        if (
            backup
            and self._plain(job["result"])
            and backup["base"] == self.project.base(key)
            and job["result"].get("premises", []) == self.project.premises(key)
        ):
            candidate = dict(
                backup,
                parts=[],
                modules=[],
                reuse=[],
                revision=None,
                premises=job["result"].get("premises", []),
            )
            self.db.job(
                job,
                "delivered",
                backup["message"],
                candidate,
                proposed_by=backup["proposed_by"],
                previous_error=reason,
                **timing,
            )
            return
        count = self.failures.get(key, 0) + 1
        if self.db.rows(
            """SELECT 1 FROM events WHERE kind='doctor_applied'
                           AND json_extract(data,'$.job')=? LIMIT 1""",
            (job["id"],),
        ):
            count = self.config["attempts"]
        if key in self.given:
            self.db.job(job, "rejected", reason, **timing)
            raise Halt("blocked", "题面定义未通过核验 " + key + " " + reason)
        if key == self.trial and self.strategy == "auto" and key not in self.individual:
            self.release_batch([dict(job, proof_mode="solo")], reason, reason="direct_trial")
            return
        if (
            self.strategy == "auto"
            and self.layered
            and key in self.fixed
            and key not in self.individual
            and (count >= self.config["attempts"] or not job["result"]["proof"].strip())
        ):
            # A split can leave just one hard claim. Give its Manager one
            # opportunity to change the instructions without altering the target.
            self.release_batch([job], reason, reason="verification")
            self.failures.pop(key, None)
            return
        # Sending the same list straight back to a Prover encourages filler
        # references. Only a Manager may decide whether to change the route.
        review = []
        if uncovered and self.layered and key not in self.fixed:
            review = uncovered
        elif (
            "未实际引用" in reason
            and job["result"]["proof"].strip()
            and self.layered
            and key not in self.fixed
            and not self.project.targets[key].get("refutes")
            and (not conditions or flash.selected(self.db.home, role_models.selected(self.config, "prover")))
        ):
            if conditions:
                missing = flash.unused_condition(reason, conditions, self.project.targets)
                if missing:
                    review = [missing]
            else:
                children = self.project.load_plan().items[key].get("children", ())
                review = flash.discarded_inputs(reason, key, children, self.project.targets)
        if review:
            reason = (
                f"证明未实际使用 {'、'.join(review)}。请复核依赖是否必要，调整路线或说明具体用法。\n"
                + reason[-4000:]
            )
        elif conditions:
            reason = reason[-4500:]
        retry = not review and count < self.config["attempts"] and bool(job["result"]["proof"].strip())
        solo = self.strategy == "solo" and key == self.trial
        category = job["result"].get("outcome")
        notify = (
            not retry
            and not solo
            and self.layered
            and key not in self.fixed
            and not (self.project.targets[key].get("refutes") and category == "interface")
        )
        outcome = job["result"].get("outcome", "failed")
        result = job["result"]
        diagnostic = next(lean_errors(reason), None)
        if (
            outcome == "failed" and result.get("proof", "").strip() and not review
            and diagnostic and not heartbeat_limit(diagnostic[2])
            and (result.get("progress") or {}).get("obstacle") != "engineering"
            and not re.search(r"timeout|out of memory|unknown module|object file .* does not exist",
                              diagnostic[2], re.I)
        ):
            timing.update(progress_fields(self.project, key))
            timing["checked_candidate"] = self._signature([
                key, result.get("base"), result["proof"], result.get("parts"),
                result.get("modules"), result.get("reuse"), conditions,
            ])
        if notify:
            fields = {"unused": review} if review else {}
            if category in ("lemma", "premise", "definition", "statement", "commission"):
                fields["category"] = category
            # Drain may prevent another assignment, never the receipt for this rejection.
            with self.db.connect(write=True) as db:
                self.db._set_job(db, job, "rejected", reason, None, outcome=outcome, **timing)
                record(db, "issue_opened", goal=key, source=key, detail=reason, **fields)
        else:
            self.db.job(job, "rejected", reason, outcome=outcome, **timing)
        self.failures[key] = count
        if self.control.poll() == "drain":
            return
        if retry:
            self.db.assign([job])
        else:
            self.failures[key] = self.config["attempts"]
            if solo:
                raise Halt("blocked", "单智能体直证未通过。" + reason)

    def _direct_candidate(self, job, proof, text, proposer):
        # A Manager can propose the body, but only the assigned Prover may save
        # its exact revision. The regular verifier consumes the delivered job.
        key, agent = job["goal"], job["agent"]
        with task_scope("prove:" + key), self._session(agent, job) as prover:
            body = original_layout(self.config.get("request"), self.project.targets[key], _direct_body(proof))
            draft = prover.call("proof.edit", revision=0, proof=body)
            self.db.event(
                "direct_candidate",
                proposer,
                goal=key,
                job=job["id"],
                actor=proposer,
                actor_type="llm",
                role="manager",
                submitter=agent,
                source="declare_proof",
                revision=draft["revision"],
            )
            self.db.job(
                job,
                "delivered",
                text,
                dict(
                    message=text,
                    proof=draft["proof"],
                    revision=draft["revision"],
                    base=draft["base"],
                    parts=[],
                    premises=[],
                    modules=[],
                    reuse=[],
                ),
                proposed_by=proposer,
                source="declare_proof",
            )

    def _act(self, action, text, contexts, session, *, compact=False):
        if not isinstance(action, dict):
            raise RunError("需要结构化 action")
        kind, goal = action.get("kind"), action.get("goal")
        if kind == "route":
            if goal not in contexts or not contexts[goal].get("manager"):
                raise RunError("只能在本层调整当前任务")

            def signature(item):
                decl, header = item["decl"].strip(), item["header"].strip()
                if not decl and not header:
                    return {}
                if not decl or not header:
                    raise RunError("请同时给出全限定声明名和声明头")
                return dict(
                    target=dict(
                        workspace=action["workspace"],
                        decl=decl,
                        header=header,
                        file=_block_file(self.project, action, decl),
                    )
                )

            new = [
                dict(
                    id=c["id"],
                    statement=c["statement"],
                    kind=c["kind"],
                    source=c["source"],
                    uses=c.get("uses", []),
                    **signature(c),
                )
                for c in action["children"]
            ]
            if any("target" not in child for child in new):
                raise RunError("本层应同时给出每个新子目标的声明。类型还缺定义时先单独安排定义")
            # Only newly invented auxiliary claims. Do not rewrite a user
            # goal, a given definition, a retained edge, or a prior receipt.
            from .stagnation import constant_truth

            for child in new:
                if child["kind"] == "claim" and constant_truth(child["target"]["header"]):
                    raise RunError(
                        f"新辅助声明 {child['target']['decl']} 的结果仅为 True，不能为调用方提供新条件。"
                        "该方案未登记。请核对实际需要的结论和参数，给出完整类型，或省去该辅助项。"
                    )
            children = new + action["reuse"]
            target = signature(action)
            if (
                not target
                and not contexts[goal].get("target")
                and not any(c["kind"] == "definition" for c in new)
            ):
                definitions = [
                    ref
                    for ref in action["reuse"]
                    if self.project.targets.get(ref, {}).get("kind") == "definition"
                ]
                if not definitions:
                    raise RunError("没有待准备的定义时，请同时确定本层声明")
                states = self.project.load_plan().states
                if all(states.get(ref) == "done" for ref in definitions):
                    raise RunError(
                        "复用的定义已核验，不能重复提交空声明。请给出本层定理的 decl、header 与 instruction。"
                        "若目标要求实现满足特定条件的定义，请证明该实现满足题面的条件。"
                    )
            # The reusable list is bounded. Always check actual reservations, even
            # after a previous refresh and even when the owner fell off that list.
            ctx = contexts[goal]
            wanted = {key: c["id"] for c in new for key in reservations(c["target"])}
            known = {t["id"] for t in ctx["manager"].get("reusable", ())}
            matches = {
                k: wanted[key]
                for k, v in self.project.targets.items()
                if v["workspace"] == action["workspace"] and k != goal
                for key in reservations(v)
                if key in wanted
            }
            if matches or any(c["kind"] == "definition" for c in new):
                unseen = {
                    k
                    for k, v in self.project.targets.items()
                    if k != goal and k not in known and v.get("kind") == "definition"
                }
                # A sibling may have reserved the same definition while
                # Flash was planning. Offer its newly visible interface
                # once, never write or merge on the Manager's behalf.
                if unseen and (not matches or compact and matches.keys() <= unseen):
                    current = session.call("task.context", task=goal)["manager"]
                    fresh = [t for t in current["reusable"] if t["id"] in unseen]
                    if fresh and matches.keys() <= {t["id"] for t in fresh}:
                        ctx["manager"] = current
                        fresh.sort(key=lambda t: t["id"] not in matches)
                        self.db.event(
                            "interfaces_refreshed",
                            session.actor.name,
                            goal=goal,
                            children=[t["id"] for t in fresh],
                            role="manager",
                            actor=session.actor.name,
                            actor_type="llm",
                        )
                        return dict(
                            message="其他分支刚发布定义，请检查接口。能共享的用 reuse 引用，"
                            "确需独立定义时可再次提交原方案。尚未写入你的方案。",
                            definitions=[
                                dict(t, header=self.project.targets[t["id"]]["header"]) for t in fresh[:10]
                            ],
                        )
                if matches:
                    visible = self.project.show()["goals"]
                    for owner, child in matches.items():
                        if owner in visible:
                            raise RouteConflict(child, owner, self.project.targets[owner]["decl"])
            route = session._model_call(
                "plan.route",
                task=goal,
                via=action["via"],
                children=children,
                steps=action["steps"],
                reason=action["reason"],
                **target,
            )
            handoffs = action["children"]
            if (
                compact
                and target
                and action["instruction"].strip()
                and not handoffs
                and action["reuse"]
                and not ctx.get("target")
                and not ctx["manager"].get("issues")
            ):
                handoffs = [dict(id=goal, hint=action["instruction"])]
            self._remember_hints(
                session.actor.name,
                goal,
                handoffs,
                removed=[goal, *route.get("detached", ()), *route["restored"]],
            )
            for key in (goal, *route["restored"]):
                self.failures.pop(key, None)
            current = self.project.next(early=True)["ready"]
            task = next((t for t in current if t["id"] == goal), None)
            if goal in self.project.targets and task and task["action"] in ("prove", "compose"):
                instruction = action["instruction"].strip()
                if not instruction:
                    if not task.get("premises"):
                        return  # No explicit dispatch for a closed interface.
                    instruction = action["via"]  # Keep ordinary parallel conditional work.
                if self._awaiting_imports(task) or goal in Session.deferred_drafts(self.db, [task]):
                    if self._defer_composition(goal, "路线已登记，保留现稿，等待前提正式通过后合成"):
                        last = self.db.rows("SELECT max(id) AS n FROM jobs WHERE goal=?", (goal,))[0]["n"]
                        handoff = dict(after_job=last, route=self._signature(self.project.load_plan().goals[goal]))
                        self._remember_hints(session.actor.name, goal, [
                            dict(id=goal, hint=instruction, deferred_route=handoff)
                        ])
                    return
                job = dict(
                    agent="prover:" + goal,
                    goal=goal,
                    workspace=self.project.targets[goal]["workspace"],
                    instruction=instruction,
                )
                try:
                    (assigned,) = session._assign_batch([job])
                except DispatchWait as exc:
                    # The route is already durable. Acknowledge its own issue,
                    # leaving competing work and any newer reports untouched.
                    self.db.event("dispatch_wait", session.actor.name, goal=goal, detail=str(exc),
                                  committed=True, wake="resource_released")
                    return
                self.db.event("route_dispatched", session.actor.name, goal=goal, job=assigned["id"])
        elif kind == "dispatch":
            jobs = assignments(action.get("jobs"), contexts, self.agents.workers)
            updates = self._hint_update(goal, action["jobs"], [j["goal"] for j in jobs])
            session._assign_batch(jobs, hints=updates)
            if updates:
                self._update_hints(updates)
            for job in jobs:
                self.failures.pop(job["goal"], None)
        elif kind in ("declare", "declare_proof", "declare_bundle", "split", "replan"):
            if not isinstance(goal, str) or goal not in contexts:
                raise RunError("只可修改本次已选的可领取目标")
            direct = kind == "declare_proof"
            if direct:
                current = session.call("task.context", task=goal)
                if (
                    goal in self.fixed
                    or session.actor.role != "manager"
                    or direct_goal(contexts, self.project.goal, self.scope) != goal
                    or direct_goal({goal: current}, self.project.goal, self.scope) != goal
                ):
                    raise RunError("仅可为单个尚未拆分、无争议的新命题同时提出声明和证明")
                validate("task.assign", dict(agent="prover:" + goal, instruction=action["instruction"]))
                validate("proof.edit", dict(proof=action["proof"]))
                reject_commands(action["proof"], body=True)
                if not action["proof"].strip():
                    raise RunError("请提供完整的候选证明")
                kind = "declare"
            if kind in ("declare", "declare_bundle"):
                if contexts[goal].get("target"):
                    raise RunError("已有固定声明，不允许改写")
                target = {k: action[k] for k in ("workspace", "decl", "header")}
                if kind == "declare":
                    target["file"] = _block_file(self.project, action, target["decl"])
                    modules = {
                        module_name(t["file"])
                        for t in contexts[goal]["task"].get("inputs", [])
                        if t.get("file")
                    }
                    missing = sorted(modules - module_imports(target["header"]))
                    target["header"] = "".join(f"import {m}\n" for m in missing) + target["header"]
                else:
                    target["file"] = action["file"]
                if kind == "declare_bundle":
                    if not action["modules"]:
                        raise RunError("多文件候选需要至少一个辅助模块")
                    target["modules"] = action["modules"]
                if direct:
                    if reservations(dynamic_target(target)) & source_names(self.project, target["workspace"]):
                        raise RunError("声明与已有名称或文件冲突，请复用或改名")
                elif not self._declaration_conflict(goal, target):
                    return None
                if (
                    compact
                    and action["kind"] == "declare"
                    and contexts[goal].get("manager")
                    and direct_goal(contexts, goal, None) == goal
                ):
                    inputs = list(action.get("reuse", ()))
                    inputs += [
                        k
                        for k in flash.definition_inputs(action, contexts[goal], self.project.targets)
                        if k not in inputs
                    ]
                    if inputs:
                        via = action["instruction"].strip() or text
                        route = dict(
                            action, kind="route", children=[], reuse=inputs, via=via, steps=[via], reason=""
                        )
                        return self._act(route, text, contexts, session, compact=True)
                session._model_call("proof.declare", task=goal, **target)
            else:
                children = [{k: v for k, v in c.items() if v} for c in action["children"]]
                children += action["reuse"]
                task = contexts[goal]["task"]
                if kind == "replan":
                    session._model_call("plan.replan", task=goal, via=action["via"], children=children)
                    self.failures.pop(goal, None)
                    return
                session._model_call(
                    "plan.split",
                    task=goal,
                    via=action["via"],
                    children=children,
                    extend=bool(task.get("children")),
                )
            self.db.event(
                kind,
                session.actor.name,
                goal=goal,
                text=text,
                role=self.agents.manager,
                actor=session.actor.name,
                actor_type="llm",
            )
            instruction = action.get("instruction", "")
            if kind != "split" and instruction.strip():
                try:
                    (job,) = session._assign_batch(
                        [
                            dict(
                                agent="prover:" + goal,
                                goal=goal,
                                workspace=target["workspace"],
                                instruction=instruction,
                            )
                        ]
                    )
                    if direct:
                        self._direct_candidate(job, action["proof"], text, session.actor.name)
                except DispatchWait as exc:
                    if not self._defer_composition(goal, str(exc)):
                        self.db.event("dispatch_wait", session.actor.name, goal=goal,
                                      detail=str(exc), committed=True, wake="resource_released")
                except RunError as exc:
                    # The signature has already been committed. Refresh before
                    # asking for a different routing decision.
                    self.db.event(
                        "invalid_action", session.actor.name, reason=str(exc), role=self.agents.manager
                    )
        elif kind == "decision":
            # A pending decision belongs to its author. Pilot can explain the
            # question but a user's approval cannot be delegated to the LLM.
            number = self.db.decide(text, agent=session.actor.name)
            raise Halt("waiting", f"D-{number:03d} {text}")
        elif kind == "blocked":
            if session.actor.name.startswith(("director:", "manager:")):
                session.call("task.block", task=next(iter(contexts)), reason=text)
                return
            raise Halt("blocked", text)
        elif kind == "pause":
            raise RunError("规划不能暂停项目。请提交实际检索或规划操作，结果会在下一轮返回。")
        elif kind != "reply":
            args = {k: v for k, v in action.items() if k != "kind"}
            if kind == "lean.goals" and args["line"] == args["column"] == 0:
                del args["line"], args["column"]
            result = session._model_call(kind, **args)
            if kind == "lean.search":
                result = model_view.search_view(result)
            if (
                kind == "task.context"
                and result.get("delta")
                and not (result.get("interfaces") or result.get("removed"))
            ):
                result["message"] = "接口未变。请继续本层工作，无需轮询。提交路线时系统会复查并发发布的定义。"
            if kind not in ("plan.bind", "task.block", "task.resume", "task.refute"):
                return bounded_result(kind, result)
        return None

    def _issue_context(self, session, goal):
        """Keep the interface and observed error position with the action that handled it."""
        target = self.project.targets.get(goal)
        if not target:
            return {}
        header = target["header"]
        info = dict(
            interface=self._signature([target["decl"], header]), imports=sorted(module_imports(header))
        )
        from .blocked import _boundary

        base = self.project.base(goal)
        boundary = _boundary(self.db)

        def current(incident):
            # A premise header can change before its first .lean file exists.
            ids = self.project.premises(goal)
            if ids:
                text = self.project.provisional(goal, ids, "skip")
                actual = text.partition(":= by\n")[0] + ":= by\n"
            else:
                actual = header.rstrip() + "\n"
            return (
                incident if incident.get("interface") == hashlib.sha256(actual.encode()).hexdigest() else info
            )

        # An unsaved probe must not overwrite the last checked proof draft.
        last = self.db.rows(
            """SELECT json_extract(result,'$.base') AS base,
            json_extract(result,'$.outcome') AS outcome,
            json_extract(result,'$.incident') AS incident FROM jobs
            WHERE goal=? AND state='rejected' AND (?=0 OR id IN (
                SELECT json_extract(data,'$.job') FROM events WHERE id>? AND kind='assigned'
                AND json_extract(data,'$.goal')=?)) ORDER BY id DESC LIMIT 1""",
            (goal, boundary, boundary, goal),
        )
        if last and last[0]["base"] == base and last[0]["incident"]:
            return current(json.loads(last[0]["incident"]))
        draft = session._saved(goal)
        if not draft.get("diagnostics") or draft.get("base") != base:
            return info
        check = json.loads(draft["diagnostics"])
        if (check.get("task"), check.get("revision"), check.get("base")) != (
            goal,
            draft["revision"],
            draft["base"],
        ):
            return info
        if check.get("input_hash"):
            ids = self.project.premises(goal)
            try:
                text = (
                    self.project.provisional(goal, ids, draft["proof"])
                    if ids
                    else self.project.draft_text(goal, draft["proof"], draft["parts"])
                )
            except (ProofError, ValueError):
                return info
            if hashlib.sha256(text.encode()).hexdigest() != check["input_hash"]:
                return info
            info.update({k: check[k] for k in ("input_hash", "error_region") if k in check})
            if (
                last
                and last[0]["base"] == base
                and last[0]["outcome"] == "stalled"
                and session.actor.name == "manager:" + goal
                and check.get("ok") is False
            ):
                info["draft_review"] = model_view.draft_review(draft, check)
        if check.get("interface_error"):
            return {**info, **current(check["interface_error"])}
        first = min(
            (d for d in check.get("diagnostics", ()) if d.get("severity") == "error"),
            key=lambda d: (d["line"], d.get("column", 0)),
            default=None,
        )
        if first:
            info["first_error"] = [first["line"], first.get("column")]
        return info

    def _diagnosis_version(self, goal, plan, *, blocked=False, base=None, reports=(), receipt=0):
        sources = {r.public["source"] for r in reports}
        if (
            goal not in plan.goals
            or goal in plan.detached
            or goal in plan.retired
            or plan.states[goal] == "done"
            or bool(plan.items[goal].get("blocked")) != blocked
            or any(
                j["goal"] == goal or j["goal"] in sources
                for j in self.db.pending() + ([] if blocked or reports else self.db.conditions())
            )
        ):
            return None
        if base is None:
            base = self.project.base(goal) if goal in self.project.targets else plan.items[goal]
        # Receipt identities and unabridged reasons guard pending advice only.
        # They must never buy another review of an already diagnosed interface.
        if reports:
            if (
                goal in self.fixed
                or goal in self.given
                or sources.intersection(self.fixed)
                or sources.intersection(self.given)
                or not sources.issubset(plan.premises(goal))
                or any(
                    plan.items[r.public["source"]].get("blocked") != r.reason
                    or plan.states[r.public["source"]] != "blocked" for r in reports
                )
            ):
                return None
            base = [base, reports]
        if blocked:
            from .blocked import _boundary
            from .idle_retry import review_scope

            scope = review_scope(self.project, plan, goal, receipt, _boundary(self.db))
            if not scope:
                return None
        if blocked or reports:
            # An answered user message can change intent without changing the plan.
            messages = self.db.rows("SELECT coalesce(max(id),0) AS n FROM messages")[0]["n"]
            base = [base, scope.version, messages] if blocked else [base, messages]
        return self._signature(
            [
                base,
                [
                    (k, plan.states[k], self.project.targets.get(k, {}).get("header"))
                    for k in plan.premises(goal)
                ],
            ]
        )

    def _diagnose(
        self, goal, reason, *, forced=False, incident=None, planning=(), missing=(), blocked=False, reports=(),
        research=False, guard=None, receipt=0, spare=False,
    ):
        """Give one independent review to a stalled interface, outside the writer gate."""
        if not self.layered or goal in self.given:
            return None
        with self.queue.read():
            plan = Plan.load(self.project.plan)
            target = self.project.targets.get(goal, {})
            if guard:
                from .blocked import _boundary
                from .idle_retry import review_scope

                receipt = guard.receipt
                if guard != review_scope(self.project, plan, goal, receipt, _boundary(self.db), reports):
                    return None
            caller = bool(reports) and not blocked
            idle = blocked or caller
            if not (self.policy.auto or target.get("refutes") or (idle and not self.policy.serial)
                    or ("strategy" not in self.config and not self.policy.serial and not forced)):
                return None
            base = self.project.base(goal) if target and goal in plan.goals else None
            current = self._diagnosis_version(
                goal, plan, blocked=blocked, base=base, reports=reports, receipt=receipt
            )
            if current is None:
                return None
            frozen = goal in self.fixed or target.get("refutes")
            from .blocked import _boundary, review_fingerprint

            boundary = _boundary(self.db)
            attempted = self.project.attempted_base(goal) if blocked and target else base
            history = self.db.rows(
                """SELECT id,detail,json_extract(result,'$.outcome') AS outcome,
                    json_extract(result,'$.revision') AS revision FROM jobs WHERE goal=?
                    AND state='rejected' AND id > coalesce((SELECT max(id) FROM jobs WHERE goal=?
                    AND state IN ('accepted','conditional','invalidated')),0)
                    AND (json_extract(result,'$.base') IS NULL OR json_extract(result,'$.base') IN (?,?))
                    AND (?=0 OR id IN (SELECT json_extract(data,'$.job') FROM events
                        WHERE id>? AND kind='assigned' AND json_extract(data,'$.goal')=?))
                    ORDER BY id DESC LIMIT ?""",
                (goal, goal, base, attempted, boundary, boundary, goal, max(2, self.config["attempts"])),
            )
            if not forced and len(history) < max(2, self.policy.review_limit(self.config["attempts"])):
                return None
            dependencies = {k: plan.states[k] for k in plan.premises(goal)}
            # Textual changes to the Manager's explanation do not buy more attempts.
            fingerprint = review_fingerprint(self.project, plan, goal)
            if caller and reports[0].public.get("pending_check"):
                # This evaluation has no authority to replay old candidate text.
                history = []
                fingerprint = self._pair_fingerprint(plan, goal, reports)
            if incident and incident.get("location"):
                fingerprint = self._signature([fingerprint, incident["interface"]])
            if planning:
                # A different tool/resource must not replay a stale Doctor decision.
                fingerprint = self._signature(
                    [fingerprint, [(e["action"], e["resource"], e.get("owner")) for e in planning]]
                )
            available = ["stop"]
            ready = next((r for r in self.project.next(early=True)["ready"] if r["id"] == goal), {})
            broken_header = history and history[0]["outcome"] == "interface"
            if not caller and target and ready.get("action") in ("prove", "compose") and not broken_header:
                available.append("retry_prover")
                if ready.get("premises") and not frozen:
                    available.append("defer")
            if blocked and target and not frozen and dependencies:
                from .blocked import pending_premise

                if pending_premise(plan, goal, {j["goal"] for j in self.db.conditions()}):
                    available.append("defer")
            # A negation freezes the conclusion, not its proof tree. A
            # malformed frozen declaration still needs its caller's review.
            if goal not in self.fixed and (not frozen or not broken_header):
                available.append("replan")
            if (
                not frozen
                and not idle
                and (missing or self.paper.is_file() or (self.db.path / "references.sqlite3").is_file())
            ):
                available.append("acquire")
            from .idle_retry import lineage

            origin = lineage(self.project, plan, goal) if idle or history else {}
            if research:
                if not blocked or frozen or not origin or not (origin["callers"] or origin["citations"] or history):
                    return None
                # Neither a new pause, a different explanation nor a new receipt
                # is another opportunity to audit the same interface.
                fingerprint = self._signature([fingerprint, "interface", origin])
                available = ["stop", "audit_interface"]
                if origin["citations"] and self.paper.is_file() and not self.paper.is_symlink():
                    available.append("review_source")
                if (plan.parents[goal] and not target.get("modules")
                        and all(state == "done" for state in dependencies.values())
                        and plan.items[goal].get("kind") not in ("group", "definition")):
                    available.append("consider_refutation")
            # Only a previous idle stop without child evidence can be supplemented.
            if idle and self._reviewed(goal, fingerprint, boundary, blocked and bool(reports) and not research):
                return None
            evidence = dict(
                allowed=available,
                error=reason[-1800:],
                incident=incident or {},
                planning=planning,
                in_scope=True,
                refutes=target.get("refutes"),
                statement=plan.items[goal]["statement"][:1200],
                dependencies=dependencies,
                previous=[dict(r, detail=(r["detail"] or "")[-1100:]) for r in history[:4]],
                route=plan.items[goal].get("via", "")[:800],
                header=target.get("header", "")[:2200],
            )
            if target.get("refutes"):
                from .refutation_notice import for_review

                objection = for_review(self.db, self.project, plan, goal, self.config.get("revision", 1))
                if objection:
                    evidence["objection"] = objection
            if reports:
                evidence["blocked_dependencies"] = [r.public for r in reports]
            if origin:
                evidence["lineage"] = origin
            if blocked and not reports and not research:
                from .scope import managed_scopes

                manager = managed_scopes(plan, self.project.goal).get(goal)
                if manager and not manager["parents"]:
                    evidence["no_parent_manager"] = True
            if reports or research or (blocked and dependencies):
                keys = [r.public["source"] for r in reports] or list(dependencies)
                # Supply actual local signatures, not proof bodies or old model
                # reports. The wire budget still bounds this read-only packet.
                evidence["interfaces"] = {
                    k: self.project.targets[k]["header"] for k in keys
                    if k in self.project.targets and self.project.targets[k].get("header")
                }
            if missing:
                evidence["missing_references"] = missing
            from .doctor import review_context

            facts = review_context(
                goal, dict(evidence, previous=[dict(history[0])] if history else []),
                caller=caller, targets=self.project.targets, revision=self.config.get("revision", 1),
            )
            if facts:
                evidence["review"] = facts
        decision, text = self._doctor_advice(goal, evidence, fingerprint, current, spare=spare)
        return decision, text, current, fingerprint

    def _reviewed(self, goal, fingerprint, boundary, supplement=False):
        return bool(self.db.rows(
            """SELECT 1 FROM events WHERE id>? AND kind='doctor_applied'
                AND agent=? AND json_extract(data,'$.fingerprint')=?
                AND NOT (? AND json_extract(data,'$.idle') IS 1
                    AND json_extract(data,'$.decision') IS 'stop'
                    AND json_extract(data,'$.goal') IS ?
                    AND json_extract(data,'$.watch') IS NULL
                    AND json_extract(data,'$.dependency_review') IS NULL) LIMIT 1""",
            (boundary, "doctor:" + goal, fingerprint, supplement, goal),
        ))

    def _doctor_advice(self, goal, evidence, fingerprint, current, *, spare=False):
        from .blocked import _boundary

        available, reason = evidence["allowed"], evidence["error"]
        name = "doctor:" + goal
        previous = self.db.rows(
            """SELECT kind,data FROM events
            WHERE id>? AND kind IN ('doctor_decision','doctor_applied') AND agent=?
            AND json_extract(data,'$.fingerprint')=? ORDER BY id DESC LIMIT 1""",
            (_boundary(self.db), name, fingerprint),
        )
        if previous:
            saved = json.loads(previous[0]["data"])
            if previous[0]["kind"] == "doctor_applied":
                if not evidence.get("blocked_dependencies"):
                    return "stop", "相同接口已诊断，仍未解决。" + reason[:700]
            # A pause or Owner message can interrupt before the writer runs.
            elif saved.get("version") == current and saved.get("decision") in available:
                return saved["decision"], saved["detail"]
        self.control.checkpoint(boundary=True)
        fields = dict(
            goal=goal,
            role="doctor",
            actor=name,
            actor_type="llm",
            task_id="diagnose:" + goal,
            fingerprint=fingerprint,
        )
        with self._task(name, "diagnose", fields["task_id"], goal):
            self.db.event(
                "doctor_requested",
                name,
                **fields,
                attempts=len(evidence["previous"]),
                allowed=available,
                **({"review": evidence["review"]} if evidence.get("review") else {}),
                **evidence.get("incident", {}),
            )
            try:
                if spare:
                    response = self.agents.diagnose(goal, evidence, spare=True)
                else:
                    response = self.agents.diagnose(goal, evidence)
            except SessionDeferred as exc:
                if not spare:
                    raise
                raise BranchClosed(goal) from exc
            decision = response.get("decision") if isinstance(response, dict) else None
            text = response.get("message") if isinstance(response, dict) else None
            if decision not in available or not isinstance(text, str) or not text.strip():
                fields["invalid"] = True
                decision, text = "stop", "诊断结果无效，保留原失败记录。" + reason
            text = text.strip()[:1200]
            self.db.event("doctor_decision", name, **fields, decision=decision, detail=text, version=current)
        return decision, text

    def _rescue(self, session, key, context, reason, *, forced=False):
        """Apply advice only through the normal scheduling and role checks."""
        issues = (context.get("manager") or {}).get("issues", [])
        incident = issues[-1].get("incident") if issues else self._issue_context(session, key)
        papers = context.get("missing_papers", [])
        intent = self._brief_cursor
        result = self._diagnose(
            key,
            reason,
            forced=forced,
            incident=incident,
            planning=context.get("planning", ()),
            missing=papers or context.get("missing_references", ()),
        )
        if result is None:
            return None
        decision, text, version, fingerprint = result
        if decision == "acquire":
            self.control.checkpoint(boundary=True)
            with attributed(
                actor="doctor:" + key, actor_type="llm", role="doctor", task_id="diagnose:" + key
            ):
                item = self.papers.resolve(text, "doctor:" + key, key)
            if item["status"] == "ready":
                if text in papers:
                    papers.remove(text)
                decision, text = "replan", "查阅参考资料 " + encode(item)
            else:
                if len(text) <= 512 and text.isprintable() and text not in papers:
                    papers.append(text)
                decision, text = "stop", item.get("reason", "文献暂不可用")
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            if decision == "stop" and self._superseded(intent):
                return True
            if (
                self.db.has_messages(self.control)
                or self._diagnosis_version(key, Plan.load(self.project.plan)) != version
            ):
                self.db.event("doctor_stale", goal=key, detail="目标或依赖已更新，按新状态调度")
                return True
            job_id = None
            watch = {}
            if decision == "retry_prover":
                (job,) = session._assign_batch(
                    [
                        dict(
                            agent="prover:" + key,
                            goal=key,
                            workspace=self.project.targets[key]["workspace"],
                            instruction="Doctor 建议 " + text,
                        )
                    ]
                )
                job_id = job["id"]
                self.failures.pop(key, None)
            elif decision == "stop" or (decision == "defer" and not self._defer_composition(key, text)):
                decision = "stop"
                prefix = (
                    "反例检验受阻，原命题未证伪。"
                    if self.project.targets.get(key, {}).get("refutes")
                    else "Doctor 复核后仍受阻。"
                )
                session.call("task.block", task=key, reason=prefix + text)
                plan = Plan.load(self.project.plan)
                self.agents.pruned = self._pruned(plan)
                if (
                    key not in self.fixed
                    and (key, fingerprint) not in self._reopened
                    and not (self.project.targets.get(key, {}).get("refutes"))
                ):
                    pending = [k for k in plan.premises(key) if plan.states[k] != "done"]
                    missing = []
                    for item in context.get("planning", ()):
                        owner = item.get("owner")
                        if owner in plan.states and plan.states[owner] != "done":
                            pending.append(owner)
                        if item["action"] == "task.context" and item["resource"] not in plan.goals:
                            missing.append(item["resource"])
                    queries = papers or context.get("missing_references", [])
                    if pending or missing or queries:
                        watch = dict(
                            block=self._signature(plan.items[key]),
                            pending=pending,
                            missing=missing,
                            queries=queries,
                            papers=bool(papers),
                        )
            entry = dict(goal=key, fingerprint=fingerprint, decision=decision, job=job_id)
            if watch:
                entry["watch"] = watch
                self._watches[key] = entry
            self.db.event("doctor_applied", "doctor:" + key, **entry)
            if decision == "replan":
                if not context:
                    self.db.event(
                        "issue_opened", "system:scheduler", goal=key, source=key, reopened=True, detail=text
                    )
                    return True
                return "Doctor 诊断建议（仅供参考，保留原命题与已核验成果） " + text
            for issue in issues:
                self.db.event("issue_handled", session.actor.name, **issue, action=decision, job=job_id)
        if decision == "stop":
            self._notify_doctor(key)
        return True

    def _watch_papers(self, key, queries):
        """Record only an explicit, unsuccessful acquisition followed by a scoped block."""
        if not queries or key in self.fixed or self.project.targets.get(key, {}).get("refutes"):
            return
        item = Plan.load(self.project.plan).items[key]
        if not item.get("blocked"):
            return
        watch = dict(block=self._signature(item), pending=[], missing=[], queries=queries, papers=True)
        tag = self._signature(watch)
        if (key, tag) not in self._reopened:
            entry = dict(goal=key, fingerprint=tag, watch=watch)
            self.db.event("reference_wait", "system:scheduler", **entry)
            self._watches[key] = entry

    def _reopen(self, changes, cause, *, recovery=None):
        """Resume only a proven wait and its propagated blocks, never discard a proof."""
        if not changes:
            return
        # Journal the revision before the atomic plan write. A blocked scope
        # cannot consume it, and a restart after the write cannot lose it.
        for key, detail in changes.items():
            if detail:
                self.db.event(
                    "issue_opened", "system:scheduler", goal=key, source=key, reopened=True, detail=detail,
                    **({"recovery": recovery} if recovery else {}),
                )
        self.db.frontier(self.project.resume_many(changes))
        for key, detail in changes.items():
            self.failures.pop(key, None)
            self._watches.pop(key, None)
            self.db.event(
                "branch_reopened",
                "system:scheduler",
                goal=key,
                cause=cause,
                detail=detail or "下级已恢复，保留原路线",
            )

    def _superseded(self, cursor):
        return bool(
            self.layered
            and self.db.rows(
                """SELECT 1 FROM events WHERE id>? AND
                    kind IN ('brief','brief_status') AND (kind='brief' OR
                    json_extract(data,'$.status') IN ('active','finished')) LIMIT 1""",
                (cursor,),
            )
        )

    def _receipt(self, brief, status, detail, **extra):
        key = brief.get("pilot")
        if not key or self._brief_receipts.get(key) == status:
            return
        self.db.event(
            "brief_status",
            "system:scheduler",
            pilot=key,
            goal=brief.get("goal") or "",
            status=status,
            detail=detail,
            operation=brief.get("operation", "guide"),
            **extra,
        )
        self._brief_receipts[key] = status

    def _planning_requests(self, running):
        """Approved scheduling edits share the journal, never the proof graph."""
        from .blocked import requested_replan

        end = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"] or 0
        if end <= self._brief_cursor:
            return
        rows = self.db.rows(
            """SELECT id,kind,data FROM events WHERE id>? AND id<=?
                AND kind IN ('brief','brief_status') ORDER BY id""",
            (self._brief_cursor, end),
        )
        for row in rows:
            if row["kind"] == "brief_status":
                entry = json.loads(row["data"])
                self._brief_receipts[entry["pilot"]] = entry["status"]
        for row in rows:
            if row["kind"] != "brief":
                continue
            item = json.loads(row["data"])
            op, key = item.get("operation"), item.get("pilot")
            if (
                op not in ("priority", "release", "replan")
                or not key
                or item.get("approved_by") != "local"
                or item.get("actor") not in ("pilot", "local")
            ):
                continue
            if key in self._brief_receipts:
                if self._brief_receipts[key] == "active" and op == "priority":
                    self._priority = item
                continue
            if op == "release":
                if self._priority:
                    self._receipt(self._priority, "finished", "已结束优先安排")
                    self._priority = None
                self._receipt(item, "applied", "已恢复正常调度")
                continue
            goal = item.get("goal") or self.project.goal
            with self.queue.commit():
                self.control.checkpoint(boundary=True)
                plan = self.project.load_plan()
                if (
                    goal not in plan.goals
                    or goal in plan.retired
                    or not plan.contains(self.project.goal, goal)
                    or plan.states[goal] == "done"
                    or self.project.targets.get(goal, {}).get("refutes")
                ):
                    self._receipt(item, "skipped", "目标已完成或不在当前规划范围")
                    continue
                if op == "priority":
                    if self._priority:
                        self._receipt(self._priority, "finished", "已切换优先目标")
                    self._priority = item
                    self._receipt(item, "active", "正在优先推进 " + goal)
                    continue
                changes = requested_replan(self.db, self.project, plan, self.fixed, goal, row["id"])
                if running.keys() & changes.keys():
                    # A Manager owns this version until its result has been handed back.
                    self._brief_cursor = row["id"] - 1
                    return
                if not changes:
                    blocked = [
                        k for k, _, reused in plan.walk(goal) if not reused and plan.items[k].get("blocked")
                    ]
                    detail = "暂无可自动解除的规划阻塞"
                    if blocked:
                        detail += "，仍受阻：" + "、".join(blocked[:4])
                        if len(blocked) > 4:
                            detail += f" 等 {len(blocked)} 项"
                    self._receipt(item, "skipped", detail)
                    continue
                for k, detail in changes.items():
                    if detail:
                        changes[k] = detail + "\n" + item.get("instruction", "")[:1300]
                self._reopen(changes, "replan")
                self._receipt(item, "applied", f"已解除 {len(changes)} 项调度阻塞", count=len(changes))
        self._brief_cursor = end

    def _prioritize(self, plan, available, running, pending, verifier):
        """Only limit new admissions. Never prune a branch or cancel a handoff."""
        brief = self._priority
        goal = brief.get("goal") or self.project.goal
        if goal in plan.detached or goal in plan.retired or goal not in plan.goals:
            detail = "目标已移出当前路线"
        elif plan.states[goal] == "done":
            detail = "优先目标已核验"
        else:
            focus = {k for k, _, _ in plan.walk(goal)}
            selected = [item for item in available if item["id"] in focus]
            if (
                selected
                or focus.intersection(running)
                or any(j["goal"] in focus for j in pending)
                or verifier
            ):
                return selected
            # No work on this branch. Other branches may unlock a shared prerequisite.
            if not available and plan.states[goal] != "blocked":
                return available
            detail = "优先分支暂无法推进"
        self._receipt(brief, "finished", detail + "，已恢复正常调度")
        self._priority = None
        return available

    def _restore_branches(self):
        """Reconcile old checkpoints once, after submission recovery and before dispatch."""
        if (
            self.project.reopened_scopes
            or self.db.has_messages(self.control)
            or any(d["state"] == "pending" for d in self.db.decisions())
        ):
            return
        from .blocked import checkpoint_recovery, revisit_waits

        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            plan = self.project.load_plan()
            old = self.project.targets.copy()
            active = {j["goal"] for j in self.db.pending() + self.db.conditions()}
            repaired = self.project.repair_interfaces(fixed=self.fixed | set(self.given) | active)
            for key, changes in repaired.items():
                self.db.event(
                    "interface_repaired",
                    "system:verifier",
                    goal=key,
                    changes=changes,
                    detail="已修正未发布的声明环境，等待重新核验",
                )
            if not self.layered or not any(g.get("blocked") for g in plan.goals.values()):
                # The budget can expire after an import failure, before the
                # Manager records a block. A ready goal still has a draft.
                if repaired:
                    self._reoffer_moved({k: old[k] for k in repaired})
                return
            for key, parent in self.project.reconnect_refutations().items():
                self.db.event(
                    "refutation_reconnected",
                    "system:scheduler",
                    goal=key,
                    parent=parent,
                    detail="调用方仍在使用原命题，恢复否定检验",
                )
                rows = self.db.rows(
                    "SELECT state,detail FROM jobs WHERE goal=? ORDER BY id DESC LIMIT 1", (key,)
                )
                if rows and rows[0]["state"] == "rejected":
                    self.db.event(
                        "issue_opened",
                        "system:scheduler",
                        goal=key,
                        source=key,
                        reopened=True,
                        detail="恢复未完成的否定检验。可用 route 拆分辅助项，否定声明固定，"
                        "本层 decl、header 留空。" + (rows[0]["detail"] or "")[:1800],
                    )
            plan = self.project.load_plan()
            revisit_waits(self.db, self.project, plan)
            matches = self.project.repeated_ancestors(
                plan,
                (k for k, v in plan.goals.items() if v.get("blocked") and k not in repaired),
                fixed=self.fixed | set(self.given),
            )
            unseen = {}
            for key, parent in matches.items():
                fp = self._signature(
                    [
                        key,
                        parent,
                        self.project.targets[key]["header"],
                        self.project.targets[parent]["header"],
                        plan.items[key].get("children", []),
                    ]
                )
                if not self.db.rows(
                    "SELECT 1 FROM events WHERE kind='duplicate_ancestor' AND json_extract(data,'$.fingerprint')=? LIMIT 1",
                    (fp,),
                ):
                    unseen[key] = fp
            changes = checkpoint_recovery(
                self.db,
                self.project,
                plan,
                self.fixed,
                repaired=repaired,
                duplicates={k: matches[k] for k in unseen},
            )
            self._reopen(changes, "checkpoint")
            if repaired:
                self._reoffer_moved(
                    {k: old[k] for k in repaired if k in changes or not plan.goals[k].get("blocked")}
                )
            for key in unseen:
                if changes.get(key):
                    self.db.event(
                        "duplicate_ancestor",
                        "system:scheduler",
                        goal=key,
                        parent=matches[key],
                        fingerprint=unseen[key],
                        detail=changes[key],
                    )

    def _redeliver(self, job, original, proof, base, premises, message):
        """Recheck only the body, without any old receipts, modules or draft revision."""
        candidate = dict(proof=proof, parts=[], revision=None, base=base, premises=premises, message=message)
        self.db.job(job, "delivered", message, candidate, recovered_from=original)

    def _reoffer_moved(self, moved):
        """Replay a failed generated module once, through the ordinary writer.

        A path or import repair invalidates the base. Only reuse the body, never a
        check, session, published module or conditional acceptance.
        """
        from .conditional import prepare
        from .proof import preview_imports

        plan, report = self.project.frontier()
        original = self.project.targets | moved
        busy = {j["goal"] for j in self.db.pending() + self.db.conditions()}
        for task in report["ready"]:
            key = task["id"]
            if key not in moved or key in busy or task["action"] not in ("prove", "compose"):
                continue
            rows = self.db.rows(
                """SELECT * FROM jobs WHERE goal=? AND (state!='rejected'
                   OR coalesce(json_extract(result,'$.outcome'),'')!='handoff') ORDER BY id DESC LIMIT 1""",
                (key,),
            )
            if not rows or rows[0]["state"] != "rejected":
                continue
            old = rows[0]
            result = json.loads(old["result"])
            module = module_name(moved[key]["file"])
            with self.db.connect() as db:
                draft = Session.read_draft(db, key)
            premises = self.project.premises(key, plan)
            missing = re.findall(r"(?m)^error: unknown module [`']([\w.]+)[`']", old["detail"] or "")
            first = next(lean_errors(old["detail"] or ""), None)
            repaired_import = (
                not premises
                and first
                and diagnostic_file(first[0]) == moved[key]["file"]
                and first[2] == MISSING_MATHLIB
                and result.get("revision") == draft["revision"]
                and "Mathlib" in module_imports(moved[key]["header"])
                and "Mathlib" not in module_imports(self.project.targets[key]["header"])
            )
            if not (
                old["agent"] == draft["author"] == "prover:" + key
                and old["workspace"] == self.project.targets[key]["workspace"]
                and not result.get("outcome")
                and (repaired_import or missing and moved[key]["file"] != self.project.targets[key]["file"])
                and (old["detail"] or "").startswith(("tenon verify failed", "tenon lake failed"))
                and self._plain(result)
                and self._plain(draft)
                and result.get("base")
                and result["base"] == draft["base"]
                and draft["base"] == self.project.base(key, original=moved[key])
                and result.get("proof")
                and result["proof"] == draft["proof"]
                and result.get("revision") in (None, draft["revision"])
                and result.get("premises", []) == premises
            ):
                continue
            if premises:
                # Reconstruct the exact module named by Lake, including the
                # original imports. Another task may share its library.
                core = prepare(
                    moved[key],
                    [original[k] for k in premises],
                    result["proof"],
                    **preview_imports(original, plan.goals, key),
                )
                if not core:
                    continue
                module = module_name(core.part["file"])
            if not repaired_import and module not in missing:
                continue
            message = "已修正导入，重新核验原候选" if repaired_import else "模块路径已修复，重新核验原候选"
            (job,) = self.db.assign(
                [dict(goal=key, workspace=old["workspace"], agent=old["agent"], instruction=message)]
            )
            self._redeliver(job, old["id"], draft["proof"], self.project.base(key), premises, message)
            self.db.event(
                "issue_handled", "system:scheduler", goal=key, source=key, action="retry", job=job["id"]
            )

    def _retry_changed(self, running):
        """Reopen a specific block once, only on observable new evidence."""
        with self.queue.read():
            plan = Plan.load(self.project.plan)
            for goal, entry in list(self._watches.items()):
                if goal in running:
                    continue
                watch = entry["watch"]
                tag = (goal, entry["fingerprint"])
                if (
                    tag in self._reopened
                    or goal in plan.detached
                    or goal in plan.retired
                    or watch["block"] != self._signature(plan.items.get(goal))
                ):
                    self._watches.pop(goal, None)
                    continue
                reason = next((k + " 已核验" for k in watch["pending"] if plan.states.get(k) == "done"), "")
                if not reason:
                    reason = next(
                        (
                            k + " 已登记"
                            for k in watch["missing"]
                            if k in self.project.targets
                            and k in plan.goals
                            and k not in plan.detached
                            and k not in plan.retired
                        ),
                        "",
                    )
                if not reason and watch["queries"]:
                    reason = self._new_reference(goal, watch)
                if reason:
                    break
            else:
                return
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            plan = Plan.load(self.project.plan)
            if (
                goal in plan.detached
                or goal in plan.retired
                or self.db.has_messages(self.control)
                or watch["block"] != self._signature(plan.items.get(goal))
                or any(j["goal"] == goal for j in self.db.pending())
            ):
                return
            from .blocked import propagated_blocks

            parents = propagated_blocks(self.db, self.project, plan, [goal], self.fixed)
            if set(parents).intersection(running):
                return
            self._reopen({goal: reason + "，请重新规划。", **dict.fromkeys(parents, "")}, "watch")
            self._reopened.add(tag)
            event = "doctor_reopened" if "decision" in entry else "reference_reopened"
            self.db.event(event, "system:scheduler", goal=goal, fingerprint=tag[1], detail=reason)

    def _new_reference(self, goal, watch):
        from .reference_fetch import prepare

        try:
            stamp = (self.db.path / "references.sqlite3").stat().st_mtime_ns
            if watch.get("checked") != stamp:
                with self._session("manager:" + goal) as session:
                    titles = []
                    for query in watch["queries"]:
                        item = prepare(self.db, query)
                        if item["status"] == "ready":
                            titles.append(item["title"])
                            continue
                        # A bibliography entry mentioning a key does not
                        # constitute the referenced paper's actual text.
                        if (
                            watch.get("papers")
                            or item["status"] != "unavailable"
                            or item.get("bibliographic")
                        ):
                            continue
                        result = session.call("reference.search", query=query, id="")
                        if any(item.get("parsed") for item in result["items"]):
                            return "新增可检索资料 " + query
                    if titles and (not watch.get("papers") or len(titles) == len(watch["queries"])):
                        return "新增可检索资料 " + "、".join(titles)
                watch["checked"] = stamp
        except (RunError, OSError, sqlite3.Error):
            pass  # A busy or absent library is not evidence of progress.
        return ""

    def _notify_doctor(self, goal):
        # Reporting is independent of the single-writer queue and the proof verdict.
        try:
            from .doctor import collect_stalls

            collect_stalls(self.db, goal)
        except Exception as exc:
            print(f"Doctor 反馈暂未写入 ({type(exc).__name__})，结束时重试", file=sys.stderr)

    def _rescue_fixed(self, report):
        # Fixed claims cannot open route revisions. A final retry still needs
        # an authorized Manager and a fresh, ordinary Prover submission.
        if self.layered:
            for task in report["ready"]:
                key = task["id"]
                negative = self.project.targets.get(key, {}).get("refutes")
                frozen = self.policy.auto and key in self.fixed or negative
                if not frozen or self.failures.get(key, 0) < self.config["attempts"]:
                    continue
                row = self.db.rows(
                    "SELECT detail FROM jobs WHERE goal=? AND state='rejected' ORDER BY id DESC LIMIT 1",
                    (key,),
                )
                if row:
                    with self._session(self.agents.manager + ":" + key) as manager:
                        if self._rescue(
                            manager, key, {}, row[0]["detail"] or "重试耗尽", forced=bool(negative)
                        ):
                            return True
        return False

    def _current_idle_reports(self, cursor, plan, key, parents, reports):
        # Normal Doctor traffic cannot change an issue. Re-project only on a
        # relevant journal change, including a resolution without a plan write.
        from .blocked import reviewable

        if self.project.reopened_scopes or self.route_wait:
            return False
        if not self.db.rows(
            """SELECT 1 FROM events WHERE id>? AND
               (kind IN ('issue_opened','issue_handled','issue_resolved','commission','reference_wait',
                          'route','replanned','branch_reopened','interface_repaired','invalid_action')
                OR (kind='doctor_applied' AND json_extract(data,'$.watch') IS NOT NULL)
                OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('task.block','task.resume','plan.split')))
               LIMIT 1""",
            (cursor,),
        ):
            return True
        fresh = {}
        return any(
            k == key and p == parents and fresh.get(k, ()) == reports
            for k, p, _ in reviewable(
                self.db, self.project, plan, self.fixed,
                changed_only="strategy" not in self.config, evidence=fresh, frozen=self.given,
            )
        )

    def _review_interrupted(self, cursor):
        return (
            self.control.poll() != "run" or self.project.reopened_scopes or self.route_wait
            or self._priority or self._superseded(cursor) or self.db.has_messages(self.control)
            or any(d["state"] == "pending" for d in self.db.decisions())
        )

    def _review_trace(self, event, **fields):
        """Diagnostic counters only. The detached supervisor already redirects stderr."""
        entry = dict(event=event, **fields)
        if getattr(self, "_last_review_trace", None) == entry:
            return
        self._last_review_trace = entry
        try:
            print("review", encode(dict(at=time.time(), **entry)), file=sys.stderr, flush=True)
        except (OSError, ValueError):
            pass

    def _pair_fingerprint(self, plan, key, reports):
        from .blocked import review_fingerprint

        # One evaluation of this caller's actual interface per mandate. Neither
        # a fresh explanation, a restart nor publication elsewhere renews it.
        return self._signature(["pending_check", review_fingerprint(self.project, plan, key),
                                sorted(r.public["source"] for r in reports)])

    def _pair_scopes(self, plan, active, seen, boundary, note):
        from .blocked import paired_waits, review_fingerprint
        from .idle_retry import review_scope

        frozen = self.fixed | set(self.given) | set(self._watches)
        for key, reports in paired_waits(self.db, self.project, plan, frozen, boundary, note=note).items():
            # Give an authenticated, as-yet unreviewed check its ordinary turn first.
            if any(r.receipt.authenticated_notice and not self._reviewed(
                r.public["source"] + "-refutation",
                review_fingerprint(self.project, plan, r.public["source"] + "-refutation"), boundary,
            ) for r in reports):
                note("check_first")
                continue
            if self._reviewed(key, self._pair_fingerprint(plan, key, reports), boundary):
                note("already_reviewed")
                continue
            scope = review_scope(self.project, plan, key, max(r.receipt.wait for r in reports), boundary, reports)
            if not scope or scope.version in seen or scope.conflicts(plan, active):
                note("overlap")
                continue
            yield scope

    def _paired_advice(self, scope, *, spare):
        return self._diagnose(
            scope.key, "本层未完成的直接前提只剩未决的原命题与否定检查。"
            "请独立评估当前调用关系是否仍需调整。未通过否定检查不能判定原命题真假。"
            "只可建议本层复查或保持等待，不解冻原命题，也不重启检查。",
            forced=True, reports=scope.reports, guard=scope, spare=spare,
        )

    def _finish_pair(self, scope, decision, cursor, running, *, spare):
        """Reconstruct the authorized handoff under the single writer before consuming it."""
        from .blocked import _boundary

        if not decision:
            self._review_trace("pair", result="no_advice", spare=spare)
            return False
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            plan = self.project.load_plan()
            active = set(running) | {j["goal"] for j in self.db.pending()}
            key = scope.key
            if (
                self._review_interrupted(cursor) or (not spare and active)
                or scope not in self._pair_scopes(plan, active, set(), _boundary(self.db), lambda _: None)
                or self._diagnosis_version(key, plan, reports=scope.reports) != decision[2]
                or self._pair_fingerprint(plan, key, scope.reports) != decision[3]
                or self._review_interrupted(cursor)
            ):
                self._review_trace("pair", result="expired", spare=spare)
                return False
            self._publish_caller(key, scope.reports, decision, spare=spare)
        self._review_trace("pair", result=decision[0], spare=spare, receipt=scope.receipt)
        return decision[0] == "replan"

    def _independent_reviews(self, plan, active, seen, *, idle=False):
        """Direct holds and independent consumer evaluations share existing slots."""
        from .blocked import _boundary, review_fingerprint, reviewable
        from .idle_retry import next_retry, protected_scopes, researchable, review_scope
        from .stagnation import assess

        boundary = _boundary(self.db)
        protected = protected_scopes(self.db, self.project, self.fixed, set(self.given) | set(self._watches))
        active = set(active) | {j["goal"] for j in self.db.pending()}
        evidence, receipts, callers = {}, {}, {}
        ordinary, extra = [], []
        excluded = {}

        def note(reason):
            excluded[reason] = excluded.get(reason, 0) + 1

        for key, parents, reason in reviewable(
            self.db, self.project, plan, self.fixed, changed_only=True,
            evidence=evidence, frozen=self.given, receipts=receipts, callers=callers if idle else None,
        ):
            record = receipts[key]
            call = record.get("call")
            if (
                parents or evidence.get(key) or key in protected or key in active
                or not call or call[3] != "codex" or record["event"] <= boundary
                or record["report"].get("obstacle") in ("tool", "resource")
            ):
                note("not_independent")
                continue
            scope = review_scope(self.project, plan, key, record["event"], boundary)
            if not scope or scope.version in seen or scope.conflicts(plan, active):
                note("overlap")
                continue
            research = self._reviewed(key, review_fingerprint(self.project, plan, key), boundary)
            if research and not researchable(self.db, self.project, plan, key, parents, record, protected):
                note("no_new_evidence")
                continue
            (extra if research else ordinary).append((scope, reason, research))
        pairs = list(self._pair_scopes(plan, active, seen, boundary, note))
        self._review_trace("scan", idle=idle, active=len(active), direct=len(ordinary),
                           supplemental=len(extra), pairs=len(pairs), excluded=excluded)
        if not ordinary and not extra and not pairs:
            return []
        if idle or extra or pairs:
            # Never displace a correction already earned by a failed attempt.
            if next_retry(self.db, self.project, plan, self.fixed, protected):
                self._review_trace("gate", reason="retry_priority")
                return ordinary if not idle else []
        if callers or not (extra or pairs):
            return ordinary
        stats = assess(self.db, self.project)
        if stats["prolonged"] or stats.get("unavailable"):
            return ordinary
        return (ordinary or extra) + [(scope, "", False) for scope in pairs]

    def _start_reviews(self, pool, reviews, seen, running, verifier, window):
        if self.policy.mode != "fast" or self.policy.serial or self.agents.limit < 2:
            self._review_trace("gate", reason="mode_or_limit")
            return
        if self.policy.busy(self.queue.lean_snapshot()) or self._check_wait:
            self._review_trace("gate", reason="verification_pressure")
            return
        workers = len(set(running.values()))
        with self.agents.condition:
            seats = min(window, self.agents.limit) - max(len(self.agents.active), workers + len(reviews))
            queued = bool(self.agents.waiting)
        if seats <= 0 or queued:
            self._review_trace("gate", reason="capacity_or_queue")
            return
        idle = not (workers or verifier or reviews)
        with self.queue.read():
            cursor = self._brief_cursor
            if self._review_interrupted(cursor):
                self._review_trace("gate", reason="intent_or_handoff")
                return
            plan = self.project.load_plan()
            active = set(running) | reviews.keys()
            choices = self._independent_reviews(plan, active, seen, idle=idle)
            selected = []
            for scope, reason, research in choices:
                if scope.conflicts(plan, active):
                    continue
                selected.append((scope, reason, research))
                active.add(scope.key)
                if len(selected) >= seats:
                    break
        if idle and len(selected) < 2:
            return
        for scope, reason, research in selected:
            seen.add(scope.version)
            self._review_trace("dispatch", paired=bool(scope.reports), receipt=scope.receipt, spare=True)
            if scope.reports:
                future = pool.submit(self._paired_advice, scope, spare=True)
            else:
                future = pool.submit(
                    self._diagnose, scope.key, reason, forced=True, blocked=True, research=research, guard=scope,
                    spare=True,
                )
            reviews[scope.key] = future, scope, research, cursor

    def _finish_review(self, entry, running):
        """Only the scheduler publishes. Revalidate authority as well as the read set."""
        from .blocked import _boundary, reviewable
        from .idle_retry import protected_scopes, researchable, review_scope

        future, scope, research, cursor = entry
        try:
            decision = future.result()
        except SessionDeferred:
            return
        except CodexError:
            if self.agents.outage:
                raise
            return
        if scope.reports:
            self._finish_pair(scope, decision, cursor, running, spare=True)
            return
        if not decision:
            return
        key = scope.key
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            if self._review_interrupted(cursor):
                return
            plan = self.project.load_plan()
            active = set(running) | {j["goal"] for j in self.db.pending()}
            protected = protected_scopes(self.db, self.project, self.fixed, set(self.given) | set(self._watches))
            if (
                key in protected or _boundary(self.db) != scope.boundary
                or review_scope(self.project, plan, key, scope.receipt, scope.boundary) != scope
                or scope.conflicts(plan, active)
                or self._diagnosis_version(key, plan, blocked=True, receipt=scope.receipt) != decision[2]
                or self._reviewed(key, decision[3], scope.boundary)
            ):
                return
            evidence, receipts = {}, {}
            current = any(
                k == key and not parents and not evidence.get(k) and receipts[k]["event"] == scope.receipt
                for k, parents, _ in reviewable(
                    self.db, self.project, plan, self.fixed, changed_only=True, evidence=evidence,
                    frozen=self.given, receipts=receipts,
                )
            )
            if not current or research and not researchable(
                self.db, self.project, plan, key, [], receipts[key], protected
            ):
                return
            if self._review_interrupted(cursor):
                return
            changed = self._publish_review(plan, key, [], (), research, decision, spare=True)
        if not changed:
            self._notify_doctor(key)

    def _continue_idle(self):
        """Prefer an actionable correction over another round of caller reviews."""
        if not self.layered or self.policy.serial:
            return False
        from .budget import snapshot
        from .idle_retry import next_retry
        from .stagnation import assess

        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            if (
                self.project.reopened_scopes or self.route_wait or self.db.pending()
                or self.db.has_messages(self.control) or self._superseded(self._brief_cursor)
                or any(d["state"] == "pending" for d in self.db.decisions())
            ):
                return False
            plan, report = self.project.frontier()
            stats = assess(self.db, self.project)
            retry = None
            if report["blocked"] and not report["ready"] and not stats["prolonged"] and not stats.get("unavailable"):
                retry = next_retry(
                    self.db, self.project, plan, self.fixed, set(self.given) | set(self._watches),
                    version=None if self._check_wait else self._diagnosis_version,
                )
            if retry:
                key, parents, ticket, reason = retry
                with self.db.connect() as db:
                    budget = snapshot(db, home=self.db.home)
                if budget["reason"]:
                    raise BudgetExhausted(budget["reason"])
                self.control.checkpoint(boundary=True)
                if self.db.has_messages(self.control) or self._superseded(self._brief_cursor):
                    return True
                ticket.update(work_ms=stats["work_ms"], since_event=stats["since_event"])
                if ticket["category"] == "closed_premises":
                    if self._review_interrupted(self._brief_cursor):
                        return False
                    detail = reason
                    self._review_trace("capability", receipt=ticket["receipt"], diagnosis=ticket["diagnosis"])
                else:
                    detail = "上次复查后的新失败，请核对本层实际接口和执行结果。最近反馈：" + reason
                self._reopen(
                    {key: detail,
                     **dict.fromkeys(parents, "")},
                    "retry_evidence", recovery=ticket,
                )
                return True
        # Doctor and Manager calls must run outside the writer gate.
        if self._review_idle():
            return True
        if stats["prolonged"] or stats.get("unavailable") or not report["blocked"] or report["ready"]:
            return False
        if self._review_idle(research=True):
            return True
        from .blocked import _boundary

        with self.queue.read():
            cursor = self._brief_cursor
            if self._review_interrupted(cursor) or self.db.pending():
                return False
            plan = self.project.load_plan()
            excluded = []
            pairs = list(self._pair_scopes(plan, set(), set(), _boundary(self.db), excluded.append))
        self._review_trace("drain", pairs=len(pairs), excluded=sorted(set(excluded)))
        for scope in pairs:
            if self._review_interrupted(cursor) or self.db.pending():
                return False
            decision = self._paired_advice(scope, spare=False)
            if self._finish_pair(scope, decision, cursor, (), spare=False):
                return True
            if self._review_interrupted(cursor):
                return True
        return False

    def _return_idle_wait(self):
        """Last check after the worker pool, verification and normal recovery drained."""
        from .budget import snapshot
        from .idle_retry import current_stop, stopped_waits
        from .stagnation import assess

        if not self.layered or self.policy.serial or self._check_wait:
            return False
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            cursor = self._brief_cursor
            if self._review_interrupted(cursor) or self.db.pending():
                return False
            plan, report = self.project.frontier()
            if report["ready"] or not report["blocked"]:
                return False
            # No model work inside this gate. A concurrent user or job event
            # invalidates the read, including a message already answered.
            head = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
            excluded = []
            for key, reports, interface, boundary in stopped_waits(
                self.db, self.project, plan, self.fixed, set(self.given) | set(self._watches),
                note=excluded.append,
            ):
                version = self._diagnosis_version(key, plan, reports=reports)
                fingerprint = (self._pair_fingerprint(plan, key, reports)
                               if reports[0].public.get("pending_check") else interface)
                stop = current_stop(self.db, key, boundary, fingerprint, version)
                if not stop:
                    excluded.append("stale_stop")
                    continue
                stats = assess(self.db, self.project)
                if stats["prolonged"] or stats.get("unavailable"):
                    return False
                self.control.checkpoint(boundary=True)
                if self._review_interrupted(cursor) or self.db.pending():
                    return False
                with self.db.connect(write=True) as db:
                    if not db.execute(
                        """SELECT 1 FROM run WHERE request='run' AND (SELECT max(id) FROM events)=?
                           AND NOT EXISTS (SELECT 1 FROM messages WHERE reply IS NULL)
                           AND NOT EXISTS (SELECT 1 FROM decisions WHERE state='pending')
                           AND NOT EXISTS (SELECT 1 FROM jobs WHERE state IN ('assigned','delivered','applying'))""",
                        (head,),
                    ).fetchone():
                        self._review_trace("wait", result="expired")
                        return False
                    budget = snapshot(db, home=self.db.home)
                    if budget["reason"]:
                        raise BudgetExhausted(budget["reason"])
                    for item in reports:
                        record(
                            db, "issue_opened", "system:scheduler", goal=key,
                            source=item.public["source"], reopened=True, wait_interface=interface,
                            detail="当前未完成的直接前提均已挂起，没有在途或排队的任务会产生所等结果。"
                            "请在本层权限内核查可执行的下一步，有可核验的操作就执行。"
                            "若仍需等待，请明确缺少的条件、谁能提供它，以及本层为何无法继续。"
                            "不得自行解除冻结、改动委托或把未决检查当成证明或反证。",
                        )
                self._review_trace("wait", result="returned", receipt=stop, sources=len(reports))
                return True
            if excluded:
                self._review_trace("wait", result="held", excluded=sorted(set(excluded)))
            return False

    def _review_idle(self, *, research=False):
        """One metered review per distinct stalled interface. Only a Manager can change it."""
        if not self.layered or self.project.reopened_scopes or self.route_wait:
            return False
        if self.policy.serial:
            return False
        from .blocked import reviewable

        plan = self.project.load_plan()
        cursor = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"] or 0
        evidence, callers, receipts = {}, {}, {}
        if research:
            from .idle_retry import protected_scopes, researchable

            protected = protected_scopes(self.db, self.project, self.fixed, set(self.given) | set(self._watches))
        for key, parents, reason in reviewable(
            self.db, self.project, plan, self.fixed,
            changed_only=research or "strategy" not in self.config, evidence=evidence, frozen=self.given,
            callers=None if research else callers, receipts=receipts,
        ):
            if research and not researchable(self.db, self.project, plan, key, parents, receipts[key], protected):
                continue
            if research and (
                self._superseded(self._brief_cursor) or self.db.pending() or self.db.has_messages(self.control)
                or any(d["state"] == "pending" for d in self.db.decisions())
            ):
                return False
            reports = evidence.get(key, ())
            if reports and not self._current_idle_reports(cursor, plan, key, parents, reports):
                return True
            receipt = receipts[key]["event"]
            decision = self._diagnose(
                key, reason, forced=True, blocked=True, reports=reports, research=research, receipt=receipt
            )
            if not decision:
                continue
            version = decision[2]
            with self.queue.commit():
                self.control.checkpoint(boundary=True)
                current = self.project.load_plan()
                if (
                    self.db.has_messages(self.control) or self._superseded(self._brief_cursor) or self.db.pending()
                    or any(d["state"] == "pending" for d in self.db.decisions())
                    or plan.data != current.data
                    or not self._current_idle_reports(cursor, current, key, parents, reports)
                    or self._diagnosis_version(key, current, blocked=True, reports=reports, receipt=receipt) != version
                ):
                    return True
                changed = self._publish_review(current, key, parents, reports, research, decision)
            if changed:
                return True
            self._notify_doctor(key)
        return not research and self._review_waits(plan, callers)

    def _publish_review(self, current, key, parents, reports, research, decision, *, spare=False):
        """Writer only. A review can return planning authority, never publish a proof."""
        action, text, _, fingerprint = decision
        review = {}
        if research:
            from .blocked import review_fingerprint

            review = dict(review_action=action, interface=review_fingerprint(self.project, current, key))
            if action in ("audit_interface", "review_source", "consider_refutation"):
                action = "replan"
        if action == "replan":
            self._reopen(
                {key: "Doctor 建议复核原路线。" + text, **dict.fromkeys(parents, "")}, "doctor"
            )
        elif action == "defer":
            self._reopen(dict.fromkeys([key, *parents], ""), "doctor")
            self._defer_composition(key, "先核验仍可推进的前提。")
        self.db.event(
            "doctor_applied",
            "doctor:" + key,
            goal=key,
            fingerprint=fingerprint,
            decision=action,
            idle=True,
            **({"spare_review": True} if spare else {}),
            detail=text,
            **review,
            **({"dependency_review": True} if reports else {}),
        )
        return action in ("replan", "defer")

    def _review_waits(self, plan, callers):
        """Offer a failed retry to its waiting caller. Leave every hold in place."""
        from .blocked import reviewable

        intent = self._brief_cursor

        def interrupted():
            return (
                self.project.reopened_scopes or self.route_wait or self._superseded(intent)
                or self.db.has_messages(self.control) or self.db.pending()
                or any(d["state"] == "pending" for d in self.db.decisions())
            )

        for key, reports in callers.items():
            if key in self._watches or any(r.public["source"] in self._watches for r in reports):
                continue
            if interrupted():
                return False
            decision = self._diagnose(
                key, "直接前提经独立复查后再次受阻，调用方选择等待，当前无可调度任务。"
                "请核对调用方的依赖和接口。没有具体新依据时保持等待。",
                forced=True, reports=reports,
            )
            if not decision:
                continue
            action, _, version, _ = decision
            with self.queue.commit():
                self.control.checkpoint(boundary=True)
                current = self.project.load_plan()
                if interrupted() or plan.data != current.data:
                    return True
                fresh = {}
                list(reviewable(
                    self.db, self.project, current, self.fixed,
                    changed_only="strategy" not in self.config, frozen=self.given, callers=fresh,
                ))
                if fresh.get(key) != reports or self._diagnosis_version(key, current, reports=reports) != version:
                    return True
                self._publish_caller(key, reports, decision)
            if action == "replan":
                return True
            self._notify_doctor(key)
        return False

    def _publish_caller(self, key, reports, decision, *, spare=False):
        action, text, _, fingerprint = decision
        # Publish and consume this interface in one transaction. On
        # restart layered_frontier reconstructs the normal Manager turn.
        with self.db.connect(write=True) as db:
            if action == "replan":
                for report in reports:
                    record(
                        db, "issue_opened", "system:scheduler", goal=key,
                        source=report.public["source"], reopened=True,
                        detail="Doctor 建议复核调用方。" + text + "\n前提回报：" + report.public["detail"],
                        **({"inherited": True} if report.reason is None else {}),
                    )
            record(
                db, "doctor_applied", "doctor:" + key, goal=key, fingerprint=fingerprint,
                decision=action, idle=True, caller_review=True, dependency_review=True, detail=text,
                **({"spare_review": True} if spare else {}),
            )

    def _direct(self, report, ready, branch=None, priority=3):
        name = self.agents.manager + (":" + branch if branch else "")
        goal = ready[0]["id"] if len(ready) == 1 else None
        key = self._plan_id(ready[0]) if goal else ("dispatch:" + ready[0]["id"] if ready else "plan:reply")
        with (
            self._task(name, "plan", key, goal),
            self._session(name) as session,
            self.agents.proof_session(name) if branch else nullcontext(),
        ):
            session._queue = self.queue
            return self._plan(session, dict(report, ready=ready), ready, priority)

    def _paper_result(self, feedback, name, goal):
        ticket = feedback["result"]
        if ticket["status"] == "queued":
            with attributed(actor=name, actor_type="llm", role=name.partition(":")[0]):
                result = self.papers.resolve(ticket["query"], name, goal)
            feedback = bounded_result("reference.acquire", result)
        return feedback

    def _return_child_interface(self, session, key, context, incident):
        """Send an invalid generated premise back to its callers without unfreezing it."""
        parents = context.get("manager", {}).get("parents", ())
        target = self.project.targets.get(key)
        if (
            not parents
            or key in self.fixed
            or key in self.given
            or not target
            or target.get("refutes")
            or target.get("kind") == "definition"
            or target.get("core")
            or target.get("modules")
            or session.actor.name != "manager:" + key
        ):
            return False
        with self.queue.read():
            plan = self.project.load_plan()
            version = self._diagnosis_version(key, plan)
            if not version or self.project.premises(key, plan):
                return False
            # A joint proof can hand off both tasks without a saved diagnostic.
            # Probe only rejected, unchanged drafts or located interface errors.
            rows = self.db.rows(
                """SELECT state,json_extract(result,'$.base') AS base,
                          json_extract(result,'$.outcome') AS outcome FROM jobs
                   WHERE goal=? ORDER BY id DESC LIMIT 1""",
                (key,),
            )
            if not rows or rows[0]["state"] != "rejected" or rows[0]["base"] != self.project.base(key):
                return False
            if incident.get("location", {}).get("decl") != target["decl"] and rows[0]["outcome"] != "handoff":
                return False
            if not self.db.rows(
                """SELECT 1 FROM events e, json_each(e.data,'$.declared') d
                   WHERE e.kind='route' AND d.value=? LIMIT 1""",
                (key,),
            ):
                return False
            error = session._header_failure(key, target)
        if not error:
            return False
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            if self.db.has_messages(self.control) or self._diagnosis_version(key, self.project.load_plan()) != version:
                return True
            # task.block already notifies all current parents, including shared callers.
            reason = (
                f"Lean 独立检查未通过，子声明 {target['decl']} 无法编译。"
                "由调用方改用可编译的等价前提并重新检查实际调用，保留原目标和假设。\n" + error
            )
            session.call("task.block", task=key, reason=reason)
            self.db.event(
                "issue_handled", session.actor.name, goal=key, source=key, action="replan", detail=reason
            )
            return True

    def _retry_header(self, session, key, *, incident=None):
        """Return a model's own unpublished, unusable signature to its Manager
        once. The Owner's statement, plan and proven inputs never change."""
        if (
            key in self.fixed
            or key in self.given
            or not self.scope
            or key not in {item["goal"] for item in self.scope["items"]}
        ):
            return False
        states = {r["state"] for r in self.db.rows("SELECT DISTINCT state FROM jobs WHERE goal=?", (key,))}
        if "rejected" not in states or states.intersection(("accepted", "conditional", "invalidated")):
            return False
        # A current, located draft error can trigger an independent
        # probe even in solo mode. Never trust agent prose as evidence.
        if (
            incident
            and key in self.project.targets
            and incident.get("location", {}).get("decl") == self.project.targets[key]["decl"]
        ):
            version = self._diagnosis_version(key, Plan.load(self.project.plan))
            if not version or self.project.premises(key):
                return False
            advised = {}
        else:
            # A restart between Doctor and Manager must not lose a replan. Check
            # both the decision and its application against the exact same base.
            doctor = self.db.rows(
                """SELECT kind, data FROM events WHERE agent=?
                AND kind IN ('doctor_decision','doctor_applied') ORDER BY id DESC LIMIT 2""",
                ("doctor:" + key,),
            )
            if [r["kind"] for r in doctor] != ["doctor_applied", "doctor_decision"]:
                return False
            applied, advised = (json.loads(r["data"]) for r in doctor)
            version = advised.get("version")
            if (
                not version
                or not applied.get("fingerprint")
                or applied["fingerprint"] != advised.get("fingerprint")
                or applied.get("decision") != "replan"
                or advised.get("decision") != "replan"
            ):
                return False
        if self.db.rows(
            """SELECT 1 FROM events WHERE kind IN ('accepted','conditional')
                           AND json_extract(data,'$.goal')=? LIMIT 1""",
            (key,),
        ):
            return False
        activity = self.db.rows(
            """SELECT kind, data FROM events WHERE agent=?
            AND (kind IN ('route','interface_returned') OR
                 (kind='tool_call' AND json_extract(data,'$.tool')='proof.declare'))""",
            (session.actor.name,),
        )
        if any(r["kind"] == "interface_returned" for r in activity):
            return False
        if not any(
            row.get("actor_type") == "llm"
            and row.get("origin") == "model"
            and row.get("task") == key
            and (
                key in row.get("declared", ())
                or row.get("tool") == "proof.declare"
                and row.get("outcome") == "success"
            )
            for row in (json.loads(r["data"]) for r in activity)
        ):
            return False

        def eligible():
            plan = Plan.load(self.project.plan)
            target = self.project.targets.get(key)
            if (
                not target
                or target.get("modules")
                or target.get("core")
                or target.get("refutes")
                or target.get("kind") == "definition"
                or plan.states.get(key) not in ("split", "prove", "compose")
                or self._diagnosis_version(key, plan) != version
            ):
                return None
            if any(
                key in item.get("children", ()) and item.get("kind") != "group"
                for item in plan.items.values()
            ):
                return None
            module = module_name(target["file"])
            if any(
                other.get("refutes") == key or module in module_imports(part["header"])
                for other in self.project.targets.values()
                for part in outputs(other)
            ):
                return None
            return target

        with self.queue.read():
            target = eligible()
            if not target or not (error := session._header_failure(key, target)):
                return False
        with self.queue.commit():
            self.control.checkpoint(boundary=True)
            if self.db.has_messages(self.control) or eligible() != target:
                return False
            self.project.release_reservations({key: target})
            self.failures.pop(key, None)
            self.db.event(
                "interface_returned",
                session.actor.name,
                goal=key,
                decl=target["decl"],
                header=target["header"],
                detail=error,
            )
            self.db.event(
                "issue_opened",
                "system:scheduler",
                goal=key,
                source=key,
                reopened=True,
                detail="Lean 独立检查未通过，已退回未发布的自拟声明。保持原命题与全部假设，"
                "重新登记可编译的等价表述。\n" + error + "\n" + advised.get("detail", ""),
            )
            return True

    def _ack_issues(self, name, issues, action, cursor, *, reason=None):
        """A response cannot close a newer report, even if its text is identical."""
        if not issues:
            return
        with self.db.connect(write=True) as db:
            changed = set()
            for row in db.execute("""SELECT data FROM events WHERE id>? AND
                    kind IN ('issue_opened','issue_handled','issue_resolved')""", (cursor,)):
                item = json.loads(row[0])
                changed.add((item["goal"], item["source"]))
            for issue in issues:
                pair = issue["goal"], issue["source"]
                if pair not in changed:
                    extra = {}
                    if action == "wait" and isinstance(reason, str) and reason.strip():
                        extra["manager_reason"] = reason.strip()[:1200]
                    record(db, "issue_handled", name, **issue, action=action, **extra)
                    changed.add(pair)

    def _review_basis(self, plan, goal, reuse):
        scope = self.project.route_basis(plan, goal)
        retained = {k: self.project.targets.get(k, {}).get("header") for k in reuse
                    if k in plan.goals and k not in plan.detached and k not in plan.retired}
        return self._signature([scope, retained]), retained

    def _review_route(self, goal, action):
        """Review a batch of new scoped claims once, before any registration."""
        from .stagnation import constant_truth

        if action.get("goal") != goal or not any(c["kind"] == "claim" for c in action["children"]):
            return None
        children = []
        with self.queue.read():
            plan = self.project.load_plan()
            if goal not in plan.goals or goal in plan.detached or goal in plan.retired:
                raise RunError("当前任务已失效")
            for child in action["children"]:
                decl, header = child["decl"].strip(), child["header"].strip()
                if child["kind"] == "claim" and constant_truth(header):
                    return None  # deterministic rejection in _act
                dynamic_target(dict(workspace=action["workspace"], file=_block_file(self.project, action, decl),
                                    decl=decl, header=header))
                children.append({k: child[k] for k in ("id", "kind", "statement", "header")})
            basis, retained = self._review_basis(plan, goal, action["reuse"])
            existing = self.project.targets.get(goal, {}).get("header")
            proposal = dict(
                statement=plan.items[goal]["statement"], header=existing or action.get("header"),
                via=action["via"], steps=action["steps"], children=children,
                reuse=retained,
            )
        if len(encode(proposal)) > 32000:
            raise RunError("新接口过多，无法完整复核。请分批登记。")
        evidence = dict(protocol="interface_review", allowed=["consistent", "revise", "uncertain"],
                        error="新接口尚未通过复核", previous=[], proposal=proposal)
        verdict, detail = self._doctor_advice(goal, evidence, self._signature(["interface_review", proposal]), basis)
        if verdict != "consistent":
            raise RunError("辅助声明未登记，请核对与上级需要的条件是否一致。" + detail)
        return basis

    def _plan(self, session, report, ready, priority):
        name = session.actor.name
        contact = name == self.agents.contact
        model = role_models.selected(self.config, self.agents.manager)
        compact = flash.selected(self.db.home, model)
        with self.queue.read():
            issue_cursor = self.db.rows("SELECT coalesce(max(id),0) AS cursor FROM events")[0]["cursor"]
            contexts = {t["id"]: session.call("task.context", task=t["id"]) for t in ready}
            from .idle_retry import attach_context

            for key, context in contexts.items():
                if name == "manager:" + key:
                    attach_context(session, context, self.paper, self.project)
            if compact:
                report, contexts = flash.manager_inputs(report, contexts, self.scope, self.project.targets)
            for key in report.get("composition_wait", ()):
                if key in contexts:
                    contexts[key]["dispatch_wait"] = "保留现稿，待前提核验后再派工。"
            for context in contexts.values():
                for issue in (context.get("manager") or {}).get("issues", []):
                    issue["incident"] = self._issue_context(session, issue["source"])
            tools = session.tools()
        # A child's report requests a new parent route. It cannot turn old
        # attempts on the parent into a Doctor stop on the child's interface.
        own_failure = {}
        for key, context in contexts.items():
            issues = context.get("manager", {}).get("issues", [])
            if issues and not issues[-1].get("reopened") and all(i["source"] == key for i in issues):
                own_failure[key] = issues[-1]
                rows = self.db.rows(
                    """SELECT instruction,json_extract(result,'$.read_streak') AS reads,
                                       json_extract(result,'$.progress') AS note,
                                       json_extract(result,'$.base') AS base FROM jobs
                                       WHERE goal=? AND state='rejected' ORDER BY id DESC LIMIT 1""",
                    (key,),
                )
                if rows and (rows[0]["note"] or rows[0]["reads"]):
                    job = rows[0]
                    if job["base"] and (
                        key not in self.project.targets or job["base"] != self.project.base(key)
                    ):
                        continue
                    if job["note"]:
                        context["prior_progress"] = json.loads(job["note"])
                    if job["reads"]:
                        context["lookup_handoff"] = model_view.lookup_handoff(
                            job, context["manager"].get("reusable", ()), issues[-1]["detail"]
                        )
        proposals = [
            {k: v for k, v in json.loads(r["data"]).items() if k != "signature"}
            for r in self.db.rows(
                "SELECT data FROM events WHERE kind IN ('proposal','conflict_resolved') ORDER BY id DESC LIMIT 8"
            )
        ]
        feedback = ""
        invalid = streak = 0
        previous_error = None
        scope = next(iter(contexts)) if len(contexts) == 1 and name.startswith("manager:") else None
        diagnosed = False
        incident = own_failure.get(scope, {}).get("incident") or {}
        if scope in own_failure:
            if self._return_child_interface(session, scope, contexts[scope], incident):
                return
            if (
                incident.get("location", {}).get("decl")
                and contexts[scope].get("target")
                and self._retry_header(session, scope, incident=incident)
            ):
                return
            advice = self._rescue(session, scope, contexts[scope], own_failure[scope]["detail"])
            if advice is True:
                return
            if advice:
                feedback, diagnosed = advice, True
        if (
            scope
            and (compact or scope in own_failure)
            and not incident.get("location", {}).get("decl")
            and contexts[scope].get("target")
            and self._retry_header(session, scope)
        ):
            return

        brief = latest(self.db, "brief")
        guide = brief.get("operation", "guide") == "guide"
        intent = self._brief_cursor

        def park_composition():
            # An issue raised by the parent itself must not suppress
            # outstanding premises. Preserve the automatic Doctor path.
            if not scope or not contexts[scope]["task"].get("premises"):
                return False
            issues = contexts[scope].get("manager", {}).get("issues", [])
            if issues and (self.policy.auto or self.policy.serial):
                return False
            with self.queue.commit():
                self.control.checkpoint(boundary=True)
                if self._superseded(intent):
                    return True
                if not self._defer_composition(scope, "保留当前路线，先核验未完成的前提"):
                    return False
                self._ack_issues(name, issues, "wait", issue_cursor)
                return True

        def request(continuation=False):
            objection = None
            if scope and (contexts[scope].get("manager") or {}).get("refutes"):
                from .refutation_notice import for_manager

                with self.queue.read():
                    objection = for_manager(session, scope, contexts[scope])
            return manager_request(
                report,
                contexts,
                messages,
                self.db.decisions(),
                self._recent(),
                self.agents.manuscript(name, self.paper),
                feedback,
                tools=tools,
                proposals=proposals,
                objection=objection,
                continuation=continuation,
                mandate=self.scope,
                shared_prefix=compact,
                native=not connections.is_api(model),
                guidance=brief.get("instruction") if guide else None,
            )

        last_read, repeated, catalog = None, 0, tools
        editor_failures = 0
        continuation = False
        first_turn = True
        while True:
            self.control.checkpoint(boundary=True)
            # One decision without polling after three identical complete replies.
            tools = [t for t in catalog if t["name"] != "task.context"] if repeated >= 3 else catalog
            if repeated >= 3:
                last_read, repeated = None, 0
            if editor_failures:
                tools = [t for t in tools if t["name"] not in ("lean.check", "lean.goals")]
            messages = self.db.messages() if contact else []
            result = self.agents.turn(
                name,
                "plan",
                request(continuation=continuation),
                priority=priority,
                refresh=request,
                complex_plan=any(
                    t["action"] in ("split", "replan", "revise") or t.get("revising") for t in ready
                ),
                messages=messages if contact else None,
            )
            if guide and brief.get("pilot") and not self._brief_receipts.get(brief["pilot"]):
                self._receipt(brief, "received", "Manager 已读取")
            initial, first_turn, continuation = first_turn, False, True
            self.control.checkpoint()
            if self.delegated and self.db.has_messages(self.control):
                return
            action = {}
            try:
                text = message_of(result)
                action = result["action"]
                if not isinstance(action, dict):
                    raise RunError("需要结构化 action")
                if compact:
                    action = flash.plan_action(action, self.config.get("system_env"))
                if (
                    scope
                    and isinstance(action, dict)
                    and action.get("kind") in ("blocked", "task.block")
                    and action.get("task", scope) == scope
                ):
                    if self._superseded(intent):
                        return
                    issues = contexts[scope].get("manager", {}).get("issues", [])
                    if (initial and any(i.get("reopened") for i in issues)
                            and progress_feedback(result.get("progress")).get("recommendation")
                            in ("continue", "split", "replan", "alternative")):
                        feedback = (
                            "本轮复查尚未执行检查，你报告仍有可行步骤。请在本层权限内执行可核对的操作。"
                            "如无安全可行操作，说明已经核对的具体证据和等待条件后可以保持等待。"
                        )
                        continue
                    if issues and all(i["source"] != scope for i in issues):
                        # A caller declining to reroute inherits the child's wait
                        # from Plan._state. Never freeze that caller or its siblings.
                        with self.queue.commit():
                            self.control.checkpoint()
                            self._ack_issues(
                                name, issues, "wait", issue_cursor, reason=action.get("reason") or text
                            )
                        return
                    if park_composition():
                        return
                    advice = None if diagnosed else self._rescue(
                        session,
                        scope,
                        contexts[scope],
                        action.get("reason") or text,
                        forced=bool(streak or contexts[scope].get("manager", {}).get("issues")),
                    )
                    if advice is True:
                        return
                    if advice:
                        feedback, diagnosed = advice, True
                        continue
                self._feedback(name, next(iter(contexts)) if len(contexts) == 1 else None, result)
                reviewed = None
                if self.scope and scope and action.get("kind") == "route":
                    reviewed = self._review_route(scope, action)
                # Model work is concurrent. Recheck permissions and the plan
                # inside the writer gate before publishing any mutation.
                if action.get("kind") == "read":
                    action = dict(action, kind="source.read")
                tool = TOOLS.get(action.get("kind"))
                # Acquisition only authorizes a ticket here. The session checks
                # the actual scoped task against the plan under this same guard.
                acquiring = action.get("kind") == "reference.acquire"
                guard = self.queue.read if acquiring or (tool and not tool.writes) else self.queue.commit
                # Attached inputs need role authorization but no plan snapshot.
                independent = "task" not in action and independent_read(
                    action["kind"], action, paper=self.config.get("input") == "paper"
                )
                queued = time.monotonic()
                with nullcontext() if independent else guard():
                    session._outer_wait_ms = round((time.monotonic() - queued) * 1000)
                    self.control.checkpoint()
                    if reviewed:
                        current = self.project.load_plan()
                        if (scope not in current.goals or scope in current.detached or scope in current.retired
                                or self._superseded(intent) or self.db.has_messages(self.control)
                                or self._review_basis(current, scope, action["reuse"])[0] != reviewed):
                            return
                    if action["kind"] in ("task.block", "blocked") and self._superseded(intent):
                        return
                    if not independent and any(t.get("premises") for t in ready):
                        current = {t["id"]: t for t in self.project.next(early=True)["ready"]}
                        if any(
                            t.get("premises") and current.get(t["id"], {}).get("action") != "compose"
                            for t in ready
                        ):
                            return
                    if (
                        not independent
                        and not (acquiring and scope)
                        and self.layered
                        and ready
                        and not contexts.keys() <= self.project.show()["goals"].keys()
                    ):
                        return
                    try:
                        excerpt = self._act(action, text, contexts, session, compact=compact)
                    except RouteBusy as exc:
                        if not self.layered or not scope or action["kind"] != "route":
                            raise
                        self.route_wait.defer(session, action, exc)
                        return
                    if excerpt is None:
                        if scope and action["kind"] in ("task.block", "blocked"):
                            self._watch_papers(scope, contexts[scope].get("missing_papers"))
                        issues = [i for c in contexts.values() for i in c.get("manager", {}).get("issues", [])]
                        self._ack_issues(name, issues, action["kind"], issue_cursor)
                # Network and extraction run after releasing both the model
                # slot and the writer gate. Only this planning dialogue waits.
                if acquiring:
                    excerpt = self._paper_result(excerpt, name, scope or "")
                if scope and acquiring:
                    query = action["query"].strip()
                    papers = contexts[scope].setdefault("missing_papers", [])
                    if excerpt["result"]["status"] == "ready":
                        for queries in (papers, contexts[scope].get("missing_references", [])):
                            if query in queries:
                                queries.remove(query)
                    elif query not in papers:
                        papers.append(query)
                elif (
                    scope
                    and action["kind"] == "reference.search"
                    and action.get("query", "").strip()
                    and not action.get("id")
                    and not excerpt["result"]["total"]
                ):
                    queries = contexts[scope].setdefault("missing_references", [])
                    query = action["query"].strip()
                    if query not in queries:
                        queries.append(query)
                        del queries[:-3]
            except (BudgetExhausted, DispatchWait):
                raise
            except DiagnosticUnavailable as exc:
                self.control.checkpoint(boundary=True)
                self.db.event(
                    "editor_unavailable", name, goal=scope, action=action.get("kind"),
                    phase=exc.phase, retry_after_s=exc.retry, reason=str(exc),
                )
                editor_failures += 1
                if editor_failures >= max(2, self.config["attempts"]):
                    raise Halt("paused", "Lean 诊断服务仍不可用，进度已保留。") from exc
                feedback = str(exc) + " 此次工具未返回证明诊断。请先依据已有记录选择其他可用操作。"
                continue
            except (RunError, ProofError, KeyError, TypeError, ValueError) as exc:
                feedback = str(exc)
                action = action if isinstance(action, dict) else {}
                op = str(action.get("kind", "unknown"))[:60]
                resource = str(action.get("task") or action.get("goal") or scope or "")[:100]
                entry = dict(action=op, resource=resource, reason=feedback[:450])
                if isinstance(exc, RouteConflict):
                    entry.update(resource=exc.child, owner=exc.owner)
                self.db.event("invalid_action", name, goal=scope, role=self.agents.manager, **entry)
                if scope:
                    # Do not keep suggesting a full read that just failed.
                    if op == "task.context" and action.get("task") and "view" not in action:
                        if action["task"] == contexts[scope].get("_paired_read"):
                            contexts[scope].pop("_paired_read", None)
                    trail = contexts[scope].setdefault("planning", [])
                    trail.append(entry)
                    del trail[1:-3]  # first failure and the latest three
                identity = (op, entry["resource"], entry["reason"])
                streak = streak + 1 if previous_error == identity else 1
                previous_error = identity
                invalid += 1
                limit = self.config["attempts"]
                if streak == 2 and streak < limit and not compact and scope:
                    self.db.reset_task(name, if_present=True)
                    continuation = False
                if streak >= limit or invalid >= 3 * limit:
                    if self.layered and name.startswith("manager:"):
                        if scope and not diagnosed:
                            advice = self._rescue(session, scope, contexts[scope], feedback, forced=True)
                            if advice is True:
                                return
                            if advice:
                                feedback, diagnosed = advice, True
                                streak = 0
                                continue
                        if not self.policy.auto and not self.policy.serial and park_composition():
                            return
                        with self.queue.commit():
                            session.call("task.block", task=ready[0]["id"], reason=feedback)
                        return
                    raise Halt("blocked", feedback) from exc
                continue
            except Halt:
                self.db.reply(messages, text, agent=name)
                raise
            self.db.reply(messages, text, agent=name)
            if excerpt is None:
                return
            streak = editor_failures = 0
            feedback = excerpt
            if (
                scope and action["kind"] == "task.context"
                and excerpt.get("tool") == "task.context" and excerpt.get("truncated") is False
            ):
                poll = self._signature(json.dumps([action, excerpt], sort_keys=True, ensure_ascii=False))
                repeated = repeated + 1 if poll == last_read else 1
                last_read = poll
                if repeated == 3:
                    self.db.event("planning_read_repeat", name, goal=scope, tool="task.context", count=repeated)
                    feedback = dict(excerpt, guidance="相同请求连续三次返回相同结果。请依据当前记录选择其他操作，或如实说明阻碍。")
            else:
                last_read, repeated = None, 0

    def _partial(self, *, force=False):
        """Deduplicate automatic checks, without reusing an audit to certify a goal."""
        from .scope import document

        def identity():
            return self._signature([self.project.partial_identity(), self.scope, document(self.db)])

        from . import partial_schedule

        before = start_id = None
        if not force:
            rows = self.db.rows("""SELECT id,kind,agent,data FROM events WHERE kind IN
                            ('partial_started','partial_verified','acceptance_started')
                            ORDER BY id DESC LIMIT 1""")
            last = rows[0] if rows else None
            before, reason = partial_schedule.prepare(self, last)
            # Preserve deduplication of an unchanged, entirely unbound scope.
            if (
                not before
                and last
                and last["kind"] == "partial_verified"
                and not json.loads(last["data"]).get("manual")
                and not any(g.get("proof") for g in self.project._scope().values())
                and json.loads(last["data"]).get("inputs") == identity()
            ):
                reason = "identical"
            if reason:
                current = self.project.check()
                if not current["ready"] and current["blocked"] and self.db.requested() == "run":
                    self.db.frontier(current)
                    self._skip_delivery = reason == "identical"
                    detail = (
                        "已有成果未变化，暂无可派发任务"
                        if self._skip_delivery
                        else "仅未证叶项挂起信息变化，已更新进度，未重复核验"
                    )
                    self.db.event(
                        "partial_unchanged",
                        "system:verifier",
                        detail=detail,
                        source=last["id"],
                        reason=reason,
                        inputs=before.exact if before else identity(),
                    )
                    raise IdleHalt("blocked", detail)
        self.db.event("partial_started", "system:verifier", manual=force)
        if before:
            start_id = self.db.rows("SELECT max(id) AS id FROM events WHERE kind='partial_started'")[0]["id"]
        with self._session("system:verifier") as verifier:
            final = verifier.call("verify.run", partial=True)
        self.db.frontier(final)
        inputs, stamp = (
            partial_schedule.finish(self, before, start_id) if not final.get("ready") else (None, None)
        )
        self.db.event(
            "partial_verified",
            "system:verifier",
            actor="system:verifier",
            actor_type="system",
            role="verifier",
            inputs=inputs or identity(),
            manual=force,
            **({"schedule": stamp} if stamp else {}),
        )
        self._partial_reviewed = not final.get("ready")
        if final.get("ready") and not force and self._next()["ready"]:
            return True
        if final.get("ready") or force:
            raise Halt("paused", "已重验已有成果，原目标仍未完成")
        raise IdleHalt("blocked", "已重验已有成果，原目标仍未完成")

    def _recheck_candidates(self, progress):
        """A local-only pass. Do not enter the scheduler or start an Owner turn."""
        from .recovery import budget_candidates

        with self.db.connect() as conn:
            candidates = budget_candidates(conn, self.db.path, progress)
        ready = {
            t["id"]
            for t in self.project.next()["ready"]
            if t["action"] in ("prove", "compose") and not t.get("premises")
        }
        if not candidates or not candidates.keys() <= ready:
            raise Halt("paused", "候选或前提已变化，请重新检查")
        pending = {j["goal"]: j for j in self.db.pending()}
        for key, (original, base, proof, repair_import) in candidates.items():
            self.control.checkpoint(boundary=True)
            if self.project.base(key) != base:
                raise Halt("paused", "候选或前提已变化，请重新检查")
            job = pending.get(key)
            target = self.project.targets[key]
            if not job or job["state"] != "delivered":
                message = "按委托原稿恢复缩进，重新核验原候选"
                if repair_import:
                    # Restrict the existing interface repair to this one unpublished header.
                    changes = self.project.repair_interfaces(fixed=self.project.targets.keys() - {key})
                    if "removed import Mathlib" not in changes.get(key, ()):
                        raise Halt("paused", "无法安全修复导入，已保留原候选")
                    self.db.event("interface_repaired", "system:verifier", goal=key, changes=changes[key])
                    base = self.project.base(key)
                    message = "已修正导入，重新核验原候选"
                if not job:
                    (job,) = self.db.assign(
                        [
                            dict(
                                goal=key,
                                workspace=target["workspace"],
                                agent="prover:" + key,
                                instruction=message,
                            )
                        ]
                    )
                self._redeliver(job, original, proof, base, [], message)
                job = next(j for j in self.db.pending() if j["id"] == job["id"])
            self._submit(job, self.project.next(), local=True)
            if self.db.rows("SELECT state FROM jobs WHERE id=?", (job["id"],))[0]["state"] == "accepted":
                self.db.event(
                    "issue_handled", "system:scheduler", goal=key, source=key, action="retry", job=job["id"]
                )
        report = self.project.next()
        self.db.frontier(report)
        if report["state"] != "done" or self.db.has_messages(self.control):
            raise Halt("paused", "已重验已有候选，仍有待处理任务")
        self._accept()

    def _accept(self):
        self.db.event("acceptance_started")
        with self._session("system:verifier") as session:
            session.call("verify.run")
        self.control.checkpoint()
        final = self.project.check()
        self.db.frontier(final)
        if final["state"] != "done":
            raise RunError("独立验收后目标仍未通过")
        if self.scope:
            with self._session(self.agents.contact) as contact:
                receipt = contact.call("delivery.show")
                if not receipt["all_proved"]:
                    if receipt.get("reuse_error"):
                        raise Halt("blocked", receipt["reuse_error"])
                    raise RunError("委托清单与当前成果不符，无法完成交付")
        if self.db.messages():
            if not self.delegated and not self._skip_delivery:
                self._direct(final, [])
            return
        for job in self.db.rows("SELECT * FROM jobs WHERE state='awaiting_review'"):
            self.db.job(job, "accepted", job["detail"], **acceptance_fields(self.project, job["goal"]))
        if self.layered:
            management_log(self.db, verified=self.project.load_plan())
        self.db.event(
            "verified",
            "system:verifier",
            goal=self.project.goal,
            actor="system:verifier",
            actor_type="system",
            role="verifier",
        )
        fixed = set(self.config.get("fixed", []))
        scope = "预设" if set(self.project.targets) <= fixed else "本轮拟定的"
        if not self.project.targets:
            raise Halt("completed", "已有声明已按原计划重新核验")
        raise Halt("completed", scope + " Lean 声明已通过核验、实际引用和下游检查")

    def _cycle(self):
        # A failed package restore must not start an Owner delivery turn either.
        self._skip_delivery = bool(latest(self.db, "start").get("recheck"))
        self._open()
        self.control.checkpoint(boundary=not self.db.pending())
        self.project.restore_packages(self.db.home)
        if not self._skip_delivery:
            self.project.warm_committed(
                self.queue, self.db.event, lambda: self.control.checkpoint(boundary=True)
            )
        if self._skip_delivery:
            progress = self.db.info()["progress"]
            if progress.get("state") == "done":
                from .recovery import can_recheck

                with self.db.connect() as conn:
                    allowed = can_recheck(conn, self.db.path, progress)
                if not allowed or not self.scope or self.project.next()["state"] != "done":
                    raise Halt("paused", "成果或委托已变化，请重新检查")
                self._accept()
            elif progress.get("ready"):
                self._recheck_candidates(progress)
            else:
                self._partial(force=True)
            raise Halt("paused", "重验完成，还有待处理消息")
        while True:
            try:
                return self._work()
            except (Halt, CallerError) as exc:
                error = exc.__cause__ if isinstance(exc, Halt) else exc
                if not isinstance(error, CallerError) or not self._review_caller(error):
                    raise

    def _work(self):
        self._recover_callers()
        # Reconcile every checkpoint before scheduling new checks. A commit
        # may already be durable even if none of the SQL acknowledgements are.
        for job in self.db.pending():
            if job["state"] != "applying" or self._recover_submission(job):
                continue
            entry = self.db.rows(
                """SELECT data FROM events WHERE kind='applying'
                                    AND json_extract(data,'$.job')=? ORDER BY id DESC LIMIT 1""",
                (job["id"],),
            )
            result = job["result"]
            if result.get("joint") or entry and json.loads(entry[0]["data"]).get("checkpoint"):
                if result.get("condition_key") and result.get("premises"):
                    self.db.job(
                        job, "conditional", "恢复条件证明", premises=result["premises"], recovered=True
                    )
                else:
                    self.db.job(
                        job, "delivered", "恢复联合核验候选", joint=result.get("joint"), recovered=True
                    )
        if self.delegated and not self.scope:
            self._owner("intake")
        if self.scope:
            materialize(self.db, self.project, self.scope)
        self._restore_branches()
        self._prepare_trial()
        while True:
            self.control.checkpoint()
            report = self._advance()
            self.control.checkpoint(boundary=True)
            pending = self.db.pending()
            if pending:
                job = pending[0]
                if self._recover_submission(job):
                    continue
                if job["state"] == "applying":
                    self.db.job(job, "assigned", "外部交接中断，请原执行者重新提交")
                raise Halt("paused", f"等待 {job['agent']} 提交 {job['goal']} 或由 Manager 交回分工")
            if self.delegated and self.db.messages():
                self._owner("steering")
                continue
            if report["state"] == "done":
                if self.db.messages():
                    if not self.delegated:
                        self._direct(report, [])
                    continue
                self._accept()
                continue
            held = {j["goal"] for j in self.db.conditions()}
            ready = [
                t
                for t in report["ready"]
                if t["id"] not in held
                and t["action"] in ("split", "compose", "prove", "verify", "replan")
                and self.failures.get(t["id"], 0) < self.config["attempts"]
            ]
            verify = next((t for t in ready if t["action"] == "verify"), None)
            if verify:
                workspace = verify["target"].split("#", 1)[0]
                with self._session("system:verifier") as session:
                    session.call("verify.run", workspace=workspace)
                if self._next() == report:
                    raise Halt("blocked", f"工作区 {workspace} 重验后仍无进展")
                continue
            if not ready:
                if self._rescue_fixed(report):
                    continue
                exhausted = ", ".join(self.failures)
                detail = f"本次尝试次数已用尽 {exhausted}" if exhausted else "当前范围内无可领取任务"
                if report["ready"] and not exhausted:
                    task = report["ready"][0]
                    detail = f"需检查已有声明 {task['id']} {task['action']} {task.get('reason', '')}"
                if not report["ready"] and report["blocked"]:
                    if self._continue_idle() or self._return_idle_wait():
                        continue
                    if self.scope and self._partial():
                        continue
                    raise IdleHalt("blocked", detail)
                raise Halt("paused", detail)
            self._direct(report, ready)

    def run(self):
        self._partial_reviewed = False
        idle = False
        self.db.state("running", pid=os.getpid())
        stopped = threading.Event()
        observer = threading.Thread(
            target=self._observe, args=(stopped,), name="tenon-resources", daemon=True
        )
        observer.start()
        try:
            try:
                try:
                    # Only the worker which acquired the run may suspend admission.
                    # Offline reviews also use the planning loop, without a PID.
                    self.db.inbox_window = InboxWindow(self.db, self.control)
                    self._cycle()
                except CallerError as exc:
                    self._caller_blocked(exc)
                except (DependencyError, VerificationLimit) as exc:
                    # A resource failure gives no verdict and must not trigger delivery.
                    self.control.checkpoint()
                    if isinstance(exc, VerificationLimit):
                        raise Halt("paused", f"核验受阻，已保留进度。{exc}") from exc
                    raise Halt("blocked", str(exc)) from exc
            except Halt as exc:
                if (
                    not self._skip_delivery
                    and self.delegated
                    and self.scope
                    and exc.state in ("completed", "blocked")
                ):
                    self._deliver()
                    self.control.checkpoint(boundary=True)
                    if self.db.messages():
                        self._owner("steering")
                raise
        except Halt as exc:
            idle = isinstance(exc, IdleHalt)
            state, detail = exc.state, str(exc)
            if state == "blocked" and not idle:
                state = "paused"
        except JournalBusy as exc:
            state, detail = "paused", journal_diagnostic(exc)
        except OutputDeferred:
            state = "stopped" if self.control.poll() == "stop" else "paused"
            detail = "模型回复格式异常，进度已保留。请检查模型设置后继续。"
        except (ProofError, CodexError, RunError, OSError, ValueError) as exc:
            if isinstance(exc, BudgetExhausted):
                self.db.event("budget_exhausted", reason=str(exc))
            request = self.control.poll()
            if request in ("pause", "stop"):
                state, detail = ("paused" if request == "pause" else "stopped"), "按请求中断"
            elif isinstance(exc, CredentialError):
                state, detail = "paused", exc.message
            elif isinstance(exc, CodexError) and exc.category == "usage_limit":
                state, detail = "paused", "模型服务额度受限，请检查服务商余额或用量限制后继续。"
            else:
                state = "paused" if isinstance(exc, RunError) else "failed"
                detail = str(exc)[-4500:]
        finally:
            stopped.set()
            observer.join(timeout=1)
            self.agents.close()
            guard = self.db.inbox_window
            self.db.inbox_window = None
            self._last_readings = readings(self.queue.lean_snapshot())
            if guard and guard.windows:
                self._last_readings.update(inbox_windows=guard.windows, inbox_wait_ms=guard.wait_ms)
        if idle:
            state, detail = self._idle_state(detail)
        self._finish_state(state, detail)

    def _idle_state(self, detail):
        from .blocked import autonomous_frontier
        from .stagnation import assess

        stats = assess(self.db, self.project)
        try:
            eligible = (
                not self.db.pending() and not self.db.messages()
                and not self.project.reopened_scopes and not self.route_wait
                and self.control.poll() == "run"
                and autonomous_frontier(self.db, self.project, self.fixed, facts=stats)
            )
        except (RunError, ProofError, OSError, ValueError):
            eligible = False
        stalled = bool(eligible and stats["prolonged"])
        reason = "prolonged" if stalled else "no_action" if eligible else "waiting"
        self._review_trace("idle", reason=reason, work_ms=stats["work_ms"], attempts=stats["attempts"],
                           protected=stats.get("protected_holds", 0), direct=stats.get("direct_holds", 0))
        self.db.event("stall_assessed", "system:scheduler", eligible=bool(eligible), reason=reason, **stats)
        if not eligible:
            if stats.get("hidden_tasks"):
                return "paused", f"上级任务受阻，{stats['hidden_tasks']} 个子任务暂时无法调度。" + detail
            if stats.get("direct_holds"):
                return "paused", (
                    f"调度复查后无可执行操作。{stats['direct_holds']} 项直接等待中，"
                    f"{stats['protected_holds']} 项不满足自主复查条件，"
                    f"{stats['operational_holds']} 项涉及工程、资源或调度等待。"
                    "本次不判定为长期无进展。" + detail
                )
            return "paused", "仍有待处理的依赖、调度或人工事项。" + detail
        if not stats["prolonged"]:
            return "paused", "调度复查后无可执行操作，未达到持续无进展门槛。" + detail
        return "blocked", (
            f"距上次实质进展已累计有效尝试 {stats['work_ms'] // 60000} 分钟，"
            f"{stats['attempts']} 个不同候选未通过核验。" + detail
        )

    def _finish_state(self, state, detail):
        sample = getattr(self, "_last_readings", None)
        if state == "blocked" or (state == "paused" and getattr(self, "_partial_reviewed", False)):
            boundary = dict(epoch=secrets.token_hex(16), staged=False)
            if getattr(self, "_partial_reviewed", False):
                # Only a newly successful partial audit may stage an answered negative
                # before the checkpoint. Never synthesize one from a scheduling hint.
                from .proof import write

                try:
                    receipt = delivery(self.db)
                    if receipt["all_answered"] and receipt["counts"].get("refuted"):
                        state = "paused"
                        detail = "全部交付项已判定，含已核验的否定，原目标未通过整体验收。"
                        receipt.update(state=state, accepted=False, delivery_epoch=boundary["epoch"])
                        boundary.update(fingerprint=receipt["fingerprint"], counts=receipt["counts"])
                        write(self.db.path / "delivery.json", json.dumps(receipt, ensure_ascii=False))
                        boundary["staged"] = True
                except (RunError, ProofError, OSError, ValueError, KeyError, TypeError) as exc:
                    boundary["deferred"] = type(exc).__name__
            self.db.state(state, detail, delivery_record=boundary, resource_sample=sample)
            return
        if state == "completed":
            # Publish the verified receipt before announcing completion. The full
            # review is produced later, after checkpointing, which can take minutes.
            from .proof import write

            try:
                receipt = delivery(self.db)
                if receipt["all_proved"]:
                    receipt.update(state=state, accepted=True)
                    write(self.db.path / "delivery.json", json.dumps(receipt, ensure_ascii=False))
            except (RunError, ProofError, OSError, ValueError, KeyError, TypeError) as exc:
                self.db.event("delivery_export_deferred", reason=str(exc))
        self.db.state(state, detail, resource_sample=sample)

    def chat(self, message, *, files=None):
        """Read-only contact with this run's Owner or Manager while idle."""
        if not message.strip() and not files:
            raise RunError("消息不能为空")
        if files and not self.delegated:
            raise RunError("对话附件只可发送给受托 Owner")
        info = self.db.info()
        payload = dict(
            state=info["state"],
            detail=info["detail"],
            progress=info["progress"],
            recent=self._recent(),
            decisions=self.db.decisions(),
            message=message,
        )
        name = self.agents.contact
        if self.delegated:
            payload.update(scope=self.scope, delivery=bounded_result("delivery.show", delivery(self.db)))
            refs = owner_messages(self.db.project, self.config, [{"text": message}])[0].get("claims")
            if refs:
                payload["claims"] = refs
            if files:
                payload["files"] = files
        request = (
            f"你是本轮 {name}。请简短回答，仅读以下本轮记录。本次对话只读，"
            "不能更改任务、发起操作或声称已执行用户要求。\n"
            + (OWNER_CHAT_GUIDE if self.delegated else "")
            + encode(payload),
            ANSWER,
        )
        try:
            text = message_of(self.agents.turn(name, "chat", request, chat=True))
            number = self.db.send(message, files=files)
            pending = [{"id": number}]
            self.db.reply(pending, text, agent=name)
            return text
        finally:
            self.agents.close()


def _check_plan_task(db, config, key):
    """An operator may restore an open scope without unblocking any of its callers."""
    project = ProofProject.open(db.project, recover=False, background_cache=db.background_cache)
    plan = project.load_plan()
    if (
        config.get("management") != "layered"
        or key in config.get("fixed", ())
        or key not in managed_scopes(plan, project.goal)
        or key in plan.detached
        or plan.states[key] == "done"
        or plan.items[key].get("blocked")
        or project.targets.get(key, {}).get("refutes")
        or key in project.refutations(plan)
        or any(row["goal"] == key for row in db.pending() + db.conditions())
    ):
        raise RunError("仅可恢复当前计划中未结案、无自身阻塞且未派工的 Manager 分支")


def launch(db, extra_turns=0, *, fresh=False, fresh_task=None, plan_task=None, recheck=False):
    """Handoff the single-writer lock and return without owning the child."""
    from .session_keys import worker_input

    with connections.route_guard(db.home), db.lock() as fd:
        info = db.info()
        config = info["config"]
        if recheck:
            from .recovery import can_recheck

            with db.connect() as conn:
                allowed = can_recheck(conn, db.path, info["progress"])
            if (
                info["state"] not in ("blocked", "paused")
                or not mandate(db)
                or not allowed
                or fresh
                or fresh_task
                or plan_task
                or extra_turns
            ):
                raise RunError("当前没有可单独重验的候选或成果")
        else:
            connections.require_active(db.home, config.get("model"), config.get("role_models"), ready=True)
        if info["state"] in ("completed", "stopped"):
            raise RunError("本轮已结束，启动新一轮请用 start")
        require_ok(inspect_run(db, repair=True))
        if plan_task is not None:
            _check_plan_task(db, config, plan_task)
        db.start(
            extra_turns=extra_turns, fresh=fresh, fresh_task=fresh_task, plan_task=plan_task, recheck=recheck
        )
        inherited = {"TENON_BACKGROUND_CACHE", "TENON_PRACTICE", "TENON_FEEDBACK_HOME"}
        env = {
            k: v
            for k, v in worker_environment().items()
            if (not k.upper().startswith("TENON_") or k in inherited)
            and k not in ("LEAN_PATH", "LEAN_SRC_PATH", "PYTHONPATH")
        }
        # The desktop interpreter omits the working directory from sys.path.
        # Pass only this core, never a path supplied by the project.
        if env.get("PYTHONSAFEPATH"):
            env["PYTHONPATH"] = str(Path(__file__).resolve().parents[1])
        try:
            with (
                (db.path / "supervisor.log").open("ab") as log,
                handoff(fd) as (child_fd, options),
                worker_input(None if recheck else db.home) as source,
            ):
                command = [
                    sys.executable,
                    "-B",
                    "-X",
                    "utf8",
                    "-m",
                    "tenon_runtime.runtime",
                    str(db.path),
                    str(child_fd),
                ]
                if db.home != db.path.parent.parent:
                    command.append(str(db.home))
                return subprocess.Popen(
                    command,
                    cwd=Path(__file__).resolve().parents[1],
                    env=env,
                    stdin=source,
                    creationflags=BACKGROUND_FLAGS,
                    stdout=log,
                    stderr=log,
                    start_new_session=True,
                    **options,
                )
        except OSError as exc:
            db.state("failed", str(exc))
            raise


def supervise(path, fd, home=None):
    if not os.path.samestat(os.fstat(fd), (path / "owner.lock").stat()):
        raise RunError("无效的运行锁")
    os.set_inheritable(fd, False)
    journal = Journal(path, home=home)
    stop_sampling = None
    try:
        supervisor = Supervisor(journal, launched=True)
        if supervisor.config.get("evaluate_on_completion"):
            try:
                from .assessment import start_sampling

                stop_sampling = start_sampling(journal)
            except Exception as exc:
                print(f"资源采样不可用 ({type(exc).__name__})", file=sys.stderr)
        for sig in (signal.SIGTERM, signal.SIGINT):
            signal.signal(sig, lambda *_: supervisor.control.signal.set())
        if not journal.rows(
            """SELECT 1 FROM events WHERE kind='checkpoint'
                               AND json_extract(data,'$.id')=? LIMIT 1""",
            (journal.id,),
        ):
            auto_checkpoint(journal)
        supervisor.run()
    except Exception as exc:
        detail = (
            journal_diagnostic(exc)
            if isinstance(exc, sqlite3.Error)
            else f"{type(exc).__name__}，详见本轮 supervisor.log"
        )
        journal.state("paused" if isinstance(exc, JournalBusy) else "failed", detail)
        raise
    finally:
        try:
            if stop_sampling:
                try:
                    stop_sampling()
                except Exception as exc:
                    print(f"资源采样未完成 ({type(exc).__name__})", file=sys.stderr)
            auto_checkpoint(journal)
            save_review(journal, finish=True)
        finally:
            os.close(fd)


if __name__ == "__main__":
    from .session_keys import receive

    receive(sys.stdin.buffer)
    supervise(Path(sys.argv[1]), received(int(sys.argv[2])), Path(sys.argv[3]) if len(sys.argv) > 3 else None)
