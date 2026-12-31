"""Shared-workspace tool scheduling and name conflicts."""

from collections import defaultdict, deque
from contextlib import ExitStack, contextmanager
import os
from threading import Condition, Lock, get_ident
from time import monotonic

from .declarations import ProofError, file_key, module_imports, module_name, names_for, outputs, reservations
from .lean import LeanTools, _files
from .lean_index import parse_module
from .proof import _DownstreamLimit
from .slots import MAX_SLOTS
from .state import _task_id, encode, proposes_modules


CHECKPOINT_LIMIT = 8
EARLY_PROOFS = 2


def proof_family(plan, key, direct=False):
    """Only pass IDs. The journal decides availability at model admission."""
    if key not in plan.goals or key in plan.detached:
        return set(), set()
    if direct:
        return plan.goals.keys() - plan.detached - {key}, set()
    inputs = set(plan.premises(key))
    preferred = inputs.copy()
    for child in inputs:
        preferred.update(plan.parents.get(child, ()))
    preferred.discard(key)
    related = preferred.copy()
    for parent in plan.parents.get(key, ()):
        if plan.items[parent].get("kind") != "group":
            related.update(plan.premises(parent))
    related.discard(key)
    return related, preferred


def proof_groups(ready, fixed, plan):
    """Spread first attempts across branches. Extra work can always fill a slot."""
    groups = {}
    occupied = set()
    for t in ready:
        key = t["id"]
        if key not in fixed or t.get("revising") or t["action"] not in ("prove", "compose"):
            continue
        parents = [p for p in t.get("parents", ()) if plan.items[p].get("kind") != "group"]
        shared = next((c for c in t.get("children", ()) if len(plan.parents.get(c, ())) > 1), None)
        group = key if len(parents) > 1 else shared or next(iter(parents), key)
        if t.get("premises"):
            # Give ready imports and ongoing conversations a head start.
            priority = 4 + int(len(t["premises"]) > 1)
        else:
            priority = 1 if len(parents) > 1 or t.get("children") else 2 + int(group in occupied)
            occupied.add(group)
        groups[key] = (group, priority)
    return groups


def next_limit(current, size, *, failed, isolated=False, ceiling=CHECKPOINT_LIMIT):
    """Shrink after a proof failure. An isolated success is not evidence for growth."""
    if failed:
        return max(1, size // 2)
    return current if isolated else min(current + 1, ceiling)


def closed_claims(waiting, workspaces):
    """Yield locally closed candidates in dependency order.

    Inputs are *outstanding* direct premises, including leaves without candidates.
    A missing premise or a cycle cannot enter the closure. Only a published
    proof can be consumed from a different Lake workspace.
    """
    remaining, consumers = {}, defaultdict(list)
    for key, dependencies in waiting.items():
        deps = set(dependencies)
        remaining[key] = len(deps)
        for child in deps:
            if workspaces.get(child) == workspaces[key]:
                consumers[child].append(key)
    ready = deque(k for k in waiting if not remaining[k])
    while ready:
        key = ready.popleft()
        yield key, consumers[key]
        for parent in consumers[key]:
            remaining[parent] -= 1
            if not remaining[parent]:
                ready.append(parent)


def checkpoint_batch(waiting, parents, workspaces, *, boundaries=(), limit=CHECKPOINT_LIMIT, flush=False):
    """Return logical closure and one dependency-ordered publication batch."""
    closed, groups, consumers = [], defaultdict(list), {}
    for key, users in closed_claims(waiting, workspaces):
        closed.append(key)
        groups[workspaces[key]].append(key)
        consumers[key] = users
    # A consumer without a compatible parked proof needs an importable file.
    for name, keys in groups.items():
        reason = ""
        for key in keys:
            users = parents.get(key, ())
            if not users or key in boundaries:
                reason = "scope"
            elif len(users) > 1:
                reason = "shared"
            elif not consumers[key]:
                reason = "import"
            if reason:
                break
        size = limit.get(name, CHECKPOINT_LIMIT) if isinstance(limit, dict) else limit
        if reason or len(keys) >= size or flush:
            return closed, keys[:size], reason or ("limit" if len(keys) >= size else "idle")
    return closed, [], ""


class ToolQueue:
    """Workers read together. Only snapshot capture and publication need a writer."""

    def __init__(self, lean_slots=0):
        self.condition = Condition()
        self.active = 0
        self.writer = None
        self.pressure = _DownstreamLimit()
        self._sampling = Lock()
        self._automatic = 2
        self._ceiling = min(4, max(2, (os.cpu_count() or 4) // 2))
        self._change = self._demand = monotonic()
        self._slots = self._limit = self._reason = None
        self._idle = []
        self._running = {}
        self._pending = {}
        self._waits = deque(maxlen=128)
        self._closing = set()
        self.configure_lean(lean_slots)

    def lean_snapshot(self):
        with self.condition:
            running = [task for task, count, _ in self._running.values() for _ in range(count)]
            waits = sorted(self._waits)
            return dict(
                **self.pressure.capacity,
                queue_samples=len(waits),
                queue_p50_ms=waits[(len(waits) - 1) // 2] if waits else None,
                queue_p95_ms=waits[(len(waits) * 95 - 1) // 100] if waits else None,
                lean_slots=self._slots,
                limit=self._limit,
                active=len(running),
                running=running,
                waiting=list(self._pending.values()),
                verifying=any(owner for _, _, owner in self._running.values()),
                pressure=self.pressure.workers < 3,
                reason=self._reason,
            )

    def _take(self, key, retiring, reason):
        # Prefer a warm hit, then an empty slot. Evict failed drafts last, LRU on ties.
        def rank(old):
            if not old:
                return 1
            if key and old[0] is key[0]:
                return 0
            return 3 if getattr(old[0], "keep_failed", False) is True else 2

        previous = self._idle.pop(min(range(len(self._idle)), key=lambda i: rank(self._idle[i])))
        if previous and previous != key:
            if key and previous[0] is key[0]:
                reason = "document_switch"
                if isinstance(key[1], tuple) and key[1][-1:] == ("type",):
                    reason = "lookup_switch"
            retiring.append((previous[0], reason))
            self._closing.add(id(previous[0]))

    def _resize(self, retiring):
        free = max(0, self._limit - sum(n for _, n, _ in self._running.values()))
        while len(self._idle) > free:
            pressure = self.pressure.workers < min(self._slots or 3, 3)
            self._take(None, retiring, "pressure" if pressure else "limit")
        self._idle.extend([None] * (free - len(self._idle)))
        self.condition.notify_all()

    def _retire(self, editors):
        # Closing a child may block. Never hold the queue lock, or allow a
        # victim to reopen the next document until the close is complete.
        if editors:
            try:
                with ExitStack() as stack:
                    for editor, reason in editors:
                        if isinstance(editor, LeanTools):
                            stack.callback(editor.close, reason=reason)
                        else:
                            stack.callback(editor.close)
            finally:
                with self.condition:
                    self._closing.difference_update(id(editor) for editor, _ in editors)
                    self.condition.notify_all()

    def configure_lean(self, lean_slots):
        if type(lean_slots) is not int or not 0 <= lean_slots <= MAX_SLOTS:
            raise ValueError(f"Lean 并发数应为 0（自动）或 1–{MAX_SLOTS}")
        self._adjust(lean_slots)

    def sample_lean(self):
        """Share one throttled pressure sample across admission, monitoring and long commands."""
        if self._sampling.acquire(blocking=False):
            try:
                sampled = self.pressure.sample()
            finally:
                self._sampling.release()
            if sampled:
                self._adjust()

    def _adjust(self, slots=None):
        retiring = []
        with self.condition:
            now = monotonic()
            before = self._slots, self._limit, self._reason
            if slots is not None:
                if slots == self._slots:
                    return
                self._slots = slots
                self._automatic, self._change = 2, now
            guard = self.pressure
            if self._pending:
                self._demand = now
            ceiling = min(self._ceiling, guard.capacity.get("auto_cap", self._ceiling))
            if not self._slots:
                self._automatic = min(self._automatic, ceiling)
                if guard.workers < 3:
                    self._automatic = min(guard.workers, self._automatic)
                    self._change = now
                elif self._automatic > 2 and (now - self._demand >= 60 or guard.level != 1):
                    self._automatic = 2
                    self._change = now
                elif (
                    guard.stable
                    and self._pending
                    and now - self._change >= 15
                    and self._automatic < ceiling
                ):
                    self._automatic += 1
                    self._change = now
                elif self._automatic == 1 and guard.stable and ceiling >= 2:
                    self._automatic = 2
                    self._change = now
            requested = self._slots or self._automatic
            self._limit = min(requested, guard.workers) if guard.workers < 3 else requested
            self._reason = (
                "内存压力保护"
                if guard.workers < 3 and self._slots != 1
                else "资源配额限制"
                if not self._slots and ceiling < 2
                else "队列繁忙"
                if not self._slots and self._automatic > 2
                else None
            )
            if before == (self._slots, self._limit, self._reason):
                return
            self._resize(retiring)
        self._retire(retiring)

    @contextmanager
    def read(self):
        self._enter_read()
        try:
            yield
        finally:
            self._leave_read()

    def _enter_read(self):
        with self.condition:
            self.condition.wait_for(lambda: self.writer is None)
            self.active += 1

    def _leave_read(self):
        with self.condition:
            self.active -= 1
            self.condition.notify_all()

    def forget(self, editor):
        """An ended session has already closed its editor. Return a genuinely empty slot."""
        with self.condition:
            for i, old in enumerate(self._idle):
                if old and old[0] is editor:
                    self._idle[i] = None

    @contextmanager
    def lean(self, *, task=None, editor=None, document=None, verifier=False, workers=1, timing=None):
        """One FIFO for live Lean work. Nested verification reuses the build
        slot, borrowing only *immediately* free slots for additional callers."""
        if type(workers) is not int or workers < 1:
            raise ValueError("Lean 请求至少需要一个名额")
        start = monotonic()
        self.sample_lean()
        ticket, retiring = object(), []
        owner = get_ident() if verifier else None
        key = (editor, document) if editor is not None else None
        task = _task_id.get() or task or "system:verifier"
        if timing is None:
            timing = {}

        def elapsed(field, seconds):
            # A single tool call may verify several workspaces or retry a lookup.
            timing[field] = timing.get(field, 0) + round(seconds * 1000)

        def ready():
            return self._idle and next(iter(self._pending)) is ticket and id(editor) not in self._closing

        try:
            with self.condition:
                state = self.lean_snapshot()
                timing.update(
                    lean_ahead=len(self._pending),
                    lean_busy=state["active"],
                    lean_limit=state["limit"],
                    lean_verifying=state["verifying"],
                )
                parent = next(
                    (name for name, _, current in self._running.values() if owner and current == owner), None
                )
                nested = parent is not None
                if not nested:
                    self._pending[ticket] = task
                    self.condition.notify_all()
                    self.condition.wait_for(ready)
                    del self._pending[ticket]
                needed = 0 if nested else 1
                count = needed if self._pending else min(len(self._idle), needed + workers - 1)
                if verifier and count > needed:
                    # A speculative speedup is not worth losing a warm failed draft.
                    available = sum(
                        not entry or getattr(entry[0], "keep_failed", False) is not True
                        for entry in self._idle
                    )
                    count = max(needed, min(count, available))
                timing["lean_shared"] = not verifier and any(v for _, _, v in self._running.values())
                for _ in range(count):
                    self._take(key, retiring, "verification" if verifier else "capacity")
                if count:
                    self._running[ticket] = parent or task, count, owner
                admitted = monotonic()
                if not nested:
                    self._waits.append(round(1000 * (admitted - start)))
                self.condition.notify_all()
            self._retire(retiring)
            acquired = monotonic()
            elapsed("lean_wait_ms", acquired - start)
            elapsed("lean_queue_ms", admitted - start)
            elapsed("lean_close_ms", acquired - admitted)
            try:
                yield count + int(nested)
            finally:
                elapsed("lean_hold_ms", monotonic() - acquired)
        finally:
            retiring = []
            with self.condition:
                self._pending.pop(ticket, None)
                if self._running.pop(ticket, None):
                    self._idle.append(key)
                self._resize(retiring)
            self._retire(retiring)

    @contextmanager
    def checking(self, editor=None, document=None, *, timing=None):
        """Wait for a Lean slot without holding the project read lock."""
        self._leave_read()
        if timing is None:
            timing = {}
        try:
            with self.lean(editor=editor, document=document, timing=timing):
                yield timing["lean_wait_ms"]
        finally:
            released = monotonic()
            self._enter_read()
            timing["lean_relock_ms"] = round((monotonic() - released) * 1000)

    def _acquire(self):
        with self.condition:
            self.condition.wait_for(lambda: self.writer is None)
            self.writer = get_ident()
            self.condition.wait_for(lambda: not self.active)

    def _release(self):
        with self.condition:
            if self.writer != get_ident():
                raise RuntimeError("not the project writer")
            self.writer = None
            self.condition.notify_all()

    @contextmanager
    def commit(self):
        self._acquire()
        try:
            yield
        finally:
            self._release()

    @contextmanager
    def compiling(self):
        """Release the project writer, retaining the build slot already granted."""
        self._release()
        try:
            yield
        finally:
            self._acquire()

    @contextmanager
    def detached(self, *, task=None, timing=None):
        """Never wait for Lean while holding the publication lock or vice versa."""
        self._release()
        try:
            with self.lean(task=task, verifier=True, timing=timing):
                yield
        finally:
            self._acquire()


def imports(target):
    return set().union(*(module_imports(part["header"]) for part in outputs(target)))


def proposal_peer(proposal, job):
    """The delivery transaction froze this cohort. A vote cannot extend it."""
    return (
        job["workspace"] == proposal["workspace"]
        and not job.get("wait_for_job")
        and (
            job["id"] <= proposal["result"].get("peers", proposal["id"])
            or bool(proposal.get("batch") and job.get("batch") == proposal["batch"])
        )
    )


def proposal_interfaces(project, pending, cache=None):
    """Overlay unpublished reservations for scheduling only, never for reuse."""
    proposed = {}
    live = set()
    for job in pending:
        result = job.get("result")
        if job["state"] == "assigned" or not result or not proposes_modules(result):
            continue
        key, ident = job["goal"], job["id"]
        live.add(ident)
        target = project.targets.get(key)
        if not target:
            proposed[key] = dict(workspace=job["workspace"], _uncertain=True)
            continue
        # Reused signatures come from the published plan. A rebind or a
        # withdrawal invalidates them even when this candidate did not change.
        reuse = result.get("reuse", ())
        version = (
            job.get("updated"),
            encode(target),
            encode(result["modules"]),
            encode(reuse),
            project.plan.stat().st_mtime_ns if reuse else None,
        )
        if cache is not None and ident in cache and cache[ident][0] == version:
            proposed[key] = cache[ident][1]
            continue
        try:
            expanded = project.extended(key, result["modules"], reuse)
            # Packing retires private paths at publication, not before arbitration.
            if expanded.get("packed"):
                expanded = dict(expanded, modules=[*expanded["modules"], *result["modules"]])
        except (ProofError, KeyError, ValueError, TypeError):
            # Only the writer can reject a malformed or stale proposal.
            expanded = dict(target, _uncertain=True)
        proposed[key] = expanded
        if cache is not None:
            cache[ident] = version, expanded
    if cache is not None:
        for ident in cache.keys() - live:
            del cache[ident]
    return proposed


def _collisions(incoming, pending, allowed, *, batch):
    """Check each new goal against live reservations and, for a batch, its peers.

    A handed-off task can have left the ready frontier. Never use today's
    frontier to revoke an import between two previously admitted tasks.
    """

    def interface(goal, target):
        ws = target["workspace"]
        if target.get("_uncertain"):
            return goal, ws, set(), set(), set(), True
        exports = {module_name(p["file"]) for p in outputs(target)}
        implicit = imports(target) - allowed.get((ws, target.get("decl")), set())
        return goal, ws, reservations(target), exports, implicit, False

    active = [interface(k, t) for k, t in pending]
    for key, target in incoming:
        item = interface(key, target)
        _, ws, names, exports, implicit, _ = item
        for other, workspace, held, provides, needs, uncertain in active:
            if ws != workspace:
                continue
            common = names & held
            if uncertain:
                kind, resource = "legacy", "辅助声明接口"
            elif common:
                kind, resource = min(common)
            elif missing := (implicit & provides) | (needs & exports):
                kind, resource = "import", min(missing)
            else:
                continue
            yield key, other, kind, resource
            break
        if batch:
            active.append(item)


def independent(targets, *, allowed=None):
    """Check the entire publication batch, including implicit imports."""
    return not any(_collisions(enumerate(targets), (), allowed or {}, batch=True))


def dispatch_conflicts(targets, ready, goals, pending, *, batch=True, proposed=None):
    proposed = proposed or {}
    active = {j["goal"] for j in pending}
    relevant = active.union(goals)
    allowed = {
        (targets[t["id"]]["workspace"], targets[t["id"]]["decl"]): {
            module_name(m["file"]) for m in t["inputs"]
        }
        for t in ready
        if t.get("premises") and t["id"] in relevant and t["id"] in targets
    }
    return _collisions(
        ((k, targets[k]) for k in goals if k in targets),
        (
            (k, proposed.get(k) or targets[k])
            for k in (j["goal"] for j in pending)
            if k in proposed or k in targets
        ),
        allowed,
        batch=batch,
    )


def source_names(project, workspace):
    """Include existing local source, even if it predates this run's targets."""
    root = project._workspace(workspace)
    names = set()
    for path in _files(root, "project"):
        relative = path.relative_to(root)
        file = relative.as_posix()
        names.add(file_key(file))
        for block in parse_module(module_name(file), path.read_text(encoding="utf8"), {}):
            if not block["_private"]:
                names.update(names_for(dict(file=file, decl=block["name"])))
    return names


def conflicts(project, jobs):
    """Return one contested set at a time. A verdict invalidates whole candidates."""
    # Draft helpers on a handoff are neither imports nor proposed names.
    jobs = [j for j in jobs if j["result"].get("proof", "").strip()]
    pending, reserved = {}, {}
    for job in jobs:
        modules = job["result"].get("modules", [])
        if not modules:
            continue
        workspace = job["workspace"]
        if workspace not in reserved:
            busy = source_names(project, workspace)
            for target in project.targets.values():
                if target["workspace"] == workspace:
                    busy.update(reservations(target))
            reserved[workspace] = busy
        for part in modules:
            for name in sorted(names_for(part)):
                pending.setdefault((workspace, name), []).append(job)
    for (workspace, name), group in pending.items():
        if name in reserved[workspace] or len(group) > 1:
            return name, group, name in reserved[workspace]
    # A late proposal must not introduce an implicit dependency on a peer
    # which happened to submit first. Reissue it after the producer commits.
    if len(jobs) > 1 and pending:
        proposed = []
        for j in jobs:
            result = j["result"]
            try:
                target = project.extended(j["goal"], result.get("modules", ()), result.get("reuse", ()))
            except ProofError:
                # A stale reuse is not an import contract. The normal single
                # submission path will reject it without aborting its peers.
                continue
            proposed.append((j, target))
        for j, target in proposed:
            for other, producer in proposed:
                if j is other or j["workspace"] != other["workspace"]:
                    continue
                required = imports(target) & {module_name(p["file"]) for p in outputs(producer)}
                if required:
                    return ("import", min(required)), [j], True
    return None
