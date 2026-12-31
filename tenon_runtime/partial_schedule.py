"""Elide only previously completed, unchanged idle checks. Never certify an outcome."""

from dataclasses import dataclass
from hashlib import sha256
from graphlib import TopologicalSorter
import json
import os
import re
import sqlite3

from tenon.caller_env import caller_command
from tenon.kernel_gate import revision
from tenon.store import Store, digest
from .declarations import caller_source
from .partial_sources import external
from .proof import LOGS, PENDING, ProofError, _proof_lock, inside
from .scope import document
from .state import RunError

_INCOMPLETE = (
    OSError,
    ValueError,
    KeyError,
    AttributeError,
    TypeError,
    IndexError,
    ImportError,
    RunError,
    ProofError,
    RecursionError,
    sqlite3.Error,
)
_SYSTEM = "system:verifier"
# Scanning a local Lean installation takes more time than a small caller batch.
# A small or fast audit should stick to ordinary verification.
_MIN_CALLERS = 16


def _hash(value):
    # Preserve action order and child order. Do not canonicalize lists as sets.
    return sha256(json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()


def _digest(value):
    return isinstance(value, str) and re.fullmatch("[a-f0-9]{64}", value) is not None


def project_plan(plan, root, targets, callers):
    """Normalize only a hold on a still-unbound leaf outside the audited DAG."""
    scope = plan.view(root)["goals"]
    done = {k: v for k, v in scope.items() if v["state"] == "done"}
    if any(
        g.get("proof") and g["state"] in ("verify", "mismatch", "repair", "connect") for g in scope.values()
    ):
        return None
    if any(child not in done for g in done.values() for child in g.get("children", ())):
        return None
    refuted = {t.get("refutes") for t in targets.values()}
    affected = {
        k
        for k, g in scope.items()
        if k not in done
        and k in plan.goals
        and k != root
        and g["state"] in ("prove", "split", "blocked")
        and not g.get("children")
        and not g.get("routes")
        and not g.get("retired")
        and "proof" not in g
        and g.get("kind") != "group"
        and k not in plan.detached
        and k not in plan.retired
        and k not in refuted
        and not targets.get(k, {}).get("refutes")
        and k + "-refutation" not in targets
    }
    normalized = []
    for k, original in plan.data["goals"].items():
        g = dict(original)
        if k in affected and "blocked" in g:
            if not isinstance(g["blocked"], str) or not g["blocked"].strip():
                return None
            del g["blocked"]
        normalized.append((k, g))
    return _hash(
        [
            root,
            plan.root,
            plan.validation,
            normalized,
            sorted(affected),
            list(done.items()),
            [(k, list(plan.inputs(k))) for k in done],
            callers,
        ]
    )


def retained_audit(
    *, run, workspace, start, call, inputs, nodes, receipts, operations, callers, revision, snapshot
):
    """Match a complete committed single-workspace suffix, never synthesize it.

    Caller supplies records read under one stable read boundary, after the
    original full source, plan, reference and module checks. Other layouts
    (e.g. retries, overlapping audits, or multiple workspaces) must recheck.
    """
    try:
        if not (
            run
            and workspace
            and nodes
            and callers
            and _digest(snapshot)
            and revision.startswith("sha256:")
            and _digest(revision[7:])
            and start["manual"] is False
            and start["actor"] == "system:runtime"
            and _digest(inputs)
            and call["actor"] == _SYSTEM
            and call["role"] == "verifier"
            and call["actor_type"] == "system"
            and call["origin"] == "automatic"
            and call["run_id"] == run
            and call["tool"] == "verify.run"
            and call["outcome"] == "success"
            and re.fullmatch("[a-f0-9]{24}", call["call_id"])
            and len(nodes) == len(receipts) == len({n["id"] for n in nodes})
            and len(callers) == len({k for k, _ in callers})
            and len(operations) == len(call["operations"]) == len(callers) + 1
        ):
            return None
        seen = set()
        for records in (receipts, operations):
            for r in records:
                if not r["id"] or r["id"] in seen or r["call_id"] != call["call_id"] or r["run_id"] != run:
                    return None
                seen.add(r["id"])
        for node, r in zip(nodes, receipts):
            if not (
                node["status"] == "fully_verified"
                and node["id"] == r["node_id"]
                and r["verifier"] == "lean_kernel"
                and r["passed"] is True
                and r["has_sorry"] is False
                and r["git_commit"] == revision
                and r["output"].startswith(f"'{node['lean_decl_name']}' ")
                and _digest(r["content_hash"])
                and isinstance(r["direct_refs"], list)
                and isinstance(r["axioms"], list)
            ):
                return None
        for op, link in zip(operations, call["operations"]):
            if not (
                op["id"] == link["id"]
                and link["workspace"] == workspace
                and op["actor"] == link["actor"] == "system:verifier"
                and op["tool"] == "verify.run"
                and op["role"] == "verifier"
                and op["action_kind"] == link["action_kind"]
                and op["outcome"] == "success"
                and op["snapshot"] == snapshot
            ):
                return None
        if operations[0]["action_kind"] != "run_check":
            return None
        for (goal, source), op in zip(callers, operations[1:]):
            output = op["caller_output"]
            if not (
                op["action_kind"] == "downstream"
                and op["node_id"] == goal
                and caller_command(op)
                and type(op["exit_code"]) is int
                and op["exit_code"] == 0
                and _digest(source)
                and op["stdin_hash"] == source
                and (_digest(op.get("caller_key")) or _digest(op.get("caller_batch")))
                and (op.get("caller_batch") is None or _digest(op["caller_batch"]))
                and output["version"] == 1
                and type(output["bytes"]) is int
                and output["bytes"] >= 0
                and _digest(output["sha256"])
            ):
                return None
        return _hash([start, call, inputs, receipts, operations])
    except (AttributeError, IndexError, KeyError, TypeError, ValueError):
        return None


@dataclass(frozen=True)
class Boundary:
    exact: str
    stable: str
    key: str
    workspace: str
    callers: list
    logs: dict
    sources: dict
    snapshot: str
    plan: str
    base: str
    holds: list


def _tail(file, start, expected):
    length, before = start
    h = sha256()
    with file.open("rb") as stream:
        while length:
            block = stream.read(min(1024**2, length))
            if not block:
                raise ValueError("short evidence log")
            length -= len(block)
            h.update(block)
        if h.hexdigest() != before:
            raise ValueError("evidence history changed")
        tail = []
        for line in stream:
            if not line.endswith(b"\n"):
                raise ValueError("partial receipt")
            tail.append(json.loads(line))
            h.update(line)
    if h.hexdigest() != expected:
        raise ValueError("receipt log changed")
    return tail


def _callers(p, plan, workspace):
    done = {k: g for k, g in plan.view(p.goal)["goals"].items() if g["state"] == "done"}
    graph = {k: g.get("children", []) for k, g in done.items()}
    out = []
    for k in TopologicalSorter(graph).static_order():
        proof = done[k].get("proof")
        if k not in p.targets and not proof:
            continue
        if proof != f"{workspace}#{k}" or p.targets[k]["workspace"] != workspace:
            raise ValueError("unbound caller")
        p._check_modules(k, p.targets[k], plan=plan)
        out.append([k, digest(caller_source(p.targets[k]).encode())])
    return out


def _boundary(s, *, compare=None, after=False):
    p, db = s.project, s.db
    if not s.scope or p.imports or len(p.workspaces) != 1 or (p.cancel and p.cancel()):
        return None
    (space,) = p.workspaces
    folder = p._workspace(space)
    if os.path.lexists(p.root / PENDING) or os.path.lexists(db.path / "revision.pending"):
        return None
    plan_bytes = p.plan.read_bytes()
    plan = p.load_plan()
    if plan.external_names(folder):
        return None
    callers = _callers(p, plan, space)
    normalized = project_plan(plan, p.goal, p.targets, callers)
    if not normalized or len(callers) < _MIN_CALLERS:
        return None
    info = db.info()
    if info["state"] != "running" or info["request"] != "run":
        return None
    # Preserve the original exact key and all prior log digests. Only the
    # pre/post stability check may disregard the expected new log suffix.
    files = p._inputs()
    sources = dict(files[space])
    logs = {}
    for name in LOGS:
        path = inside(folder, ".tenon/" + name)
        logs[name] = (path.stat().st_size, sources.pop(".tenon/" + name))
    snapshot = digest(
        json.dumps(
            {k: v for k, v in sources.items() if not k.startswith(".lake/packages/")}, sort_keys=True
        ).encode()
    )
    original = digest(plan_bytes)
    paper = document(db)
    exact = s._signature([p.partial_identity(inputs=files, plan_digest=original), s.scope, paper])
    base = p.partial_identity(inputs={space: sources}, plan_digest=normalized)
    # A completed model turn changes usage even if its only action is to
    # reword a hold. Keep all policy and budget settings, never the counters.
    config = dict(info["config"])
    meter = config.pop("meter", {})
    if not isinstance(meter, dict) or meter.get("active") or meter.get("api_pending"):
        return None
    config.pop("charged_turns", None)
    fixed = _hash([db.id, s.scope, paper, config, p.targets, p.environment, p.timeout, p.audit_limit, base])
    # Never read the heavy binary inputs twice to mint a single marker.
    full = after or (compare and compare.get("base") == fixed)
    meta, content = external(p, folder, content=bool(full))
    if p.plan.read_bytes() != plan_bytes or (p.cancel and p.cancel()) or db.requested() != "run":
        return None
    stable = _hash([fixed, meta])
    key = _hash([stable, logs, content]) if content else None
    holds = sorted(_hash(k) for k, g in plan.goals.items() if g.get("blocked"))
    return Boundary(exact, stable, key, space, callers, logs, sources, snapshot, original, fixed, holds)


def _history(db, begin):
    """Only the same uninterrupted automatic verifier may supply a baseline."""
    events = db.rows(
        """SELECT id,kind,agent,data FROM events WHERE id>=? AND
        (kind IN ('partial_started','partial_verified','acceptance_started','control','start','state',
                  'turn_interrupted','revision_changed','partial_unchanged','stall_assessed',
                  'delivery_boundary','delivery_export_deferred','budget_exhausted','commission')
         OR (kind IN ('tool_call','tool_started') AND json_extract(data,'$.tool')='verify.run'))
         ORDER BY id""",
        (begin,),
    )
    for row in events:
        row["data"] = json.loads(row["data"])
    return events


def _sequence(rows, start, run):
    if [r["kind"] for r in rows[:3]] != ["partial_started", "tool_started", "tool_call"]:
        return False
    first, issued, returned = rows[:3]
    begin, call = first["data"], returned["data"]
    return (
        first["id"] == start
        and all(r["agent"] == _SYSTEM for r in rows[:3])
        and begin.get("manual") is False
        and begin["actor"] == "system:runtime"
        and call["run_id"] == run
        and call["outcome"] == "success"
        and call["actor"] == _SYSTEM
        and call["origin"] == "automatic"
        and call["role"] == "verifier"
        and all(
            issued["data"][n] == call[n] for n in ("call_id", "run_id", "role", "origin", "tool", "actor")
        )
    )


def _link(rows, stamp, exact):
    return _hash([rows[:3], exact, {k: v for k, v in stamp.items() if k != "link"}])


def _eligible(db, last):
    if not last or last["kind"] != "partial_verified" or last["agent"] != _SYSTEM:
        return None
    prior = json.loads(last["data"])
    marker = prior.get("schedule")
    if (
        not marker
        or marker["version"] != 1
        or type(marker["begin"]) is not int
        or marker["begin"] <= 0
        or not _digest(marker["key"])
        or not _digest(marker["base"])
        or not _digest(marker["audit"])
        or prior.get("manual") is not False
        or prior["actor"] != _SYSTEM
        or prior["actor_type"] != "system"
        or prior["role"] != "verifier"
        or not _digest(prior["inputs"])
    ):
        return None
    events = _history(db, marker["begin"])
    if (
        len(events) < 4
        or not _sequence(events, marker["begin"], db.id)
        or events[3]["id"] != last["id"]
        or events[3]["kind"] != "partial_verified"
        or events[3]["data"] != prior
        or marker["link"] != _link(events, marker, prior["inputs"])
    ):
        return None
    # Only a normal idle stop and user resumption can separate comparisons.
    # A failed, forced or interrupted attempt invalidates the entire shortcut.
    phase = "running"
    delivered = prior["inputs"]
    for event in events[4:]:
        kind, d = event["kind"], event["data"]
        if kind == "partial_unchanged" and phase == "running" and d.get("source") == last["id"]:
            delivered = d.get("inputs")
        elif kind == "stall_assessed" and phase == "running" and event["agent"] == "system:scheduler":
            # An idle round normally ends in "paused" below the prolonged
            # stall threshold. An arbitrary pause must never qualify.
            if d.get("actor") != "system:runtime" or d.get("actor_type") != "system":
                return None
            if d.get("reason") == "prolonged" and d.get("eligible") is True and d.get("prolonged") is True:
                phase = "stall"
            elif (d.get("reason") == "waiting" and d.get("eligible") is False) or (
                d.get("reason") == "no_action" and d.get("eligible") is True and d.get("prolonged") is False
            ):
                phase = "idle"
            else:
                return None
        elif kind == "delivery_boundary" and phase in ("stall", "idle"):
            if event["agent"] != "system:runtime" or d.get("staged") is not False or "deferred" in d:
                return None
            phase += "_boundary"
        elif kind == "state" and (
            (d["state"] == "blocked" and phase in ("running", "stall", "stall_boundary"))
            or (d["state"] == "paused" and phase in ("idle", "idle_boundary"))
        ):
            if d.get("actor") != "system:runtime" or d.get("actor_type") != "system":
                return None
            phase = "stopped"
        elif kind == "start" and phase == "stopped" and not d.get("recheck"):
            phase = "starting"
        elif kind == "state" and d["state"] == "running" and phase == "starting":
            phase = "running"
        else:
            return None
    return (marker, delivered) if phase == "running" else None


def _retained(p, current, batches):
    store = Store(p._workspace(current.workspace))
    if not inside(store.root, ".tenon/snapshots/" + current.snapshot).is_file():
        return False
    files = json.loads(store.read_blob(current.snapshot))
    if not files or any(current.sources.get(k) != v for k, v in files.items()):
        return False
    # A downstream request stores its exact stdin as a blob. Coalesced
    # requests also store a separate batch source, outside the source tree.
    if not isinstance(batches, list) or len(batches) > len(current.callers):
        return False
    for token in set(files.values()) | {source for _, source in current.callers} | set(batches):
        if not _digest(token):
            return False
        blob = inside(store.root, ".tenon/snapshots/" + token)
        if not blob.is_file() or digest(blob.read_bytes()) != token:
            return False
    return True


def prepare(s, last):
    """Return an input boundary and possibly a reason to omit just the idle check."""
    try:
        prior = _eligible(s.db, last)
    except _INCOMPLETE:
        prior = None
    try:
        with _proof_lock(s.project.root):
            current = _boundary(s, compare=prior[0] if prior else None)
            if (
                current
                and current.key
                and prior
                and current.key == prior[0]["key"]
                and set(prior[0]["holds"]).issubset(current.holds)
                and _retained(s.project, current, prior[0]["batches"])
                and s.db.requested() == "run"
            ):
                return current, ("identical" if current.exact == prior[1] else "unbound_hold")
            return current, None
    except _INCOMPLETE:
        return None, None


def finish(s, before, start_id):
    """Only a newly committed full suffix may establish an idle scheduling key."""
    if not before or not start_id:
        return None, None
    try:
        with _proof_lock(s.project.root):
            events = _history(s.db, start_id)
            if len(events) != 3 or not _sequence(events, start_id, s.db.id):
                return None, None
            elapsed = events[2]["data"].get("duration_ms")
            has_packages = any(k.startswith(".lake/packages/") for k in before.sources)
            if type(elapsed) is not int or elapsed < (20_000 if has_packages else 2_000):
                return None, None
            p = s.project
            after = _boundary(s, after=True)
            if (
                not after
                or after.plan != before.plan
                or after.stable != before.stable
                or not after.key
                or s.db.requested() != "run"
            ):
                return None, None
            folder = p._workspace(after.workspace)
            store = Store(folder)
            _, nodes = store.load()
            included = [vars(n) for n in nodes if n.kind != "blueprint" and n.status != "abandoned"]

            def tail(name):
                return _tail(inside(folder, ".tenon/" + name), before.logs[name], after.logs[name][1])

            operations = tail("operations.jsonl")
            audit = retained_audit(
                run=s.db.id,
                workspace=after.workspace,
                start=events[0]["data"],
                call=events[2]["data"],
                inputs=after.exact,
                nodes=included,
                receipts=tail("verifications.jsonl"),
                operations=operations,
                callers=after.callers,
                revision=revision(store, nodes),
                snapshot=after.snapshot,
            )
            if not audit:
                return None, None
            batches = sorted({op["caller_batch"] for op in operations[1:] if op.get("caller_batch")})
            if not _retained(p, after, batches) or s.db.requested() != "run":
                return None, None
            stamp = dict(
                version=1,
                batches=batches,
                begin=start_id,
                base=after.base,
                key=after.key,
                nodes=len(included),
                callers=len(after.callers),
                holds=after.holds,
                audit=audit,
            )
            stamp["link"] = _link(events, stamp, after.exact)
            return after.exact, stamp
    except _INCOMPLETE:
        return None, None
