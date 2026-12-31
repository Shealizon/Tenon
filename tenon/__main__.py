"""Small, optional commands for local proof work."""

from .portable import private
import argparse
import json
import os
import re
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from statistics import median
from subprocess import CompletedProcess
from threading import Condition, Event, Lock
from time import monotonic
from typing import NamedTuple

from . import plan
from .caller_env import COMMAND as _CALLER_COMMAND, DIRECT, LakeEnv, caller_command
from .kernel_gate import (
    CALLER_HEARTBEATS,
    HEARTBEAT_FLAG,
    NAME,
    _body_keys,
    attest,
    axiom_diagnostics,
    evidence as kernel_evidence,
    fingerprint,
    heartbeat_timeout,
    memory_pressure,
    resource_failure,
    verify,
)
from .models import Node, Workspace
from .store import Store, caller_output, digest, write


def same_lean(before, after):
    def sources(snapshot):
        return {path: key for path, key in snapshot.items() if path.endswith(".lean")}

    return before is not None and sources(before) == sources(after)


def lean_check(row):
    if row.get("channel") == "lsp":
        return row["action_kind"]
    argv = row.get("argv") or []
    if row.get("phase_ms") and row.get("channel") == "lake":
        return "verify"
    if argv[:3] == ["lake", "env", "lean"]:
        return "stdin" if "--stdin" in argv else "file"
    if argv[:2] == ["lake", "build"]:
        return "build"


def metrics(ops, slow_ms=5000, start=1, prior=None):
    actions, slow, repeated, phases, warnings = {}, [], [], Counter(), []
    unchanged_edits, checks = [], {}
    previous = {}

    def count(table, key, ms, failed):
        stats = table.setdefault(
            key, {"count": 0, "failures": 0, "times": [], "failed_timed": 0, "failed_ms": 0}
        )
        stats["count"] += 1
        stats["failures"] += failed
        if ms is not None:
            stats["times"].append(ms)
            if failed:
                stats["failed_timed"] += 1
                stats["failed_ms"] += ms

    for i, row in enumerate(ops, start):
        kind, ms = row["action_kind"], row["duration_ms"]
        if kind == "edit_proof" and same_lean(prior, row["snapshots"]):
            unchanged_edits.append(i)
        prior = row["snapshots"]
        failed = row["outcome"] == "failed"
        count(actions, kind, ms, failed)
        check = lean_check(row)
        if check:
            count(checks, check, ms, failed)
        text = (row["friction"] or "") + "\n" + row["diff_summary"]
        warning = next((line for line in text.splitlines() if "warning:" in line.lower()), None)
        if warning:
            warnings.append({"line": i, "message": warning[:400]})
        if ms is not None and ms >= slow_ms:
            slow.append({"line": i, "ms": ms, "intent": row["intent"]})
        phases.update(row.get("phase_ms") or {})
        if row.get("argv"):
            key = (tuple(row["argv"]), row.get("stdin_hash"))
            old, files = previous.get(key, (None, None))
            if files == row["snapshots"]:
                repeated.append([old, i])
            previous[key] = i, row["snapshots"]
    for stats in [*actions.values(), *checks.values()]:
        times = stats.pop("times")
        stats.update(
            timed=len(times),
            total_ms=sum(times),
            max_ms=max(times, default=None),
            median_ms=median(times) if times else None,
        )
    return dict(
        count=len(ops),
        outcomes=dict(Counter(r["outcome"] for r in ops)),
        actions=actions,
        slow=slow,
        repeated=repeated,
        warnings=warnings,
        phase_ms=dict(phases),
        unchanged_edits=unchanged_edits,
        lean_checks=checks,
    )


def review(store, slow_ms=5000, as_json=False, start=1, end=None):
    if start < 1 or (end is not None and end < start):
        raise ValueError("Invalid log range")
    ops = store.records("operations", max(start - 2, 0), end)
    prior = ops.pop(0)["snapshots"] if start > 1 and ops else None
    if (start > 1 and not ops) or (end is not None and len(ops) != end - start + 1):
        raise ValueError("Invalid log range")
    report = metrics(ops, slow_ms, start, prior)
    if as_json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    print(f"共 {len(ops)} 次操作，按结果统计", report["outcomes"])
    for title, table in (("动作", report["actions"]), ("其中 Lean 检查", report["lean_checks"])):
        if table:
            print(title, "次数", "失败", "计时次数", "累计毫秒", "中位毫秒", "最大毫秒", sep="\t")
            for k, a in sorted(table.items(), key=lambda x: -x[1]["count"]):
                print(
                    k,
                    a["count"],
                    a["failures"],
                    a["timed"],
                    a["total_ms"],
                    a["median_ms"],
                    a["max_ms"],
                    sep="\t",
                )
    stats = report["actions"].values()
    if any(a["failed_timed"] for a in stats):
        print(
            f"已计时操作累计 {sum(a['total_ms'] for a in stats)} ms，"
            f"其中 {sum(a['failed_timed'] for a in stats)} 次失败共 {sum(a['failed_ms'] for a in stats)} ms"
        )
    if report["phase_ms"]:
        print("正式核验各阶段累计毫秒", report["phase_ms"])
    for r in report["slow"]:
        print("慢操作", r["line"], r["ms"], "ms", r["intent"])
    for old, new in report["repeated"]:
        print(f"相同快照下重复命令 {old} → {new}")
    for i in report["unchanged_edits"]:
        print("编辑记录与上一条相比未发现 Lean 源码变化", i)
    for w in report["warnings"]:
        state = ops[w["line"] - start]["outcome"]
        print("成功但有警告" if state == "success" else "伴随警告", w["line"], w["message"])
    print("失败、回退与摩擦点（序号对应 operations.jsonl 行号）")
    for i, r in enumerate(ops, start):
        if r["outcome"] == "success" and (r["friction"] or "").lower().startswith("warning:"):
            continue
        if r["friction"] or r["outcome"] != "success":
            lines = (r["friction"] or r["diff_summary"] or "无诊断").splitlines()
            reason = next((line for line in lines if "error" in line.lower()), lines[0])
            print(i, r["action_kind"], r["node_id"] or "-", r["intent"], reason)


def tree(store, args):
    if args.lean_only and not args.pending:
        raise ValueError("--lean-only 仅用于 --pending")
    if args.add:
        data = json.loads(sys.stdin.read() if args.add == "-" else Path(args.add).read_text(encoding="utf-8"))
        items = data.get("nodes") if isinstance(data, dict) else data
        if not isinstance(items, list) or not items:
            raise ValueError("Expected a nonempty array of nodes")
        base = dict(
            kind="lemma", parent_id=args.under, depends_on=[], lean_file=args.file, source=args.source
        )
        try:
            additions = [Node(**{**base, **item}) for item in items]
            for node in additions:
                if node.kind == "def":
                    node.kind = "definition"
                if node.kind not in ("definition", "lemma", "theorem", "blueprint"):
                    raise ValueError(f"{node.id}: unknown node kind {node.kind!r}")
            if isinstance(data, dict) and "workspace" in data:
                store.init(Workspace(**data["workspace"]), additions)
            else:
                _, old = store.load()
                store.save_nodes(
                    old + additions,
                    "扩展证明树",
                    "新增 " + ", ".join(n.id for n in additions),
                    action_kind="extend_tree",
                )
        except TypeError as exc:
            raise ValueError(f"Invalid workspace or node input: {exc}") from exc
    ws, nodes = store.load()
    states = kernel_evidence(store, ws, nodes)
    print(ws.title, "·", ws.root_node_id, ws.source or "")
    pending = 0
    for n in nodes:
        if args.node and args.node != n.id:
            continue
        status, semantic = states[n.id].status, states[n.id].review
        if args.pending:
            if n.status == "abandoned" or (
                status == "fully_verified" and (args.lean_only or semantic == "已审")
            ):
                continue
            pending += 1
        print(
            n.id, status, semantic, n.title, "父", n.parent_id or "-", "依赖", ",".join(n.depends_on) or "-"
        )
        if args.node:
            print(n.literal_statement, n.lean_file or "-", n.lean_decl_name or "-", n.notes, sep="\n")
            if n.source:
                print("节点原文", n.source)
    if args.node and args.node not in {n.id for n in nodes}:
        raise ValueError("Unknown node: " + args.node)
    if args.pending:
        if args.lean_only:
            print("仅检查 Lean 核验，原文复核另计")
        print("待处理", pending)
        return int(pending > 0)


def _generated_caller(root, node, source):
    """Split only the generated whole-signature probe. Custom programs stay isolated."""
    if not node.lean_file or not node.lean_decl_name:
        return
    path = Path(node.lean_file)
    module = ".".join(path.with_suffix("").parts)
    if path.suffix != ".lean" or not NAME.fullmatch(module) or not source.startswith(f"import {module}\n"):
        return
    prefix = re.compile(r"(?:(?:import [\w.']+)?\n)*")
    head = prefix.match(source)[0]
    imports = list(filter(None, head.splitlines()))
    body = source[len(head) :].rstrip()
    name = node.lean_decl_name
    if not (
        body.endswith(f" := by\n  first | exact @{name} | apply {name}") or body.endswith(f" := @{name}")
    ):
        return
    if (
        not re.match(r"(?:open [\w.' ]+\n|\n)*(?:noncomputable )?example : ", body)
        or body.count(":=") != 1
        or len(re.findall(r"\bexample\b", body)) != 1
        or re.search(r"#|--|/-|\b(?:section|end|import|namespace|set_option|elab|macro)\b", body)
    ):
        return
    # Only the target's own transitive Lake trace can justify this import set.
    # A hand-written caller importing additional modules always gets its own process.
    if not set(imports[1:]) <= set(prefix.match((root / path).read_text(encoding="utf-8"))[0].splitlines()):
        return
    return module, imports, body


_CALLER_BATCH_SIZE = 32
_CALLER_PROBE = "isolated caller v1"
_WARNING = re.compile(
    r"<stdin>:(\d{1,9}):\d+: warning: (?:Variable name `[^`\n]+` is not explicitly referenced\."
    r"(?:\n\nHint: [^\n]+\n  \[apply\] [^\n]+)?|this tactic is never executed|"
    r"Unused tactic linter: `[^`\n]+` does nothing\.)\n\nNote: This linter can be disabled with "
    r"`set_option linter\.(?:unusedVariables|unreachableTactic|unusedTactic) false`"
)


class _CallerEvidence(NamedTuple):
    key: str
    summary: str
    output: dict


class _Replay(NamedTuple):
    locations: dict
    expected: dict


def _caller_warnings(text, locations=None):
    """Accept only known linter blocks. Restore each caller's original line numbers."""
    if "\ufffd" in text:
        return None
    parts = {}
    for block in re.split(r"(?m)(?=^<stdin>:)", text.strip()):
        if not block:
            continue
        match = _WARNING.fullmatch(block.rstrip())
        if not match:
            return None
        if locations is not None:
            origin = locations.get(int(match[1]))
            if origin is None:  # Import, wrapper, or outside the generated program.
                return None
            node, line = origin
            parts.setdefault(node, []).append(f"<stdin>:{line}" + block[match.end(1) :])
    return {node: "".join(blocks).strip() for node, blocks in parts.items()}


def _prior_output(op, source, signature):
    if (
        op.get("action_kind") != "downstream"
        or op.get("caller_key") != signature
        or not caller_command(op)
        or op.get("exit_code") != 0
        or op.get("outcome") != "success"
        or op.get("stdin_hash") != digest(source.encode())
    ):
        return
    text, stamp = op.get("diff_summary"), op.get("caller_output")
    if not isinstance(text, str) or len(text) > 1000:
        return
    if len(text) < 1000:
        # Legacy summaries were sliced by character. Exactly 1000 is ambiguous.
        complete = caller_output(text)
        if _caller_warnings(text) is None or ("caller_output" in op and stamp != complete):
            return
        stamp = complete
    elif not (
        isinstance(stamp, dict)
        and stamp.get("version") == 1
        and isinstance(stamp.get("bytes"), int)
        and stamp["bytes"] >= len(text.encode())
        and re.fullmatch("[0-9a-f]{64}", str(stamp.get("sha256")))
    ):
        return
    return _CallerEvidence(signature, text, stamp)


class _CallerProgress:
    """A private runtime scratchpad, never a substitute for a Lean check."""

    def __init__(self, folder, store, before, checks, workers):
        isolate = os.environ.pop("TENON_VERIFY_ISOLATE", "") == "1"
        self.interrupted = set()
        self.path = Path(folder) if folder else None
        if self.path:
            info = self.path.stat()
            if (
                self.path.is_symlink()
                or not self.path.is_dir()
                or not private(self.path, info)
                or self.path.resolve().is_relative_to(store.root)
            ):
                raise ValueError("Expected private verification directory outside the workspace")
            self.scope = fingerprint(
                [str(store.root), store.trace.get("run_id"), before, checks, _CALLER_COMMAND]
            )
            # Recovered evidence can change the grouping. Isolate exactly the
            # original stalled members, identified by their current input keys.
            for path in self.path.glob("batch-*.json"):
                try:
                    if not path.is_symlink() and path.is_file() and path.stat().st_size < 8192:
                        keys = json.loads(path.read_bytes())
                        if isinstance(keys, list) and self.batch_path(keys) == path:
                            if isolate:
                                self.interrupted.update(keys)
                            path.unlink(missing_ok=True)
                except (OSError, ValueError, TypeError, RecursionError):
                    pass
        self.lock = Lock()
        self.state = dict(
            phase="build",
            total=len(checks),
            done=0,
            isolated=0,
            batches=0,
            resumed=0,
            fallback=0,
            workers=max(1, workers),
            serial=not workers,
            per_check_ms=0,
            audited=False,
        )
        self.restored = {}
        self.plans = {}
        self.update()

    def batch_path(self, keys):
        return self.path / f"batch-{fingerprint([self.scope, keys])}.json"

    def update(self, *, done=0, fallback=0, **changes):
        if self.path:
            with self.lock:
                self.state["done"] += done
                self.state["fallback"] += fallback
                self.state.update(changes)
                write(self.path / "progress.json", self.state)

    def remember(self, key, text):
        # Key already binds the exact probe, declaration, imports and compiled artifacts.
        if self.path and len(text.encode()) <= 256 * 1024:
            write(
                self.path / f"caller-{key}.json",
                dict(output=text, stamp=fingerprint([self.scope, key, text])),
            )

    def resume(self, node, key):
        if not self.path:
            return
        path = self.path / f"caller-{key}.json"
        try:
            if path.is_symlink() or not path.is_file() or path.stat().st_size > 1024 * 1024:
                return
            row = json.loads(path.read_bytes())
            text = row["output"]
            if (
                isinstance(text, str)
                and row["stamp"] == fingerprint([self.scope, key, text])
                and _caller_warnings(text) is not None
            ):
                self.restored[node] = (key, text)
                return _CallerEvidence(key, text[:1000], caller_output(text))
        except (OSError, ValueError, KeyError, TypeError, RecursionError):
            return


def _isolation_reason(op, signature, inputs):
    if not op:
        return "no_prior"
    if op.get("action_kind") == "downstream_retry" or op.get("outcome") != "success":
        return "retry_or_failure"
    if not caller_command(op):
        return "invocation_changed"
    if op.get("caller_key") == signature:
        return "diagnostics_unconfirmed"
    if not op.get("caller_key"):
        return "unsigned"
    plan = op.get("caller_plan")
    previous = plan.get("inputs") if isinstance(plan, dict) else None
    if not isinstance(previous, dict) or inputs.keys() != previous.keys():
        return "legacy_signature"
    changed = [name for name in inputs if inputs[name] != previous[name]]
    return "+".join(changed) or "signature_changed"


def _caller_groups(store, checks, nodes, generated_ids=(), pinned=None, progress=None):
    """Only recheck unchanged, independently verified generated callers together."""
    generated = {
        k: item
        for k, s in checks.items()
        if k in generated_ids and (item := _generated_caller(store.root, nodes[k], s))
    }
    layers = {}
    keys = _body_keys(
        store.root, {x[0] for x in generated.values()}, _CALLER_PROBE, layers=layers
    ) if generated else {}
    if pinned is not None:
        pinned.update(keys)
    signatures = {
        k: fingerprint([k, nodes[k].lean_decl_name, checks[k], keys[mod]])
        for k, (mod, _, _) in generated.items()
        if mod in keys
    }
    eligible = {}
    plans = progress.plans if progress else {}
    for k, source in checks.items():
        if k not in signatures:
            plans[k] = dict(reason="incomplete_inputs" if k in generated else "custom")
            continue
        inputs = dict(layers[generated[k][0]], caller=fingerprint([k, nodes[k].lean_decl_name, source]))
        plans[k] = dict(reason="single", inputs=inputs)
    if len(signatures) > 1:
        history = [
            op
            for op in store.records("operations", snapshots=False)
            if op.get("node_id") in signatures
            and not op.get("caller_batch")
            and op.get("action_kind") in ("downstream", "downstream_retry")
        ]
        prior = {op["node_id"]: op for op in history}
        if progress and progress.path:
            times = [
                op["duration_ms"]
                for op in history
                if op.get("outcome") == "success"
                and isinstance(op.get("duration_ms"), int)
                and op["duration_ms"] > 0
            ]
            progress.state["per_check_ms"] = median(times[-20:]) if times else 0
        for k, key in signatures.items():
            if progress and key in progress.interrupted:
                plans[k]["reason"] = "interrupted"
                continue
            evidence = _prior_output(prior.get(k, {}), checks[k], key)
            # A more recent failed or retried call overrides interrupted evidence.
            if (
                not evidence
                and progress
                and prior.get(k, {}).get("outcome", "success") == "success"
                and (prior.get(k, {}).get("action_kind") != "downstream_retry")
            ):
                evidence = progress.resume(k, key)
            if evidence:
                eligible[k] = evidence
                plans[k]["reason"] = "replay"
            else:
                plans[k]["reason"] = _isolation_reason(prior.get(k), key, plans[k]["inputs"])
    for k in checks:
        if k not in eligible:
            yield [k], checks[k], signatures.get(k)
    ids = list(eligible)
    for start in range(0, len(ids), _CALLER_BATCH_SIZE):
        group = ids[start : start + _CALLER_BATCH_SIZE]
        if len(group) == 1:
            if progress:
                progress.restored.pop(group[0], None)
            plans[group[0]]["reason"] = "tail"
            yield group, checks[group[0]], signatures[group[0]]
            continue
        chunks = list(dict.fromkeys(line for k in group for line in generated[k][1]))
        line, locations = len(chunks) + 2, {}
        for k in group:
            body = generated[k][2]
            first = checks[k].count("\n", 0, checks[k].index(body)) + 1
            for offset in range(body.count("\n") + 1):
                locations[line + offset] = k, first + offset
            chunks.append(f"section\n{body}\nend\n")
            line += chunks[-1].count("\n") + 1
        yield group, "\n".join(chunks), _Replay(locations, {k: eligible[k] for k in group})


def _matches_caller_output(text, prior):
    return text[:1000] == prior.summary and caller_output(text) == prior.output


def _reordered_tactic_warnings(text, prior):
    """Lean can report two linters on the same tactic in either order."""
    blocks = re.split(r"(?m)\n(?=^<stdin>:)", text)
    for i, (a, b) in enumerate(zip(blocks, blocks[1:])):
        if a.partition(": warning:")[0] != b.partition(": warning:")[0]:
            continue
        linters = {s.rsplit("linter.", 1)[-1] for s in (a, b)}
        if linters != {"unreachableTactic false`", "unusedTactic false`"}:
            continue
        # Try only one adjacent swap. Even beyond the visible summary, every
        # byte must still match the original isolated check's fingerprint.
        blocks[i], blocks[i + 1] = b, a
        candidate = "\n".join(blocks)
        return candidate if _matches_caller_output(candidate, prior) else None


def _replay_output(proc, evidence, *, trace=None):
    """Return matched evidence or a bounded reason. Never publish Lean output in progress."""
    if proc.returncode:
        return None, "heartbeat" if heartbeat_timeout(proc.stdout) else "lean"
    if not evidence:
        return None, "evidence"
    parts = _caller_warnings(proc.stdout, evidence.locations)
    if parts is None:
        return None, "unmapped"
    for k, prior in evidence.expected.items():
        text = parts.get(k, "")
        if not _matches_caller_output(text, prior):
            restored = _reordered_tactic_warnings(text, prior)
            if restored is None:
                if trace is not None:
                    # The old summary may be clipped. Identify the first divergent
                    # caller and both full fingerprints, never infer a line past it.
                    trace.update(first_node=k, expected=prior.output, observed=caller_output(text))
                return None, "changed"
            parts[k] = restored
    return parts, None


def verify_callers(store, args, external):
    """Run caller checks alongside the kernel audit, with bounded isolated fallback."""
    checks = json.load(sys.stdin) if args.downstream else {}
    if not isinstance(checks, dict) or any(not isinstance(s, str) or not s.strip() for s in checks.values()):
        raise ValueError("Expected a mapping of node IDs to Lean caller checks")
    nodes = {n.id: n for n in store.load()[1]} if checks else {}
    if not checks.keys() <= nodes.keys():
        raise ValueError("Unknown downstream node")
    extended = dict.fromkeys(getattr(args, "extended_caller", ()))
    if not extended.keys() <= checks.keys():
        raise ValueError("Extended caller requires a matching downstream check")
    generated = set(getattr(args, "generated_caller", ())) - extended.keys()
    # The build trace pins compiled imports. Also catch source edits outside the
    # checked subset while a multi-caller build or replay is running.
    before = store.snapshot(False) if len(generated) > 1 else None
    folder = os.environ.pop("TENON_VERIFY_DIR", None)
    progress = _CallerProgress(
        None if args.incremental else folder, store, before, checks, args.downstream_workers
    )
    # Only a runtime delivery owns the kernel grant through the consistency
    # check. Keep serial audits and ordinary CLI worker limits unchanged.
    base = max(1, args.downstream_workers)
    # Skip small tails with fewer than two full waves of work.
    waves = 2 * (base + 1)
    lend = bool(progress.path and args.downstream_workers and len(checks) >= waves)
    capacity = Condition()
    limit, busy, sampled = base, 0, 0

    def can_lend():
        details = {}
        level, _ = memory_pressure(details=details)
        return level == 1 and details.get("cpu_capacity", base + 1) >= base + 1 and (
            details.get("auto_cap", base + 1) >= base + 1
        )

    @contextmanager
    def caller_slot():
        nonlocal busy, limit, sampled
        with capacity:
            if limit > base and monotonic() - sampled >= 5:
                sampled = monotonic()
                if not can_lend():
                    limit = base
                    progress.update(workers=base)
            capacity.wait_for(lambda: busy < limit)
            busy += 1
        try:
            yield
        finally:
            with capacity:
                busy -= 1
                capacity.notify()

    with ThreadPoolExecutor(max_workers=base + int(lend)) as readers:
        command = _CALLER_COMMAND
        pending, attempts, results, pinned = [], [], {}, {}
        retried = set(extended)
        finished = False
        exhausted = Event()

        activation = None

        def execute(argv, source, use_env=False):
            with caller_slot():
                if not exhausted.is_set():
                    if use_env:
                        proc, duration = store.execute(DIRECT, source, env=activation.env)
                    else:
                        proc, duration = store.execute(argv, source)
                    if not resource_failure(proc.returncode, proc.stdout):
                        return proc, duration
                    exhausted.set()
            # Stop the bounded worker pool without launching the queued fallback
            # probes. No output from this attempt is a mathematical verdict.
            raise MemoryError("Lean downstream process killed or out of memory")

        def replay(source, evidence):
            if progress.path and evidence:
                keys = [item.key for item in evidence.expected.values()]
                write(progress.batch_path(keys), keys)
            run = execute(command, source)
            if progress.path and evidence:
                progress.batch_path(keys).unlink(missing_ok=True)
            trace = {}
            parts, reason = _replay_output(run[0], evidence, trace=trace)
            if parts is None:
                trace.update(reason=reason, nodes=list(evidence.expected) if evidence else [])
                # Each replay owns independent evidence. A diagnostic mismatch
                # invalidates this group only. Resource exhaustion still stops all.
                if evidence:
                    progress.update(fallback=len(evidence.expected), fallback_reason=reason)
            else:
                progress.update(done=len(evidence.expected))
            return run, parts, trace

        def isolated(argv, node, key, retry):
            # Worker-side updates keep later results resumable even if the first
            # future or the concurrent kernel audit has not returned yet.
            fast = bool(activation and key and argv == command)
            if fast:
                progress.plans[node]["activation"] = activation.evidence(checks[node], key)
            proc, duration = execute(argv, checks[node], fast)
            if progress.path:
                if (
                    key
                    and proc.args == command
                    and not proc.returncode
                    and _caller_warnings(proc.stdout) is not None
                ):
                    # A killed attempt may never reach the final global snapshot
                    # check. Confirm this module before staging its diagnostic.
                    mod = ".".join(Path(nodes[node].lean_file).with_suffix("").parts)
                    if _body_keys(store.root, [mod], _CALLER_PROBE).get(mod) == pinned[mod]:
                        progress.remember(key, proc.stdout.strip())
                if not (retry and proc.returncode == 1 and heartbeat_timeout(proc.stdout)):
                    progress.update(done=1)
            return proc, duration

        def isolate(node, argv=command, key=None):
            job = readers.submit(isolated, argv, node, key, node not in retried)
            pending.append(([node], checks[node], key, job))

        def start_checks():
            nonlocal activation
            ordinary = {k: s for k, s in checks.items() if k not in extended}
            groups = list(_caller_groups(store, ordinary, nodes, generated, pinned, progress))
            singles = sum(len(group) == 1 for group, _, _ in groups)
            isolated_keys = sum(1 for group, _, key in groups if len(group) == 1 and key)
            if progress.path and isolated_keys >= 8:
                activation = LakeEnv.capture(store.root)
            for node in extended:
                progress.plans[node] = dict(reason="extended")
            progress.update(
                activated=isolated_keys if activation else 0,
                phase="audit" if args.downstream_workers else "downstream",
                isolated=len(extended) + singles,
                batches=len(groups) - singles,
                rechecking=sum(key in progress.interrupted for group, _, key in groups if len(group) == 1),
                resumed=len(progress.restored),
            )
            for node in extended:
                isolate(node, [*command[:-1], f"-DmaxHeartbeats={CALLER_HEARTBEATS}", "--stdin"])
            for group, source, evidence in groups:
                if len(group) == 1:
                    isolate(group[0], key=evidence)
                else:
                    pending.append((group, source, evidence, readers.submit(replay, source, evidence)))
            if args.downstream_workers == 0:
                # One grant: let every caller (including retries) finish before the kernel.
                collect()
                progress.update(phase="audit")
            return finish_checks

        def collect():
            # Appended retries run on the same bounded pool, never on the writer thread.
            for group, source, evidence, future in pending:
                if len(group) > 1:
                    run, parts, trace = future.result()
                    if parts is None:
                        attempts.append((run, "downstream_batch", None, source, trace))
                        for node in group:
                            progress.plans[node].update(reason="batch_fallback", fallback=trace.get("reason"))
                            isolate(node)
                        continue
                    batch = store.blob(source.encode())
                    proc, duration = run
                    for node in group:
                        restored = CompletedProcess(proc.args, 0, parts.get(node, ""))
                        results[node] = (restored, duration), None, batch
                        duration = None  # Account for each process exactly once.
                    continue
                node = group[0]
                key = evidence
                proc, duration = future.result()
                if proc.returncode == 1 and node not in retried and heartbeat_timeout(proc.stdout):
                    retried.add(node)
                    attempts.append(((proc, duration), "downstream_retry", node, source, None))
                    progress.plans[node] = dict(reason="heartbeat_retry", previous=progress.plans[node])
                    isolate(node, [*command[:-1], HEARTBEAT_FLAG, "--stdin"])
                    continue
                if key and (proc.returncode or _caller_warnings(proc.stdout) is None):
                    key = None
                results[node] = (proc, duration), key, None
            pending.clear()

        def finish_checks():
            nonlocal finished, limit, sampled
            with capacity:
                if (
                    lend
                    and not exhausted.is_set()
                    and len(pending) >= waves
                    and len(checks) - progress.state["done"] >= waves
                    and can_lend()
                ):
                    limit += 1
                    sampled = monotonic()
                    capacity.notify()
                progress.update(phase="downstream", audited=True, workers=limit)
            collect()
            progress.update(phase="consistency")
            if (activation and not activation.matches(store.root)) or (
                before is not None and before != store.snapshot(False)
            ) or (
                pinned and _body_keys(store.root, pinned, _CALLER_PROBE) != pinned
            ):
                results.clear()
                raise ValueError("Downstream build inputs changed during verification")
            finished = True

        status = verify(
            store,
            add_refs=args.add_refs,
            external=external,
            after_build=start_checks,
            incremental=args.incremental,
        )
        last = store.records("operations", -1)[0]
        collect()  # The kernel may have failed before finish_checks.
        for run, kind, node, source, trace in attempts:
            intent = (
                "Retry caller checks in isolation"
                if node is None
                else "Retry isolated caller after Lean heartbeat limit"
            )
            store.record_run(
                run, intent=intent, node_id=node, action_kind=kind, source=source, caller_fallback=trace,
                caller_plan=progress.plans.get(node, {}).get("previous"),
            )
        failed = []
        snapshots = store.snapshot() if len(results) > 1 else None
        for node in checks:
            if node not in results:  # Lake build failed before callbacks ran.
                continue
            result, key, batch = results[node]
            if finished and batch and node in progress.restored:
                # Commit the interrupted standalone operation only after comparing
                # its full output with a fresh Lean replay on unchanged inputs.
                prior_key, text = progress.restored[node]
                prior = CompletedProcess(command, 0, text)
                store.record_run(
                    (prior, None),
                    intent="Recover isolated caller confirmed by fresh replay",
                    node_id=node,
                    action_kind="downstream",
                    source=checks[node],
                    caller_key=prior_key,
                    snapshots=snapshots,
                )
            proc = store.record_run(
                result,
                intent="Check the target in its caller",
                node_id=node,
                action_kind="downstream",
                source=checks[node],
                caller_key=key if finished else None,
                caller_batch=batch,
                caller_plan=progress.plans.get(node),
                snapshots=snapshots,
            )
            if proc.returncode:
                print(f"{node} downstream\n{proc.stdout[-3000:]}", file=sys.stderr)
                failed.append(node)
        return status, last, failed


def main(argv=None):
    parser = argparse.ArgumentParser(prog="python3 -m tenon")
    commands = parser.add_subparsers(dest="command", required=True)
    plan.register(commands)

    def command(name, help_text):
        cmd = commands.add_parser(name, help=help_text, description=help_text)
        cmd.add_argument("root", type=Path)
        cmd.add_argument("--actor", default=os.environ.get("TENON_ACTOR", "human"))
        cmd.add_argument("--runtime-call", type=json.loads, help=argparse.SUPPRESS)
        return cmd

    gate = command("verify", "编译、审计并追加核验记录")
    gate.add_argument(
        "--add-refs", action="store_true", help="全部受检声明通过时补录缺失的直接引用，保留原依赖"
    )
    gate.add_argument("--brief", action="store_true", help="汇总通过数量和公理，保留未通过项与变动提示")
    gate.add_argument("--plan", type=Path, help="同时核对计划中的跨工程 Lean 引用")
    gate.add_argument("--import-index", type=Path, help=argparse.SUPPRESS)
    gate.add_argument(
        "--downstream", action="store_true", help="从标准输入读取节点 ID 到下游 Lean 用例的 JSON 映射"
    )
    gate.add_argument("--generated-caller", action="append", default=[], help=argparse.SUPPRESS)
    gate.add_argument("--extended-caller", action="append", default=[], help=argparse.SUPPRESS)
    gate.add_argument(
        "--downstream-workers",
        type=int,
        choices=(0, 1, 2, 3),
        default=3,
        help="与内核并行的下游检查上限，默认 3，0 表示逐项串行核验",
    )
    gate.add_argument(
        "--incremental", action="store_true", help="复用未变模块的声明体指纹，仍重新编译核验全部声明及其依赖"
    )
    show = command("tree", "查看节点和依赖，或从 JSON 增量建树")
    show.add_argument("-n", "--node")
    mode = show.add_mutually_exclusive_group()
    mode.add_argument("--add", help="读取 JSON 文件，- 表示标准输入")
    mode.add_argument(
        "--pending", action="store_true", help="只看未完成核验或原文复核的活动节点，有待办时返回 1"
    )
    show.add_argument("--lean-only", action="store_true", help="与 --pending 同用，仅检查 Lean 核验")
    show.add_argument("--under", help="新增节点的默认父节点")
    show.add_argument("--file", help="新增节点的默认 Lean 文件")
    show.add_argument("--source", help="新增节点的原文位置，未指定时沿用工作区")
    record = command("attest", "登记原文复核意见，从标准输入读取节点到意见的 JSON 对象")
    outcome = record.add_mutually_exclusive_group(required=True)
    outcome.add_argument("--accept", dest="passed", action="store_true")
    outcome.add_argument("--reject", dest="passed", action="store_false")
    stats = command("review", "只读汇总真实操作、计时与摩擦点")
    stats.add_argument("--slow-ms", type=int, default=5000)
    stats.add_argument("--json", action="store_true")
    stats.add_argument("--start", type=int, default=1, help="起始行号，含该行")
    stats.add_argument("--end", type=int, help="截止行号，含该行")
    replay = command("replay", "在新目录还原某次操作后的状态与源码")
    replay.add_argument("index", type=int)
    replay.add_argument("destination", type=Path, nargs="?")
    replay.add_argument("--input", action="store_true", help="只输出该次检查的标准输入")
    check = command("check", "构建工程，或检查单个文件，传 - 时检查标准输入")
    check.add_argument("file", nargs="?")
    check.add_argument("--edit", help="先记录已完成的源码改动再检查，保留两个独立结果")
    hot = command("hot", "复用一个 Lean LSP 会话。回车重读文件或每行提交一个 JSON 草稿，q 退出")
    hot.add_argument("file", help="工作区内的 .lean 相对路径")
    hot.add_argument("--timeout", type=int, default=120, help="单次 LSP 请求的超时秒数")
    run = command("run", "在工作区执行 -- 之后的命令并记录结果")
    note = command("note", "记录编辑、决策或其他操作")
    note.add_argument("action")
    note.add_argument("summary")
    note.add_argument("--outcome", default="success")
    note.add_argument("--friction")
    note.add_argument("--duration-ms", type=int)
    for cmd in (check, hot, run, note):
        cmd.add_argument("-n", "--node")
        cmd.add_argument("-m", "--intent")
    for cmd in (check, run):
        cmd.add_argument("-k", "--kind")

    argv = sys.argv[1:] if argv is None else argv
    external = []
    if argv[:1] == ["run"] and "--" in argv:
        split = argv.index("--")
        argv, external = argv[:split], argv[split + 1 :]
    # argparse's subparsers cannot mix options with optional positional arguments.
    flexible = {"check": check, "replay": replay}
    if argv and argv[0] in flexible:
        args = flexible[argv[0]].parse_intermixed_args(argv[1:], argparse.Namespace(command=argv[0]))
    else:
        args = parser.parse_args(argv)
    try:
        if args.command == "plan":
            return plan.run(args)
        store = Store(args.root, args.actor, trace=args.runtime_call)
        if args.command in ("run", "check", "note", "hot") and args.node:
            if args.node not in {n.id for n in store.load()[1]}:
                print(f"未登记节点 {args.node!r}，请核对 -n。此次操作沿用原标识记录。", file=sys.stderr)
        if args.command == "hot":
            from .hot import run as run_hot

            return run_hot(store, args)
        if args.command == "tree":
            return tree(store, args)
        elif args.command == "attest":
            attest(store, json.load(sys.stdin), args.passed)
        elif args.command == "review":
            review(store, args.slow_ms, args.json, args.start, args.end)
        elif args.command == "replay":
            if args.input and not args.destination:
                key = store.operation(args.index).get("stdin_hash")
                if not key:
                    parser.error("该行没有保存标准输入")
                sys.stdout.buffer.write(store.read_blob(key))
            elif args.destination and not args.input:
                store.replay(args.index, args.destination)
            else:
                parser.error("请指定新目录或 --input，两者任选其一")
        elif args.command == "note":
            store.log(
                args.action,
                args.intent or args.action,
                args.summary,
                node_id=args.node,
                outcome=args.outcome,
                friction=args.friction,
                channel="cli",
                duration_ms=args.duration_ms,
            )
        elif args.command in ("run", "check"):
            source = None
            if args.command == "check":
                external = ["lake", "build"]
                if args.edit:
                    history = store.records("operations", -1)
                    if history and same_lean(history[-1]["snapshots"], store.snapshot(False)):
                        print("与上条记录相比未发现 Lean 源码变化，请核对写入和登记顺序。", file=sys.stderr)
                    store.log(
                        "edit_proof",
                        args.intent or "更新证明",
                        args.edit,
                        node_id=args.node,
                        channel="direct_file_edit",
                    )
                if args.file:
                    target = args.file
                    if target == "-":
                        source, target = sys.stdin.read(), "--stdin"
                    external = ["lake", "env", "lean", target]
            elif not external:
                parser.error("run ROOT [选项] -- COMMAND [参数...]")
            proc = store.run(
                external,
                node_id=args.node,
                source=source,
                intent=args.intent or " ".join(external[:3]),
                action_kind=args.kind or ("run_check" if args.command == "check" else "run"),
            )
            sys.stdout.write(proc.stdout)
            return proc.returncode
        else:
            external = plan.Plan.load(args.plan).external_names(store.root) if args.plan else ()
            if args.import_index:
                imported = json.loads(args.import_index.read_text(encoding="utf-8"))["imports"]["public"]
                external = dict.fromkeys(external)
                for name, info in imported.items():
                    if name in external:
                        raise ValueError(f"跨工程声明 {name} 与预设重名")
                    external[name] = ".".join(Path(info["file"]).with_suffix("").parts)
            status, last, failed = verify_callers(store, args, external)
            rows = store.records("verifications", -len(status))
            if args.brief:
                print(last["diff_summary"])
                axioms = {ax for r in rows for ax in r["axioms"]}
                for label, names in axiom_diagnostics(axioms):
                    print(label, ", ".join(names))
            for r in rows:
                if not args.brief or (not r["passed"] and r["has_sorry"] is not None):
                    print(r["node_id"], status[r["node_id"]], r["output"])
            if not args.brief:
                for line in last["diff_summary"].split("。"):
                    if line.startswith(("补录直接引用 ", "声明头变化", "未核验")):
                        print(line)
            audit_failed = any(v != "fully_verified" for v in status.values())
            friction = last["friction"]
            if args.brief and friction and (audit_failed or failed):
                # Comparisons remain in the operation log. Do not bury a failed
                # declaration or a caller's diagnostic under unrelated notices.
                friction = friction.partition("请复核依赖差异 ")[0].removesuffix("。")
            if friction:
                print(friction, file=sys.stderr)
            if failed and not audit_failed and all(node in status for node in failed):
                # Keep the CLI failure exit code. A bad caller alone does not
                # invalidate a kernel-checked proof body.
                print("TENON_CALLER_FAILURE", json.dumps(failed, ensure_ascii=False), file=sys.stderr)
            return int(bool(failed) or audit_failed)
    except MemoryError as exc:
        print("TENON_VERIFY_LIMIT", str(exc), file=sys.stderr)
        return 1
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
