"""Build the local project and inspect elaborated Lean declarations in one pass."""

from collections import OrderedDict
from copy import deepcopy
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
from pathlib import Path
from textwrap import indent
from threading import Lock
from time import monotonic
from typing import Dict, List, NamedTuple, Optional

from .models import VerificationRecord
from .portable import local_file_stat, open_local
from .store import digest, validate, write

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DISCARDED_REFERENCE = "声明仅出现在未使用的参数或局部绑定中，未实际引用 "
PROBE = Path(__file__).with_name("Probe.lean")
NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
HEARTBEAT_RETRY = 1_000_000
HEARTBEAT_FLAG = f"-DmaxHeartbeats={HEARTBEAT_RETRY}"
CALLER_HEARTBEATS = 4_000_000


def proof_use_term():
    """Shared Lean term. Keep the conditional check local to run_cmd."""
    return indent(PROBE.with_name("ProofUse.lean.inc").read_text(encoding="utf-8"), "    ")


def heartbeat_limit(message):
    """Read the budget from a deterministic Lean diagnostic, never a process timeout."""
    hit = re.match(
        r"\(deterministic\) timeout(?: at `[^`\n]+`)?"
        r", maximum number of heartbeats \((\d+)\) has been reached",
        message.strip(),
    )
    if hit and hit[1] in ("200000", str(HEARTBEAT_RETRY)):
        return int(hit[1])


def memory_pressure(*, sample_swap=False, details=None):
    """A missing counter must never prevent Lean from running."""
    if sys.platform == "linux":
        from .linux_pressure import sample

        level, swap = sample(details)
        return level, swap if sample_swap or level == 2 else None
    if sys.platform == "darwin":
        level = None
        try:
            level = int(
                subprocess.check_output(
                    ["/usr/sbin/sysctl", "-n", "kern.memorystatus_vm_pressure_level"],
                    stderr=subprocess.DEVNULL,
                    timeout=0.5,
                )
            )
            if level in (1, 4) and not sample_swap:
                return level, None
            if level == 2 or (sample_swap and level in (1, 4)):
                vm = subprocess.check_output(["/usr/bin/vm_stat"], stderr=subprocess.DEVNULL, timeout=0.5)
                count = re.search(rb"^Swapouts:\s+(\d+)", vm, re.M)
                if count:
                    return level, int(count[1])
        except (OSError, subprocess.TimeoutExpired, ValueError):
            pass
        if level in (1, 4):
            return level, None
    return None, None


def resource_failure(returncode, output):
    """A killed or exhausted Lean process cannot produce a proof diagnostic."""
    return returncode in (-9, 137) or bool(
        returncode
        and re.search(
            r"(?m)^\s*(?:(?:libc\+\+abi: |terminate called ).*?\b)?"
            r"(?:failed to allocate memory|std::bad_alloc)\b",
            output,
        )
    )


def located_errors(output):
    """Match both Lake and Lean locations, retaining columns and diagnostic offsets."""
    # Lake prefixes 'error:' to the file, whereas Lean puts it after the column.
    for hit in re.finditer(
        r"^(error: )?((?:[A-Za-z]:[\\/])?[^:\n]+):(\d{1,10}):(\d{1,10}): (.+)$", output, re.MULTILINE
    ):
        if hit[1] or hit[5].startswith(("error: ", "error(")):
            yield hit


def lean_errors(output):
    """Yield located errors, ignoring Lake traces and warnings for other modules."""
    for hit in located_errors(output):
        yield hit[2], int(hit[3]), hit[5].removeprefix("error: ")


def heartbeat_timeout(output, file="<stdin>", limit=200000):
    """Return the first error's line only if the budget was exhausted in this input."""
    for source, line, message in lean_errors(output):
        if source == file:
            return line if heartbeat_limit(message) == limit else None


def fingerprint(value):
    return digest(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def revision(store, nodes=None):
    """Match the source and its Lean bindings, independent of review/status writes."""
    if nodes is None:
        _, nodes = store.load()
    sources = {p: h for p, h in store.snapshot(False).items() if not p.startswith(".tenon/")}
    bindings = {
        n.id: [n.kind, n.lean_file, n.lean_decl_name, sorted(n.depends_on)]
        for n in nodes
        if n.kind != "blueprint" and n.status != "abandoned"
    }
    return "sha256:" + fingerprint([sources, bindings])


def lake(root, *args, source=None):
    cmd = ["lake", *args]
    from .host_resources import reserve

    with reserve("lean"):
        proc = subprocess.run(
            cmd,
            cwd=root,
            input=source,
            text=True,
            encoding="utf-8",
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
    if proc.returncode:
        raise ValueError(f"{' '.join(cmd)} exited {proc.returncode}\n{proc.stdout[-3000:]}")
    return proc.stdout


def header_hash(row):
    return fingerprint([row["name"], row["kind"], row["type"]])


def _body_keys(root, imports, probe, *, layers=None):
    """Only local modules with a complete Lake build may reuse body encodings."""

    def content(path):
        if path.is_symlink():
            raise ValueError("Not a local artifact")
        return digest(path.read_bytes()) if path.is_file() else None

    try:
        env = fingerprint(
            [
                probe,
                [
                    content(root / f)
                    for f in ("lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json")
                ],
                [os.environ.get(k) for k in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT", "LEAN_PATH")],
            ]
        )
    except (OSError, ValueError):
        return {}
    keys = {}
    for mod in imports:
        rel = Path(*mod.split("."))
        stem = root / ".lake/build/lib/lean" / rel
        try:
            # Lake tracks transitive imports, compiler and options. Hash the actual
            # artifacts as well, including non-public proof bodies, not .hash files.
            trace = stem.with_suffix(".trace")
            if not trace.is_file() or trace.is_symlink():
                continue
            dep = json.loads(trace.read_bytes())["depHash"]
            if not isinstance(dep, str) or not dep:
                continue
            files = [
                (root / rel).with_suffix(".lean"),
                stem.with_suffix(".olean"),
                stem.with_suffix(".olean.server"),
                stem.with_suffix(".olean.private"),
            ]
            stamps = [content(f) for f in files]
            if all(stamps[:2]):
                keys[mod] = fingerprint([env, dep, stamps])
                if layers is not None:
                    # Explanatory only. The combined key above remains authoritative.
                    layers[mod] = dict(
                        environment=env, lake=fingerprint(dep), source=stamps[0],
                        artifacts=fingerprint(stamps[1:]),
                    )
        except (OSError, ValueError, KeyError, TypeError, RecursionError):
            continue
    return keys


def _cached_bodies(path, modules, keys):
    try:
        if path.is_symlink() or not path.is_file():
            return {}
        cache = json.loads(path.read_bytes())
        bodies = {}
        for name, mod in modules.items():
            if mod not in keys or name not in cache:
                continue
            value, checksum = cache[name]
            if re.fullmatch(r"[0-9]{1,20}-[0-9]{1,20}-[0-9]{1,20}", value) and checksum == fingerprint(
                [name, mod, keys[mod], value]
            ):
                bodies[name] = value
        return bodies
    except (OSError, ValueError, KeyError, TypeError, RecursionError):
        return {}


def probe_source():
    return (
        "open Lean\nprivate def TenonProbe.liveProof : Expr → CoreM Expr :=\n"
        + proof_use_term()
        + "\n"
        + PROBE.read_text(encoding="utf-8")
    )


def _import_probe(modules, imported):
    # One command for the whole preset. Only encode signatures actually used
    # by the audited declarations. Keep the shared proof-body cache unchanged.
    return f"""
run_cmd do
  let env ← getEnv
  let mut used : NameSet := {{}}
  for key in "{' '.join(modules)}".splitOn " " do
    let some c := env.find? key.toName | continue
    used := used ++ c.getUsedConstantsAsSet
  for key in "{' '.join(imported)}".splitOn " " do
    unless used.contains key.toName do continue
    let some c := env.find? key.toName | continue
    let some idx := env.getModuleIdxFor? c.name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    IO.println ("TENON_IMPORTED " ++ (Json.mkObj (("module", toJson mod.toString) :: TenonProbe.header c)).compress)
"""


def inspect(root, targets, phases=None, external=(), after_build=None, *, incremental=False, export=False):
    """A build callback may return a final check to run before accepting audit rows."""

    def timed(label, *args, **kwargs):
        start = monotonic()
        try:
            return lake(root, *args, **kwargs)
        finally:
            if phases is not None:
                phases[label] = round(1000 * (monotonic() - start))

    modules = {}
    for node in targets:
        path = Path(node.lean_file or "")
        module = ".".join(path.with_suffix("").parts) if path.suffix == ".lean" else ""
        if not NAME.fullmatch(module) or not NAME.fullmatch(node.lean_decl_name or ""):
            raise ValueError(f"Invalid Lean path or declaration for {node.id}")
        if not (root / path).is_file():
            raise ValueError(f"Missing source file: {path}")
        modules[node.lean_decl_name] = module

    imports = sorted(set(modules.values()))
    # In a clean export, users will run the project's default build. Missing
    # public modules then fail the actual downstream import below.
    if export:
        timed("build", "build")
    else:
        timed("build", "build", *("+" + mod for mod in imports))
    finish_checks = after_build() if after_build is not None else None
    probe = probe_source()
    cache = root / ".tenon/audit-cache.json"
    keys = _body_keys(root, imports, probe) if incremental else {}
    bodies = _cached_bodies(cache, modules, keys) if keys else {}
    source = ["import Lean", *("import " + mod for mod in imports), probe]
    for name in sorted(external):
        if not NAME.fullmatch(name) or name in modules:
            raise ValueError(f"Invalid or ambiguous imported declaration: {name}")
        if not isinstance(external, dict):
            source.append("#tenonImported " + name)
    if isinstance(external, dict):
        source.append(_import_probe(modules, external))
    for name, mod in modules.items():
        hint = ' "' + bodies.get(name, "") + '"' if mod in keys else ""
        source += ["#print axioms " + name, "#tenon " + name + hint]
        if export:
            source.append("noncomputable example := @_root_." + name)
    output = timed("audit", "env", "lean", "--stdin", source="\n".join(source) + "\n")
    if callable(finish_checks):
        finish_checks()
    rows, imported, messages = {}, {}, []
    for line in output.splitlines():
        if line.startswith("TENON "):
            row = json.loads(line[6:])
            rows[row["name"]] = row
        elif line.startswith("TENON_IMPORTED "):
            row = json.loads(line[len("TENON_IMPORTED ") :])
            expected = external.get(row["name"]) if isinstance(external, dict) else None
            if expected and row.get("module") != expected:
                continue
            imported[row["name"]] = header_hash(row)
        else:
            messages.append(line)
    if rows.keys() != modules.keys():
        raise ValueError("Incomplete Lean audit: " + "\n".join(messages)[-1000:])
    for node in targets:
        name = node.lean_decl_name
        row = rows[name]
        if external:
            row["external"] = {k: imported[k] for k in row["refs"] if k in imported}
        if modules[name] != row["module"]:
            raise ValueError(f"{name} belongs to {row['module']}, not {modules[name]}")
        row["output"] = next((line for line in messages if line.startswith(f"'{name}' ")), "")
        if not row["output"]:
            raise ValueError(f"Missing #print axioms output for {name}")
    if keys and not cache.is_symlink():
        refreshed = {}
        for name, row in rows.items():
            mod, value = modules[name], row["value"]
            if mod in keys and row.get("cacheable") and value:
                refreshed[name] = [value, fingerprint([name, mod, keys[mod], value])]
        try:
            write(cache, refreshed)
        except OSError:
            pass  # An optional optimization, never evidence.
    return {n.id: rows[n.lean_decl_name] for n in targets}


def assess(nodes, rows):
    """Include both planned edges and actual references between known nodes."""
    by_name = {n.lean_decl_name: n.id for n in nodes}
    edges, changes = {}, []
    for n in nodes:
        row = rows[n.id]
        header = header_hash(row)
        if n.header_hash and n.header_hash != header:
            changes.append(n.id)
        n.header_hash = header
        edges[n.id] = set(n.depends_on) | {by_name[r] for r in row["refs"] if r in by_name}
        expected = "theorem" if n.kind == "lemma" else n.kind
        row["invalid"] = (
            f"登记种类 {n.kind} 与 Lean 种类 {row['kind']} 不符"
            if row["kind"] != expected
            else "缺少声明体"
            if not row["value"]
            else ""
        )
        # Keep all physical references in the trust graph. Do not accept a
        # registered dependency witnessed only by a discarded argument.
        discarded = sorted(
            r for r in row.get("discarded", ()) if r in by_name or r in row.get("external", ())
        )
        if discarded and not row["invalid"]:
            row["invalid"] = DISCARDED_REFERENCE + "、".join(discarded)
    for n in nodes:
        closure, todo = set(), [n.id]
        while todo:
            k = todo.pop()
            if k not in closure:
                closure.add(k)
                todo.extend(edges.get(k, ()))
        row = rows[n.id]
        linked = [rows[k] for k in sorted(closure) if k in rows]
        axioms = {ax for r in linked for ax in r["axioms"]}
        if (
            len(linked) != len(closure)
            or any(r["invalid"] for r in linked)
            or axioms - STANDARD - {"sorryAx"}
        ):
            n.status = "blocked"
        elif row["localSorry"]:
            n.status = "skeleton_valid"
        elif "sorryAx" in axioms:
            n.status = "locally_proved"
        else:
            n.status = "fully_verified"
        proof = [[r["name"], r["kind"], r["type"], r["value"], sorted(r["axioms"])] for r in linked]
        # Keep historical hashes unchanged for proofs with no external inputs.
        imported = {k: v for r in linked for k, v in r.get("external", {}).items()}
        row["hash"] = fingerprint([proof, imported] if imported else proof)
    return changes


def axiom_diagnostics(axioms):
    """Separate informational dependencies from actual audit failures."""
    known = set(axioms)
    if known & STANDARD:
        yield "允许的标准公理（仅供核对）", sorted(known & STANDARD)
    if "sorryAx" in known:
        yield "证明未完成", ["sorryAx"]
    if disallowed := known - STANDARD - {"sorryAx"}:
        yield "未允许的公理", sorted(disallowed)


def verify(store, *, add_refs=False, external=(), after_build=None, incremental=False):
    started = monotonic()
    ws, nodes = store.load()
    targets = [n for n in nodes if n.kind != "blueprint" and n.status != "abandoned"]
    if not targets:
        raise ValueError("No Lean declarations to verify")
    rows, changes, error = {}, [], None
    phases = {}
    try:
        rows = inspect(store.root, targets, phases, external, after_build, incremental=incremental)
        changes = assess(targets, rows)
    except (ValueError, OSError) as exc:
        error = str(exc)
        for n in targets:
            n.status = "blocked"

    result = {n.id: n.status for n in targets}
    by_name = {n.lean_decl_name: n.id for n in targets}
    direct = {key: {by_name[k] for k in row["refs"] if k in by_name} for key, row in rows.items()}
    ok = all(s == "fully_verified" for s in result.values())
    differences, causes = [], []
    added = []
    if add_refs and ok:
        # assess already checked the union. Persist only known, missing direct edges.
        old = {n.id: n.depends_on for n in targets}
        for n in targets:
            extra = sorted(direct[n.id] - set(n.depends_on))
            if extra:
                added.append(f"{n.id} → {','.join(extra)}")
                n.depends_on = n.depends_on + extra
        try:
            validate(ws, nodes)
        except ValueError as exc:
            for n in targets:
                n.depends_on = old[n.id]
            added.clear()
            causes.append(f"未补录依赖 {exc}")
    version = revision(store, nodes)
    for n in targets:
        row = rows.get(n.id, {})
        if row:
            refs = direct[n.id]
            if set(n.depends_on) != refs:
                differences.append(f"{n.id} 计划 {sorted(n.depends_on)}，直接引用 {sorted(refs)}")
            if disallowed := set(row["axioms"]) - STANDARD - {"sorryAx"}:
                causes.append(f"{n.id} 未允许的公理 " + "、".join(sorted(disallowed)))
            if row["invalid"]:
                causes.append(f"{n.id} {row['invalid']}")
            unknown = set(n.depends_on) - result.keys()
            if unknown:
                causes.append(f"{n.id} 依赖未受检节点 {sorted(unknown)}")
        store.append(
            "verifications",
            VerificationRecord(
                n.id,
                "lean_kernel",
                version,
                row.get("hash", fingerprint([version, n.id])),
                n.status == "fully_verified",
                "sorryAx" in row["axioms"] if row else None,
                sorted(row.get("axioms", [])),
                error or row["output"],
                direct_refs=sorted(direct[n.id]) if row else None,
                external_refs=row.get("external"),
                mathlib_refs=row.get("mathlib") or None,
            ),
        )
    issues = [f"{k}={v}" for k, v in result.items() if v != "fully_verified"]
    summary = f"完整核验通过 {len(result) - len(issues)}/{len(result)} 项"
    if incremental:
        summary += f"。复用声明体指纹 {sum(bool(r.get('reused')) for r in rows.values())}/{len(targets)} 项"
    if issues:
        summary += "。" + "，".join(issues)
    if added:
        summary += "。补录直接引用 " + "，".join(added)
    if changes:
        summary += "。声明头变化：" + ", ".join(changes)
    if len(targets) < len(nodes):
        summary += "。未核验：" + ", ".join(n.id for n in nodes if n.id not in result)
    friction = error or "。".join(causes) or ("存在未通过完整核验的声明" if not ok else None)
    if differences:
        friction = (friction + "。" if friction else "") + "请复核依赖差异 " + "。".join(differences)
    store.save_nodes(
        nodes,
        "编译目标模块并对每个声明执行 #print axioms，复核依赖闭包",
        summary,
        action_kind="run_check",
        duration_ms=round(1000 * (monotonic() - started)),
        outcome="success" if ok else "failed",
        channel="lake",
        phase_ms=phases or None,
        friction=friction,
    )
    return result


def statement_key(workspace, node):
    return fingerprint([node.source or workspace.source, node.lean_decl_name, node.literal_statement])


class Evidence(NamedTuple):
    status: str
    review: str
    direct: Optional[List[str]]
    external: Optional[Dict[str, str]]
    mathlib: Optional[List[str]] = None


# Reuse decoded history only, never the verdict about today's files. An
# isolated verification copy can have the same prefix as its parent. Paths
# and mtimes alone cannot identify that prefix after a rollback or rewrite.
# Keep extended prefixes in a separate LRU for rollback. Repeated appends to
# one log should not displace the latest snapshots of other active logs.
_histories = OrderedDict()
_history_prefixes = OrderedDict()
_history_lock = Lock()
_HISTORY_LIMIT = 4


def _remember_history(cache, key, snapshot):
    """Called under _history_lock with a complete, validated prefix."""
    cache[key] = snapshot
    cache.move_to_end(key)
    if len(cache) > _HISTORY_LIMIT:
        cache.popitem(last=False)


def _latest_verifications(store):
    """Keep the last kernel record and the last review independently per node."""
    path = store.state / "verifications.jsonl"
    with os.fdopen(open_local(path, os.O_RDONLY), "rb") as stream:
        before = os.fstat(stream.fileno())
        if not stat.S_ISREG(before.st_mode):
            raise ValueError("核验记录必须是普通文件")
        with _history_lock:
            candidates = {**_history_prefixes, **_histories}
        sizes = sorted({n for n, _ in candidates if n <= before.st_size})
        checksum = hashlib.sha256()
        records, reviews = {}, {}
        matched = None
        start, prefix = 0, checksum.copy()
        for size in sizes:
            while stream.tell() < size:
                chunk = stream.read(min(size - stream.tell(), 1024 * 1024))
                if not chunk:
                    raise ValueError("核验记录在读取时被截断")
                checksum.update(chunk)
            key = (size, checksum.digest())
            if key in candidates:
                matched = key
                records, reviews = candidates[key]
                start, prefix = size, checksum.copy()

        line = b""
        if start < before.st_size:
            # Copy on append. Never mutate a published snapshot or publish a
            # partially decoded suffix. Old malformed lines must still fail.
            records, reviews = records.copy(), reviews.copy()
            stream.seek(start)
            for line in stream:
                prefix.update(line)
                row = json.loads(line)
                if row["verifier"] == "lean_kernel":
                    records[row["node_id"]] = row
                elif row["verifier"] == "consistency_check":
                    reviews[row["node_id"]] = row
        after = local_file_stat(path)
        if (
            stream.tell() != before.st_size
            or not os.path.samestat(before, after)
            or before.st_size != after.st_size
            or before.st_mtime_ns != after.st_mtime_ns
            or before.st_ctime_ns != after.st_ctime_ns
        ):
            raise ValueError("核验记录在读取时已变化")
        with _history_lock:
            if line.endswith(b"\n"):
                if matched in _histories:
                    _remember_history(_history_prefixes, matched, _histories.pop(matched))
                key = (before.st_size, prefix.digest())
                _history_prefixes.pop(key, None)
                _remember_history(_histories, key, (records, reviews))
            elif matched in _histories:
                _histories.move_to_end(matched)
            elif matched in _history_prefixes:
                _history_prefixes.move_to_end(matched)
    return records, reviews


def evidence(store, ws, nodes):
    """Current kernel and source-review states, shared by tree and plan."""
    version = revision(store, nodes)
    records, opinions = _latest_verifications(store)
    states = {}
    for n in nodes:
        latest = records.get(n.id, {})
        opinion = opinions.get(n.id, {})
        status = n.status
        if n.status == "abandoned":
            status = "abandoned"
        elif n.kind == "blueprint":
            status = "blueprint"
        elif latest and latest.get("git_commit") != version:
            status = "需重新核验"
        elif status == "fully_verified" and (
            not latest.get("passed") or not latest.get("output", "").startswith(f"'{n.lean_decl_name}' ")
        ):
            status = "需重新核验"
        semantic = "待审"
        if opinion:
            if (
                status != "fully_verified"
                or opinion["content_hash"] != latest.get("content_hash")
                or opinion.get("statement_hash", statement_key(ws, n)) != statement_key(ws, n)
            ):
                semantic = "需复审"
            elif not opinion["passed"]:
                semantic = "审查未通过"
            else:
                semantic = "已审" if opinion.get("statement_hash") else "历史审查"
        states[n.id] = Evidence(
            status,
            semantic,
            deepcopy(latest.get("direct_refs")),
            deepcopy(latest.get("external_refs")),
            deepcopy(latest.get("mathlib_refs")),
        )
    return states


def attest(store, comments, passed):
    """Bind explicit reviews to current, kernel-checked declarations."""
    ws, nodes = store.load()
    by_id = {n.id: n for n in nodes}
    current = revision(store, nodes)
    checked, _ = _latest_verifications(store)
    if not isinstance(comments, dict) or not comments:
        raise ValueError("Expected a nonempty JSON mapping of node IDs to review comments")
    records = []
    for key, comment in comments.items():
        node, result = by_id.get(key), checked.get(key)
        if not isinstance(comment, str) or not comment.strip():
            raise ValueError(f"Missing assessment for {key}")
        if (
            not node
            or not result
            or not result["passed"]
            or node.status != "fully_verified"
            or result["git_commit"] != current
            or not result["output"].startswith(f"'{node.lean_decl_name}' ")
        ):
            raise ValueError(f"{key}: no matching successful audit, run verify first")
        records.append(
            VerificationRecord(
                key,
                "consistency_check",
                current,
                result["content_hash"],
                passed,
                None,
                [],
                comment,
                statement_hash=statement_key(ws, node),
            )
        )
    for record in records:
        store.append("verifications", record)
    store.log(
        "consistency_check",
        "复核原文、自然语言陈述和 Lean 声明",
        ("通过 " if passed else "需修正 ") + ", ".join(comments),
        channel="source_review",
        outcome="success" if passed else "failed",
    )
