"""Read-only Lean declaration catalog for local clients.

Only registered, local workspaces are traversed. SQLite is used for committed
draft revisions, never for prompts, diagnostics or unsubmitted model output.
No ProofProject session, writer lock, recovery or Lean process is opened.
"""

from collections import defaultdict
from contextlib import contextmanager
from datetime import datetime
from functools import lru_cache
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
from threading import Lock

from tenon.portable import local_file_stat, open_local
from .declarations import MODULE, ProofError, conditional_source, extend_target, outputs, render
from .proof import LAKE_FILES, condition_imports, draft_base, preview_imports
from .lean_index import parse_module, resolve_refs
from .monitor_data import _SECRET, _conditional_results, _current_premises, _json, _read
from .state import RunError


_MB = 1024 * 1024
_MAX_BLOCKS = 16000
_HEX = re.compile(r"[0-9a-f]{64}")
_NAME = re.compile(r"[\w'-][\w'. +()-]*")
_LOCAL_PATH = re.compile(r"(?<!\w)(?:/(?:Users|home|private|var/folders|tmp|root)/|~/|[A-Z]:[\\/])\S+")


def _digest(data):
    return sha256(data).hexdigest()


def _safe_name(name):
    return isinstance(name, str) and all(_NAME.fullmatch(part) for part in name.split("/"))


def _identity(info):
    return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns


def _stamp(path, limit=16 * _MB):
    """Fingerprint an ordinary file. Refuse links even beneath hidden build directories."""
    try:
        attrs = local_file_stat(path)
        if (
            stat.S_ISREG(attrs.st_mode)
            and attrs.st_nlink == 1
            and (limit is None or attrs.st_size <= limit)
            and path.resolve() == path
        ):
            return _identity(attrs)
    except (OSError, RuntimeError):
        pass
    return None


@contextmanager
def _checked_file(path, stamp):
    with os.fdopen(open_local(path, os.O_RDONLY), "rb") as stream:
        if _identity(os.fstat(stream.fileno())) == stamp:
            yield stream
            # A writer may have replaced the path while we held the old handle.
            if _stamp(path, limit=None) == stamp:
                return
    raise RunError("文件正在更新")


def _read_bytes(path, stamp):
    if not stamp:
        return b""
    with _checked_file(path, stamp) as stream:
        return stream.read(stamp[2] + 1)


def _bytes(path):
    return _read_bytes(path, _stamp(path))


def _ledger(path):
    return _ledger_reader(path)()


@lru_cache(maxsize=4)
def _ledger_reader(path):
    """Reuse parsed evidence on append only after checking every byte of the prefix."""
    lock = Lock()
    previous = None

    def read():
        nonlocal previous
        with lock:
            stamp = _stamp(path, limit=None)
            if not stamp or not stamp[2]:
                raise RunError("缺少核验记录")
            if not previous or previous[0] != stamp:
                with _checked_file(path, stamp) as stream:
                    digest, index = sha256(), {}
                    if previous and previous[0][:2] == stamp[:2] and previous[0][2] < stamp[2]:
                        remaining = previous[0][2]
                        while remaining:
                            chunk = stream.read(min(remaining, _MB))
                            if not chunk:
                                raise RunError("核验记录不完整")
                            digest.update(chunk)
                            remaining -= len(chunk)
                        if digest.digest() == previous[1]:
                            index = previous[2][0].copy()
                        else:
                            stream.seek(0)
                            digest = sha256()
                    result, complete = _index_ledger(path, stream, index, digest)
                previous = (stamp, digest.digest() if complete else None, result)
            return previous[2]

    return read


def _index_ledger(path, stream, index, digest):
    audits = path.name == "verifications.jsonl"
    key, field, expected = (
        ("node_id", "verifier", "lean_kernel") if audits else ("call_id", "channel", "lake")
    )
    fields = (
        (
            "run_id",
            "call_id",
            "passed",
            "has_sorry",
            "output",
            "content_hash",
            "axioms",
            "direct_refs",
            "external_refs",
            "git_commit",
            "created_at",
        )
        if audits
        else ("run_id", "snapshot", "actor", "tool", "action_kind", "outcome")
    )
    last_snapshot, complete = None, False
    # Decode every record, retaining only the latest matching row per key.
    # Projecting every revision wastes work on large append-only histories.
    latest = {}
    for line in iter(lambda: stream.readline(16 * _MB + 1), b""):
        try:
            entry = _json(line.decode("utf-8")) if len(line) <= 16 * _MB else None
        except UnicodeDecodeError:
            entry = _json(line)
        if not isinstance(entry, dict) or not entry:
            raise RunError("核验记录不完整")
        digest.update(line)
        complete = line.endswith(b"\n")
        last_snapshot = entry.get("snapshot")
        if entry.get(field) == expected and isinstance(entry.get(key), str):
            latest[entry[key]] = entry
    for ident, entry in latest.items():
        index[ident] = {k: entry.get(k) for k in fields}
    return (index, last_snapshot), complete


def _visible(text):
    return "\0" not in text and not _SECRET.search(text) and not _LOCAL_PATH.search(text)


def _files(root):
    """Never descend into .lake, nested Lake packages or a symlink."""
    for folder, dirs, files in os.walk(root, followlinks=False):
        parent = Path(folder)
        if parent != root and ("lakefile.lean" in files or "lakefile.toml" in files):
            dirs.clear()
            continue
        dirs[:] = sorted(d for d in dirs if _NAME.fullmatch(d) and not (parent / d).is_symlink())
        for name in sorted(files):
            if _NAME.fullmatch(name) and name.endswith(".lean"):
                yield parent / name


def _tables(db):
    """Select the small set of fields used by the catalog, also on older runs."""
    tables = {row[0] for row in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    jobs, drafts = {}, {}
    if "jobs" in tables:
        for row in db.execute("SELECT goal,state,workspace FROM jobs ORDER BY id"):
            jobs[row["goal"]] = row["state"], row["workspace"]
    if "drafts" in tables:
        columns = {row["name"] for row in db.execute("PRAGMA table_info(drafts)")}
        if {"task", "revision", "updated", "proof", "parts", "base"} <= columns:
            fields = ",blocks" if "blocks" in columns else ""
            rows = db.execute(f"""SELECT task,revision,updated,proof,parts,base{fields} FROM drafts
                                 WHERE revision>0 AND length(proof)<=200000
                                   AND coalesce(length(parts),0)<=2000000""")
            for row in rows:
                drafts[row["task"]] = dict(row)
    if any(state in ("conditional", "applying", "delivered") for state, _ in jobs.values()):
        drafts.update(_conditional_results(db))
    return jobs, drafts


def _draft(target, goal, draft, goals, targets, load, internal=None):
    if not draft or goals[goal].get("proof"):
        return target, {}, False
    try:
        if "conditional" in draft:
            result = draft["conditional"]
            ids = _current_premises(goal, result, goals, targets, internal)
            if not ids:
                return target, {}, True
            code = conditional_source(
                target, [targets[k] for k in ids], result["proof"], **preview_imports(targets, goals, goal)
            )
            updated = datetime.fromisoformat(draft["updated"].replace("Z", "+00:00")).timestamp()
            return target, {target["file"]: (code, updated, result.get("revision"))}, False
        blocks = json.loads(draft.get("blocks") or "{}")
        available = (
            {
                m["decl"]: m
                for key, entry in targets.items()
                if entry["workspace"] == target["workspace"] and goals[key].get("proof")
                for m in outputs(entry)
            }
            if blocks.get("reuse")
            else {}
        )
        proposed = extend_target(
            target, blocks.get("modules", []), [available[name] for name in blocks.get("reuse", [])]
        )
        if draft["base"] != draft_base(goal, goals, target, proposed, load):
            return target, {}, True
        parts = json.loads(draft["parts"] or "[]")
        files = render(proposed, draft["proof"], parts)
        supplied = {p["decl"] for p in parts if p["body"].strip()}
        if draft["proof"].strip():
            supplied.add(target["decl"])
        updated = datetime.fromisoformat(draft["updated"].replace("Z", "+00:00")).timestamp()
        if proposed.get("packed"):
            # One draft file can contain a saved helper and a still empty main
            # declaration. Never expose the editor's artificial holes as code.
            path = proposed["file"]
            content, status = files[path], {}
            for part in outputs(proposed):
                name = part["decl"]
                status[name] = "draft" if name in supplied else "signature"
                if name not in supplied:
                    header = part["header"].rstrip()
                    placeholder = "  by exact ?_" if header.endswith(":=") else "  exact ?_"
                    # Imports precede all declarations in a packed file.
                    header = header.splitlines()[-1]
                    content = content.replace(
                        header + "\n" + placeholder, re.sub(r":=\s*(?:by)?$", "", header).rstrip(), 1
                    )
            return proposed, {path: (content, updated, draft["revision"], status)}, False
        return (
            proposed,
            {
                part["file"]: (files[part["file"]], updated, draft["revision"])
                for part in outputs(proposed)
                if part["decl"] in supplied
            },
            False,
        )
    except (ValueError, TypeError, KeyError, AttributeError, ProofError, OverflowError):
        return target, {}, True


def _evidence(root, run_id, hashes):
    """A Lean expression hash alone is not proof that these file bytes were checked."""
    state = root / ".tenon"
    raw = _bytes(state / "nodes.json")
    rows = _json(raw, list)
    nodes = {n["id"]: n for n in rows if isinstance(n, dict) and isinstance(n.get("id"), str)}
    if not nodes or len(nodes) != len(rows):
        return nodes, {}
    try:
        audits, _ = _ledger(state / "verifications.jsonl")
        checks, _ = _ledger(state / "operations.jsonl")
    except (OSError, RunError):
        return nodes, {}
    return nodes, _verified(state, run_id, hashes, nodes, _digest(raw), audits, checks)


def _verified(state, run_id, hashes, nodes, nodes_hash, audits, checks):
    """Tie the current declaration, its source bytes and the verifier operation together."""
    verified, manifests = {}, {}
    for key, node in nodes.items():
        name, file = node.get("lean_decl_name"), node.get("lean_file")
        audit = audits.get(key, {})
        if not isinstance(audit.get("call_id"), str) or not isinstance(file, str):
            continue
        check = checks.get(audit.get("call_id"), {})
        snapshot = check.get("snapshot")
        if not (
            node.get("status") == "fully_verified"
            and name
            and file in hashes
            and audit.get("call_id")
            and isinstance(snapshot, str)
            and _HEX.fullmatch(snapshot)
            and audit.get("run_id") == check.get("run_id") == run_id
            and audit.get("passed") is True
            and audit.get("has_sorry") is False
            and isinstance(audit.get("output"), str)
            and audit["output"].startswith(f"'{name}' ")
            and isinstance(audit.get("content_hash"), str)
            and _HEX.fullmatch(audit["content_hash"])
            and check.get("actor") == "system:verifier"
            and check.get("tool") in ("proof.submit", "verify.run")
            and check.get("action_kind") == "run_check"
            and check.get("outcome") == "success"
        ):
            continue
        if snapshot not in manifests:
            data = _bytes(state / "snapshots" / snapshot)
            manifests[snapshot] = _json(data) if _digest(data) == snapshot else {}
        manifest = manifests[snapshot]
        if manifest.get(".tenon/nodes.json") == nodes_hash and manifest.get(file) == hashes[file]:
            verified[key] = check["tool"]
    return verified


@lru_cache(maxsize=4)
def _document_hash(path, stamp):
    """The merged paper may exceed the per-Lean-source byte limit."""
    if not stamp:
        return None
    digest = sha256()
    with _checked_file(path, stamp) as stream:
        for block in iter(lambda: stream.read(_MB), b""):
            digest.update(block)
    return digest.hexdigest()


def delivery_current(folder, config, meta, commission=None, *, checked=None):
    """Compare the last checked source snapshots without launching Lean or writing locks."""
    from .scope import matches_rules

    try:
        plan = config.get("plan")
        if not _safe_name(plan) or plan != meta.get("plan"):
            return False
        project = folder / "project"
        active = _json(_bytes(project / plan))
        goals = active["goals"]
        if (project / ".proof-pending.json").exists() or meta.get("goal") not in goals:
            return False
        if commission or config.get("inventory"):
            scope = _json(commission["data"]).get("scope") if commission else None
            if not matches_rules(scope, config, meta["goal"], active.get("validation", "reviewed")):
                return False
            for item in scope["items"]:
                goal = goals.get(item["goal"], {})
                if item["statement"] != goal.get("statement") or item["source"] != goal.get("source", ""):
                    return False
        doc = config.get("document")
        paper = folder / "input/paper.tex"
        if doc and _document_hash(paper, _stamp(paper, limit=None)) != doc["sha256"]:
            return False
        spaces = defaultdict(set)
        for goal in goals.values():
            if goal.get("proof"):
                name, node = goal["proof"].split("#")
                spaces[name].add(node)
        for name, bound in spaces.items():
            if not _safe_name(name) or name not in meta["workspaces"]:
                return False
            root = (project / plan).parent / name
            if root.resolve() != root:
                return False
            state = root / ".tenon"
            _, key = _ledger(state / "operations.jsonl")
            audits, _ = _ledger(state / "verifications.jsonl")
            if not isinstance(key, str) or not _HEX.fullmatch(key):
                return False
            for node in bound:
                audit = audits.get(node, {})
                if (
                    audit.get("passed") is not True
                    or audit.get("has_sorry") is not False
                    or audit.get("run_id") not in (None, folder.name)
                ):
                    return False
            blob = _bytes(state / "snapshots" / key)
            manifest = _json(blob)
            if _digest(blob) != key or ".tenon/nodes.json" not in manifest:
                return False
            for relative, digest in manifest.items():
                if not (_safe_name(relative) or relative in (".tenon/nodes.json", ".tenon/workspace.json")):
                    return False
                path = root / relative
                stamp = _stamp(path)
                if not stamp or _digest(_read_bytes(path, stamp)) != digest:
                    return False
            if any(path.relative_to(root).as_posix() not in manifest for path in _files(root)):
                return False
            if checked is not None:
                checked[name] = manifest
        return bool(spaces)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, RunError):
        return False


def _project(home, run_id, *, source_only=False):
    with _read(home, run_id) as (folder, db, row):
        if (folder / "runtime.sqlite3").stat().st_nlink != 1:
            raise RunError("无效的运行记录")
        config = _json(row.get("config"))
        jobs, drafts = ({}, {}) if source_only else _tables(db)
    root = folder / "project"
    meta_path = root / ".proof-project.json"
    meta = _json(_bytes(meta_path))
    plan = config.get("plan")
    if not (_safe_name(plan) and plan.endswith(".json") and meta.get("plan") == plan):
        raise RunError("没有可读取的项目")
    base = (root / plan).parent
    goals = _json(_bytes(root / plan)).get("goals")
    if not isinstance(goals, dict):
        raise RunError("没有可读取的项目计划")
    delivery = _json(_bytes(folder / "delivery.json")) if row["state"] == "completed" else {}
    final = (
        delivery.get("id") == run_id
        and delivery.get("state") == "completed"
        and delivery.get("accepted") is True
        and isinstance(delivery.get("items"), list)
        and isinstance(delivery.get("counts"), dict)
    )
    workspaces = {
        ws: base / ws
        for ws in meta.get("workspaces", [])
        if _safe_name(ws) and (base / ws).resolve() == base / ws and (base / ws).is_dir()
    }
    pending = (root / ".proof-pending.json").exists()
    return meta.get("targets", {}), meta_path.stat().st_mtime, goals, workspaces, jobs, drafts, final, pending


class Library:
    """A slow catalog must not block opening a goal's source or another project."""

    def __init__(self, home):
        self.home = base = Path(home).expanduser().resolve()
        self._catalog = lru_cache(maxsize=2)(lambda run_id: _Catalog(base, run_id))

    def goal(self, run_id, goal):
        """Read only the registered, published file. Never infer a verdict from its presence."""
        targets, _, goals, spaces, *_ = _project(self.home, run_id, source_only=True)
        target = targets.get(goal, {})
        name, decl = target.get("file"), target.get("decl")
        root = spaces.get(target.get("workspace"))
        if (
            goal in goals
            and root
            and _safe_name(name)
            and isinstance(decl, str)
            and MODULE.fullmatch(decl)
            and root / name in _files(root)
        ):
            path = root / name
            raw = _read_bytes(path, _stamp(path, 2 * _MB))
            try:
                source = raw.decode()
            except UnicodeError:
                source = ""
            if source and _visible(source):
                matches = [
                    b for b in parse_module(name[:-5].replace("/", "."), source, {}) if b["name"] == decl
                ]
                if len(matches) == 1:
                    return dict(name=decl, file=name, code=matches[0]["code"])
        raise RunError("暂无已写入的目标源码")

    def read(self, run_id, uid=None):
        return self._catalog(run_id).read(uid)


class _Catalog:
    def __init__(self, home, run_id):
        self.home, self.run_id = home, run_id
        self.lock = Lock()
        self.previous = {}
        self.locations = {}
        self.snapshot = None

    def read(self, uid):
        location = self.locations.get(uid)
        if location:
            result, details = self._build(location)
        else:
            with self.lock:
                result, details = self._build()
            if uid is None:
                return result
        if uid not in details:
            raise RunError("未找到 LeanBlock")
        return details[uid]

    def _build(self, location=None):
        run_id = self.run_id
        targets, timestamp, goals, spaces, jobs, drafts, final, pending = _project(self.home, run_id)
        hashes = {ws: {} for ws in spaces}
        cache, sources, records = {}, {}, {}
        limits, budget, index_budget = set(), 128 * _MB, 128 * _MB
        previous = self.previous
        for ws, root in spaces.items():
            if location and ws != location[0]:
                continue
            for path in _files(root):
                name = path.relative_to(root).as_posix()
                if location and name != location[1]:
                    continue
                stamp = _stamp(path, limit=None)
                if not stamp:
                    continue
                if stamp[2] > 2 * _MB:
                    limits.add("单个文件超过 2 MiB")
                    continue
                if len(sources) >= _MAX_BLOCKS or stamp[2] > budget:
                    limits.add("文件数或源码总量达到上限")
                    break
                budget -= stamp[2]
                idx = (root / ".lake/build/lib/lean" / name).with_suffix(".ilean")
                indexed = _stamp(idx, min(4 * _MB, index_budget))
                if indexed and indexed[3] < stamp[3]:
                    indexed = None
                if indexed:
                    index_budget -= indexed[2]
                version = (path, stamp, indexed)
                if version not in previous:
                    raw = _read_bytes(path, stamp)
                    try:
                        source = raw.decode("utf-8")
                    except UnicodeError:
                        continue
                    if not _visible(source):
                        continue
                    module = name[:-5].replace("/", ".")
                    parsed = parse_module(module, source, _json(_read_bytes(idx, indexed)))
                    cache[version] = (_digest(raw), source, parsed)
                else:
                    cache[version] = previous[version]
                digest, source, parsed = cache[version]
                hashes[ws][name] = digest
                sources[ws, name] = (source, parsed, stamp[3] / 1e9, None, None, False)
            records[ws] = _evidence(root, run_id, hashes[ws])
        if location and not sources:
            # A physical proof can return to a draft after a plan revision.
            with self.lock:
                return self._build()
        if not location:
            self.previous = cache
            # Re-check the on-disk evidence before reusing any status. A plan,
            # missing virtual file or package edit must also invalidate drafts.
            basis = (
                targets,
                timestamp,
                goals,
                spaces,
                jobs if final else None,
                drafts,
                final,
                pending,
                records,
                cache.keys(),
                [_stamp(root / name) for root in spaces.values() for name in LAKE_FILES],
            )
            if not limits and self.snapshot and self.snapshot[0] == basis:
                _, missing, result, details = self.snapshot
                if all(not p.exists() and p.resolve() == p for p in missing):
                    return result, details
            missing = set()
            cacheable = True

        def load(ws, name):
            if name in LAKE_FILES:
                path = spaces[ws] / name
                stamp = _stamp(path)
                return _read_bytes(path, stamp) if stamp else None
            item = sources.get((ws, name))
            return item[0].encode() if item and name in hashes[ws] else None

        direct, owners, evidence = defaultdict(list), defaultdict(list), {}
        for ws, (nodes, verified) in records.items():
            for node_id, node in nodes.items():
                key = (ws, node.get("lean_file"), node.get("lean_decl_name"))
                evidence[key] = (node_id, verified.get(node_id))

        internal = None
        for goal, item in goals.items():
            if not isinstance(item, dict):
                continue
            binding, bound_node = item.get("proof"), None
            if isinstance(binding, str) and "#" in binding:
                ws, _, node_id = binding.partition("#")
                bound_node = records.get(ws, ({}, {}))[0].get(node_id)
                if bound_node:
                    direct[ws, bound_node.get("lean_file"), bound_node.get("lean_decl_name")].append(goal)
            target = targets.get(goal)
            if not isinstance(target, dict) or target.get("workspace") not in spaces:
                continue
            ws = target["workspace"]
            if not location:
                if internal is None and "conditional" in drafts.get(goal, {}):
                    internal = condition_imports(targets)
                target, saved, stale = _draft(target, goal, drafts.get(goal), goals, targets, load, internal)
            parts = outputs(target)
            if isinstance(target.get("core"), dict):
                parts.append(target["core"])
            for part in parts:
                name, decl = part.get("file"), part.get("decl")
                if location and location != (ws, name):
                    continue
                if not (
                    _safe_name(name)
                    and name.endswith(".lean")
                    and isinstance(decl, str)
                    and MODULE.fullmatch(decl)
                ):
                    continue
                if goal not in owners[ws, name]:
                    owners[ws, name].append(goal)
                if part is target and not bound_node:
                    direct[ws, name, decl].append(goal)
                if (ws, name) in sources:
                    continue
                path = spaces[ws] / name
                if path.exists() or path.resolve() != path:
                    cacheable = False
                    continue
                missing.add(path)
                if name in saved:
                    content, updated, revision, *per_decl = saved[name]
                    status = (
                        per_decl[0]
                        if per_decl
                        else ("conditional" if "conditional" in drafts[goal] else "draft")
                    )
                else:
                    # Show the actual signature, never a synthesized proof hole.
                    header = part.get("header")
                    if not isinstance(header, str):
                        continue
                    content = re.sub(r":=\s*(?:by)?\s*$", "", header).rstrip()
                    updated, revision, status = timestamp, None, "signature"
                if not _visible(content):
                    continue
                if len(sources) >= _MAX_BLOCKS or len(content) > min(2 * _MB, budget):
                    limits.add("声明或源码总量达到上限")
                    continue
                budget -= len(content)
                parsed = parse_module(name[:-5].replace("/", "."), content, {})
                allowed = status if isinstance(status, dict) else {decl}
                sources[ws, name] = (
                    content,
                    [b for b in parsed if b["name"] in allowed],
                    updated,
                    status,
                    revision,
                    stale,
                )

        blocks, details = [], {}
        for (ws, file), (source, parsed, updated, origin, revision, stale) in sorted(sources.items()):
            for entry in parsed:
                if len(blocks) >= _MAX_BLOCKS:
                    limits.add("声明数量达到上限")
                    break
                key = (ws, file, entry["name"])
                uid = _digest("\0".join(key).encode())[:24]
                if uid in details:
                    limits.add("存在重复声明")
                    continue
                bound, generated = direct[key], owners[ws, file]
                status = origin.get(entry["name"]) if isinstance(origin, dict) else origin
                status = status or ("draft" if bound or generated or key in evidence else "source")
                node, check = evidence.get(key, (None, None))
                if check and not origin and not pending:
                    status = "verified"
                    if (
                        final
                        and check == "verify.run"
                        and node in bound
                        and node in generated
                        and targets[node].get("decl") == entry["name"]
                        and targets[node].get("file") == file
                        and goals[node].get("proof") == f"{ws}#{node}"
                        and jobs.get(node) == ("accepted", ws)
                    ):
                        status = "accepted"
                block = dict(
                    entry,
                    id=uid,
                    module=file[:-5].replace("/", "."),
                    workspace=ws,
                    file=file,
                    goals=bound,
                    owners=generated,
                    updated=updated,
                    status=status,
                )
                if revision:
                    block["revision"] = revision
                if stale:
                    block["stale"] = True
                blocks.append(block)
                details[uid] = dict(file_code=source, code=entry["code"], notation=entry["notation"])
        resolve_refs(blocks)
        for block in blocks:
            details[block["id"]].update(block)
            if block["kind"] != "definition":
                del block["code"]
        result = dict(blocks=blocks, truncated=bool(limits), limits=sorted(limits))
        if not location:
            self.snapshot = (basis, missing, result, details) if cacheable and not limits else None
            self.locations = {
                b["id"]: (b["workspace"], b["file"]) for b in blocks if b["file"] in hashes[b["workspace"]]
            }
        return result, details
