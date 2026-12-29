"""Read-only evidence for the live graph and source catalog. No verdict cache."""

from collections import defaultdict
from functools import lru_cache
from graphlib import TopologicalSorter
import os
import stat

from . import monitor_library as library
from .proof import LAKE_FILES, LOGS
from .state import RunError


@lru_cache(maxsize=4096)
def _children(folder, stamp):
    """Only enumerate a directory again when its membership may have changed."""
    with os.scandir(folder) as entries:
        result = tuple(
            (entry.name, entry.is_dir(follow_symlinks=False))
            for entry in entries
            if not entry.name.startswith(".")
            and (
                entry.is_dir(follow_symlinks=False)
                or entry.name.endswith(".lean")
                or entry.name in LAKE_FILES
            )
        )
    if library._identity(folder.lstat()) != stamp:
        raise RunError("工作区正在更新")
    return result


@lru_cache(maxsize=32768)
def _source_hash(path, stamp):
    return library._digest(library._read_bytes(path, stamp))


def _sources(root):
    # Never traverse build caches or follow links. Cache only input facts.
    todo = [root]
    for folder in todo:
        info = folder.lstat()
        if not stat.S_ISDIR(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise RunError("工作区路径异常")
        for name, directory in _children(folder, library._identity(info)):
            path = folder / name
            if directory:
                todo.append(path)
            elif name.endswith(".lean") or (folder == root and name in LAKE_FILES):
                info = path.lstat()
                if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or info.st_size > 16 * 1024**2:
                    raise RunError("源码不可用")
                # On Windows lstat and the open reader can disagree about ctime.
                stamp = library._stamp(path) if library._WINDOWS else library._identity(info)
                if not stamp:
                    raise RunError("源码不可用")
                yield path.relative_to(root).as_posix(), _source_hash(path, stamp)


def _manifest(root, undo):
    from .monitor_report import _manifest as recorded

    limits = undo["sizes"] if undo else {}
    if undo:
        for name in LOGS:
            size = limits[name]
            path = root / ".tenon" / name
            stamp = library._stamp(path, limit=None)
            # None would read the entire staged tail. Even a parseable JSON
            # fragment without the terminating newline is not a committed row.
            if type(size) is not int or not stamp or not 0 < size <= stamp[2]:
                raise RunError("核验记录边界无效")
            with library._checked_file(path, stamp) as stream:
                stream.seek(size - 1)
                if stream.read(1) != b"\n":
                    raise RunError("核验记录边界不完整")
    manifest = recorded(root, end=limits.get("operations.jsonl"))
    sources = {k: v for k, v in manifest.items() if k not in (".tenon/nodes.json", ".tenon/workspace.json")}
    if not sources or dict(_sources(root)) != sources:
        raise RunError("工程源码与核验记录不一致")
    return manifest


def _workspace(root, undo, manifest):
    raw = undo["workspace"] if undo else library._bytes(root / ".tenon/workspace.json")
    if raw and library._digest(raw) == manifest.get(".tenon/workspace.json"):
        return library._json(raw)


@lru_cache(maxsize=4096)
def _terminated(path, stamp):
    # Cache only a delimiter check, never a node or verdict. The shared
    # proof_calls reader parses and verifies the records in a single pass.
    with library._checked_file(path, stamp) as stream:
        stream.seek(stamp[2] - 1)
        return stream.read(1) == b"\n"


def _receipts(roots, run, checked, before, required=frozenset()):
    """One revision and call graph for current goals and the historical overlay."""
    from .delivery_tools import proof_calls

    manifests, operations, gaps, stamps = {}, {}, {}, {}

    def stamps_for(state):
        files = (*LOGS, "nodes.json", "workspace.json")
        return tuple(library._stamp(state / name, limit=None) for name in files)

    for space, root in roots.items():
        state = root / ".tenon"
        stamps[space] = stamps_for(state)
        stamp = stamps[space][LOGS.index("verifications.jsonl")]
        if not stamp or not stamp[2]:
            # A fresh, unbound workspace legitimately has no checks yet.
            if space in required or (state / "verifications.jsonl").is_symlink():
                gaps[space] = "receipts"
            continue
        undo = before.get(space)
        reason = "operations"
        try:
            op = stamps[space][LOGS.index("operations.jsonl")]
            if not op or not op[2]:
                raise RunError("操作记录不可用")
            end = undo["sizes"]["operations.jsonl"] if undo else op[2]
            operations[space], _ = library._ledger(state / "operations.jsonl", end=end)
            reason = "receipts"
            # A staged verification uses its own committed cuts in _manifest.
            if not undo and not _terminated(state / "verifications.jsonl", stamp):
                raise RunError("核验记录不完整")
            reason = "source"
            manifests[space] = checked.get(space) or _manifest(root, undo)
        except (RunError, OSError, ValueError):
            gaps[space] = reason
    rows = proof_calls(
        {s: roots[s] for s in manifests}, run, checked=manifests, prior=before, verified_only=False
    )
    grouped = defaultdict(dict)
    for ref, row in rows.items():
        grouped[ref.partition("#")[0]][row["node"]] = row
    valid, scoped = {}, set()
    for space, entries in grouped.items():
        manifest = manifests[space]
        checks = operations[space]
        undo = before.get(space)
        workspace = _workspace(roots[space], undo, manifest)
        if not workspace:
            gaps[space] = "workspace"
            continue
        source = workspace.get("source")
        bound = {key: row["binding"] for key, row in entries.items()}
        verified = library._verified(
            roots[space] / ".tenon", run, manifest, bound, manifest[".tenon/nodes.json"], entries, checks
        )
        for key, row in entries.items():
            ref = space + "#" + key
            if (
                not isinstance(row["direct_refs"], list)
                or row["file"] not in manifest
                or not row["file"].endswith(".lean")
                or not library._safe_name(row["file"])
            ):
                continue
            if key in verified:
                scoped.add(ref)
            elif not (
                # Standalone Plan inputs can carry kernel receipts predating
                # the runtime. Never reinterpret a broken runtime call as one.
                not checks
                and row["run_id"] is None
                and row["call_id"] is None
                and bound[key].get("status") == "fully_verified"
                and row["passed"] is True
                and row["has_sorry"] is False
                and isinstance(row["output"], str)
                and row["output"].startswith(f"'{row['decl']}' ")
                and isinstance(row["content_hash"], str)
                and row["content_hash"]
            ):
                continue
            row["source"] = bound[key].get("source") or source
            valid[ref] = row
    # Reading valid rows from one ledger and a different revision of the
    # other can silently shrink the overlay. Never combine those generations.
    if any(stamps_for(roots[s] / ".tenon") != stamp for s, stamp in stamps.items()):
        return {}, set(), {}, {"": "ledger_changed"}
    return valid, scoped, manifests, gaps


def _covers(rows, ref, required):
    """Only actual local calls and their direct external imports count as uses."""
    todo, seen = [ref], {ref}
    space = ref.partition("#")[0]
    while todo and required:
        for child in rows[todo.pop()]["calls"]:
            if child not in seen:
                seen.add(child)
                required.discard(child)
                if child.partition("#")[0] == space:
                    todo.append(child)
    return not required


def _matches(row, original, *, legacy):
    kind = original.get("kind", "claim")
    kinds = ("definition",) if kind == "definition" else ("theorem", "lemma")
    if legacy:
        return True  # Structural-only catalogs have no plan statements to compare.
    statement = original.get("statement")
    return (
        kind in ("claim", "leaf", "definition")
        and row["binding"]["kind"] in kinds
        and isinstance(statement, str)
        and statement.strip()
        and row["binding"].get("literal_statement") == statement
        and (
            "source" not in original
            or isinstance(original["source"], str)
            and original["source"].strip()
            and original["source"] == row["source"]
        )
    )


def current(rows, scoped, originals, targets, *, view=None, legacy=False):
    """Propagate missing kernel evidence to callers, never along plan edges alone."""
    from tenon.plan import premises

    required, bound, invalid = defaultdict(set), {}, set()
    items = {ref: {"proof": ref} for ref in rows} | originals
    # The runtime reserves workspace#goal for registered declarations. A
    # detached or redirected target must not turn its node into a free helper.
    for key, target in targets.items():
        expected = target["workspace"] + "#" + key
        if originals.get(key, {}).get("proof") != expected:
            invalid.add(expected)
    seen, unresolved = set(), set()
    for key, original in originals.items():
        ref = original.get("proof")
        if not ref:
            continue
        item = rows.get(ref)
        target = targets.get(key)
        goal = view.get(key) if view is not None else None
        if target is None and not item:
            # A carried plan has no registered target to identify its old
            # node. Do not silently reclassify it as an unbound helper.
            unresolved.add(ref.partition("#")[0])
        if (
            not item
            or ref in seen
            or "preset" in item
            or not _matches(item, original, legacy=legacy)
            or target is not None
            and (
                ref != target["workspace"] + "#" + key
                or item["decl"] != target.get("decl")
                or item["file"] != target.get("file")
            )
            or goal is not None
            and (
                item["decl"] != goal.get("decl")
                or item["file"] != goal.get("file")
                or ref.partition("#")[0] != goal.get("workspace")
                or not goal.get("path")
                or goal.get("proof") != ref
            )
        ):
            invalid.add(ref)
            continue
        seen.add(ref)
        bound[key] = ref
        required[ref].update(items[k].get("proof") for k in premises(items, key))
    edges = {}
    for ref, row in rows.items():
        if unresolved and ref.partition("#")[0] in unresolved and ref not in seen and "preset" not in row:
            invalid.add(ref)
        prefix = ref.partition("#")[0] + "#"
        edges[ref] = set(row["calls"]) | {prefix + k for k in row["binding"].get("depends_on", [])}
    valid, overlay = set(), {}
    for ref in TopologicalSorter(edges).static_order():
        if ref not in rows or ref in invalid or not edges[ref] <= valid:
            continue
        row = rows[ref]
        if "preset" not in row:
            # proof_calls omits unresolved names. They must invalidate the
            # caller rather than look like a proof with fewer dependencies.
            local = {ref.partition("#")[0] + "#" + k for k in row["direct_refs"]}
            external = row["external_refs"] if row["external_refs"] is not None else {}
            imported = [rows[k]["decl"] for k in row["calls"] if k not in local]
            if (
                not isinstance(external, dict)
                or not local.issubset(row["calls"])
                or sorted(imported) != sorted(external)
            ):
                continue
        if ref in required and not _covers(rows, ref, required[ref]):
            continue
        valid.add(ref)
        if (ref in scoped or "preset" in row) and edges[ref] <= overlay.keys():
            overlay[ref] = row
    return {key for key, ref in bound.items() if ref in valid and (view is None or key in view)}, overlay
