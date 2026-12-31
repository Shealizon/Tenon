"""Project-scoped reads of Lean's transitive axiom sets, and isolated Owner note retries."""

from collections import defaultdict

from tenon import kernel_gate

from . import monitor_library as library
from .monitor_data import _commission, _file, _json, _local_owner, _matches_commission, _read, _same_delivery_stop
from .monitor_report import _layout, _manifest
from .project_actions import ProjectJournal, _action_locks
from .state import RUN_ID, RunError, attributed

STALE = "核验记录与当前工程不一致，请先复核工程。"
NO_REPORT = "请先完成核验并生成交付记录。"


def _project(home, run):
    with _read(home, run) as (folder, db, row):
        if not _local_owner(folder, db):
            raise RunError("仅本机项目所有者可操作")
        commission = _commission(db)
    data = _file(folder, "delivery.json")
    if (
        row["state"] not in ("completed", "blocked", "paused", "failed", "stopped")
        or data.get("id") != run
        or data.get("state") != row["state"]
        or not _same_delivery_stop(row, data)
        or not data.get("items")
        or not _matches_commission(data, commission)
    ):
        raise RunError(NO_REPORT)
    config = _json(row.get("config"))
    meta, goals, roots = _layout(folder, config)
    if (
        not roots
        or not goals
        or (folder / "project/.proof-pending.json").exists()
        or data.get("goal") != row["goal"]
        or meta.get("goal") != row["goal"]
        or row["state"] == "completed"
        and (
            data.get("accepted") is not True or not library.delivery_current(folder, config, meta, commission)
        )
    ):
        raise RunError(STALE)
    return folder, config, data, goals, roots


def _records(root, run, *, checked=None, verified_only=False, prior=None):
    # Identical source and declaration bindings to kernel_gate.revision. A stale
    # successful line or an old workspace copied into the project is not evidence.
    # The monitor may already have checked this exact manifest in delivery_current.
    limits = prior["sizes"] if prior else {}
    operations = limits.get("operations.jsonl")
    manifest = checked if checked is not None else _manifest(root, end=operations)
    if ".tenon/nodes.json" not in manifest:
        raise RunError(STALE)
    sources = {}
    for path, digest in manifest.items():
        if path in (".tenon/nodes.json", ".tenon/workspace.json"):
            continue
        if not library._safe_name(path) or (
            checked is None and library._digest(library._bytes(root / path)) != digest
        ):
            raise RunError(STALE)
        sources[path] = digest
    if checked is None and any(p.relative_to(root).as_posix() not in sources for p in library._files(root)):
        raise RunError(STALE)
    raw = prior["nodes"] if prior else library._bytes(root / ".tenon/nodes.json")
    if library._digest(raw) != manifest[".tenon/nodes.json"]:
        raise RunError(STALE)
    nodes = {
        n["id"]: n
        for n in _json(raw, list)
        if n.get("kind") != "blueprint" and n.get("status") != "abandoned"
    }
    bindings = {
        key: [n["kind"], n["lean_file"], n["lean_decl_name"], sorted(n.get("depends_on", []))]
        for key, n in nodes.items()
    }
    revision = "sha256:" + kernel_gate.fingerprint([sources, bindings])
    entries, _ = library._ledger(root / ".tenon/verifications.jsonl", end=limits.get("verifications.jsonl"))
    if verified_only:
        checks, _ = library._ledger(root / ".tenon/operations.jsonl", end=operations)
        verified = library._verified(
            root / ".tenon", run, sources, nodes, manifest[".tenon/nodes.json"], entries, checks
        )
        nodes = {key: nodes[key] for key in verified if isinstance(entries[key]["direct_refs"], list)}
    records = {}
    for key, n in nodes.items():
        entry = entries.get(key, {})
        axs = entry.get("axioms")
        decl = n["lean_decl_name"]
        if (
            entry.get("run_id") not in (None, run)
            or entry.get("git_commit") != revision
            or not isinstance(axs, list)
            or not isinstance(decl, str)
            or not kernel_gate.NAME.fullmatch(decl)
            or not all(isinstance(a, str) and library._visible(a) for a in axs)
            or entry.get("has_sorry") is not ("sorryAx" in axs)
        ):
            continue
        records[key] = dict(entry, node=key, decl=decl, file=n["lean_file"], binding=n)
        if verified_only:
            # Keep the tool and displayed bytes tied to this very receipt. A
            # second read by node ID could combine two different operations.
            records[key].update(verification=verified[key], source_hash=sources[n["lean_file"]])
    return records


def _path(records, ref, axiom):
    """Trace only actual calls. The final hop denotes transitive dependence in Lean."""
    path, seen = [], set()
    while ref not in seen:
        seen.add(ref)
        node = records[ref]
        path.append(node["decl"])
        if node["decl"] == axiom:
            return path
        child = next((d for d in node["calls"] if d not in seen and axiom in records[d]["axioms"]), None)
        if child is None:
            break
        ref = child
    return path + [axiom]


def proof_calls(roots, run, *, checked=None, verified_only=True, prior=None):
    """Resolve direct kernel calls by workspace and node, or by unique external signature."""
    records, by_name = {}, defaultdict(list)
    for workspace, root in roots.items():
        if not (root / ".tenon/verifications.jsonl").exists():
            continue
        rows = _records(
            root,
            run,
            checked=(checked or {}).get(workspace),
            verified_only=verified_only,
            prior=(prior or {}).get(workspace),
        )
        for key, item in rows.items():
            ref = workspace + "#" + key
            records[ref] = item
            by_name[item["decl"]].append(ref)
    for ref, item in records.items():
        space = ref.partition("#")[0]
        calls = [space + "#" + key for key in item["direct_refs"] or ()]
        for name, signature in (item["external_refs"] or {}).items():
            matches = by_name.get(name, ())
            if (
                len(matches) == 1
                and signature
                and records[matches[0]]["binding"].get("header_hash") == signature
            ):
                calls.append(matches[0])
        item["calls"] = sorted({c for c in calls if c in records})
    return records


def axiom_audit(home, run, *, goal=None, axiom=None, fingerprint=None, rebuild=False):
    """Only explicit path requests need Lean. Summary uses the existing kernel evidence."""
    from .preset_audit import path_backend

    folder, config, data, goals, roots = _project(home, run)
    if fingerprint is not None and fingerprint != data.get("fingerprint"):
        raise RunError(STALE)
    records = proof_calls(roots, run, verified_only=False)
    rows, seen, targets = [], set(), {}
    for entry in data["items"]:
        key = entry["goal"]
        status = entry["status"]
        node = key + "-refutation" if status == "refuted" else key
        ref = goals.get(node, {}).get("proof")
        evidence = entry.get("evidence") or {}
        result = dict(goal=key, status=status, checked=False)
        rows.append(result)
        if key in seen or key not in goals or entry.get("statement") != goals[key].get("statement"):
            raise RunError(STALE)
        seen.add(key)
        item = records.get(ref)
        if status in ("proved", "refuted") and (
            not item
            or evidence.get("proof") != ref
            or evidence.get("decl") != item["decl"]
            or item.get("passed") is not True
        ):
            raise RunError(STALE)
        if not item:
            continue
        if item["axioms"]:
            targets[key] = (ref.partition("#")[0], item)
        axioms = set(item["axioms"])
        extra = sorted(axioms - kernel_gate.STANDARD)
        result.update(
            decl=item["decl"],
            checked=True,
            verified=item["passed"] is True,
            revision=item["git_commit"],
            checked_at=item["created_at"],
            standard=sorted(axioms & kernel_gate.STANDARD),
            custom=sorted(set(extra) - {"sorryAx"}),
            sorry="sorryAx" in extra,
            paths=[_path(records, ref, a) for a in extra],
        )
    if _file(folder, "delivery.json").get("fingerprint") != data.get("fingerprint"):
        raise RunError(STALE)
    if goal is not None or axiom is not None:
        from .axiom_paths import PathRecord, shortest
        from .preset_audit import _Unavailable

        if not isinstance(goal, str) or goal not in targets or axiom not in targets[goal][1]["axioms"]:
            raise RunError("请选择核验记录中的目标和公理")
        space, item = targets[goal]
        root = roots[space]
        revision = item["git_commit"]
        peers = [entry for ws, entry in targets.values() if ws == space]
        origin = config.get("duplicated_from")
        record = None
        if item["passed"] is True and data.get("fingerprint"):
            record = PathRecord(home, run, goal, data["fingerprint"], item)
        try:
            path = shortest(
                root,
                revision,
                peers,
                item["decl"],
                axiom,
                rebuild=True if rebuild else None if fingerprint else False,
                scope=(home, run, goal, data.get("fingerprint")),
                copy_home=home if isinstance(origin, str) and RUN_ID.fullmatch(origin) else None,
                record=record,
            )
            if config.get("preset"):
                meta = _file(folder / "project", ".proof-project.json")
                sources = library.preset_sources(home, config, meta, roots)
                for step in path:
                    file = step["module"].replace(".", "/") + ".lean"
                    if pin := sources.get((space, file, step["decl"])):
                        step["preset"] = pin
            trace = dict(method="Lean.Kernel.BFS", path=path)
        except _Unavailable as exc:
            trace = dict(unavailable=exc.reason, version=exc.version, message=str(exc))
            if getattr(exc, "cache_mismatch", False):
                trace["cache_mismatch"] = True
            if getattr(exc, "progress", None):
                trace["progress"] = exc.progress
        if _project(home, run)[2].get("fingerprint") != data.get("fingerprint") or _records(root, run).get(
            item["node"]
        ) != {k: v for k, v in item.items() if k != "calls"}:
            raise RunError(STALE)
        if record and ("path" in trace or trace.get("unavailable") == "cache"):
            trace.update(record.info)
            if "path" in trace:
                record.publish()
        return dict(
            project=run,
            goal=goal,
            axiom=axiom,
            fingerprint=data.get("fingerprint"),
            revision=revision,
            path_source="saved" if trace.get("reused") else "isolated" if "path" in trace else "unavailable",
            **trace,
        )
    return dict(
        project=run,
        fingerprint=data.get("fingerprint"),
        method="Lean.collectAxioms",
        inventory_source="saved",
        path_capabilities=dict(saved="validate_on_read", live=path_backend()),
        path_progress=True,
        total=len(rows),
        checked=sum(r["checked"] for r in rows),
        flagged=sum(bool(r.get("paths")) for r in rows),
        items=rows,
    )


def retry_note(home, run, fingerprint):
    """Retry only the optional narrative, under the Owner lock and ordinary turn budget."""
    from .report import save_review
    from .roles import Roles
    from .runtime import Supervisor
    from .scope import delivery, missing_explanations

    with _read(home, run) as (folder, db, _):
        if not _local_owner(folder, db):
            raise RunError("仅本机项目所有者可操作")
    journal = ProjectJournal(folder, home=home)
    with journal.lock():
        actor = Roles(journal).authenticate()
        _, config, report, _, _ = _project(home, run)
        if (
            (report["state"] not in ("completed", "blocked")
                and not (report["state"] == "paused" and report.get("delivery_epoch") and report.get("all_answered")))
            or not fingerprint
            or report.get("fingerprint") != fingerprint
            or config.get("owner") != "llm"
            or not report.get("scope")
        ):
            raise RunError(STALE)
        result = delivery(journal)
        if result["fingerprint"] != fingerprint:
            raise RunError(STALE)
        note = result.get("note")
        if note and (
            report.get("note") != note
            or not missing_explanations((result.get("scope") or {}).get("request"), note)
        ):
            raise RunError(STALE)
        with attributed(actor=actor.name, actor_type=actor.kind, role=actor.role, channel="monitor"):
            owner = Supervisor(journal)
            try:
                if not owner.write_delivery_note(result):
                    raise RunError("交付说明生成失败，请检查模型连接和项目预算。")
            finally:
                owner.agents.close()
        save_review(journal)
        if not _file(folder, "delivery.json").get("note"):
            raise RunError(STALE)
    return {"ok": True}


def dispatch(home, data):
    run = data.get("id")
    if not isinstance(run, str) or not RUN_ID.fullmatch(run):
        raise RunError("无效的运行 ID")
    if data.keys() == {"id", "action"} and data["action"] == "axioms":
        return axiom_audit(home, run)
    if data.get("action") in ("axiom-status", "axiom-cancel"):
        stopping = data["action"] == "axiom-cancel"
        fields = {"id", "action", "fingerprint"}
        if stopping or "goal" in data:
            fields.add("goal")
        if stopping:
            fields.add("check")
        if data.keys() != fields or not all(isinstance(data[k], str) and data[k] for k in fields):
            raise RunError("无效的复核请求")
        from .axiom_paths import cancel, progress

        # Status never grants access to a path. The actual request validates
        # the owner, snapshot and ledger again before returning any evidence.
        with _read(home, run) as (folder, db, _):
            if (
                not _local_owner(folder, db)
                or _file(folder, "delivery.json").get("fingerprint") != data["fingerprint"]
            ):
                raise RunError(STALE)
        scope = home, run, data.get("goal"), data["fingerprint"]
        if stopping:
            if not cancel(scope, data["check"]):
                raise RunError("本次复核已结束或已更换")
            return {"ok": True}
        return {"progress": progress(scope)}
    if (
        data.keys() - {"fingerprint", "rebuild"} == {"id", "action", "goal", "axiom"}
        and ("rebuild" not in data or (data["rebuild"] is True and bool(data.get("fingerprint"))))
        and data["action"] == "axioms"
        and isinstance(data["goal"], str)
        and isinstance(data["axiom"], str)
    ):
        return axiom_audit(
            home,
            run,
            goal=data["goal"],
            axiom=data["axiom"],
            fingerprint=data.get("fingerprint"),
            rebuild=data.get("rebuild", False),
        )
    if data.keys() != {"id", "action", "fingerprint"} or data["action"] != "note":
        raise RunError("无效的交付请求")
    lock = _action_locks[run]
    if not lock.acquire(blocking=False):
        raise RunError("本项目正在处理其他操作")
    try:
        return retry_note(home, run, data["fingerprint"])
    finally:
        lock.release()
