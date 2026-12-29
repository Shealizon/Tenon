"""Revision boundary for a local delegated commission. Keep one project and one budget."""

from contextlib import closing, contextmanager
import json
import re
import sqlite3

from tenon.plan import Plan, reference, unique_keys
from tenon.store import digest
from . import budget, checkpoints, scope
from .commission import _owner, _text
from .monitor_data import (
    _journal_guard,
    _numbering_history,
    _origin,
    _scope,
    _statement,
    can_revise,
    claim_index,
)
from .proof import META, ProofError, ProofProject, _proof_lock, inside, read, write
from .state import Journal, RunError, encode, home_path, now, preserve_legacy_handoffs, record

_IDLE = ("blocked", "paused", "completed", "failed", "stopped")
_MOVES = ("delivery.json", "delivery.md", "scope.json", "review.md", "sessions")


def _finish(journal):
    """The committed SQLite version decides which side of a file move survives."""
    marker = inside(journal.path, "revision.pending")
    if not marker.exists():
        return
    data = read(marker)
    config = journal.info()["config"]
    version = config.get("revision", 1)
    if version == data["version"]:
        archive = _archive(journal, version, data["suffix"])
        for name in _MOVES:
            old = inside(archive, name)
            if old.exists():
                target = inside(journal.path, name)
                if target.exists():
                    raise RunError("修订恢复遇到同名文件，请核对检查点")
                old.rename(target)
        seed, plan, meta = data["before"]
        write(inside(journal.path, "input/plan.json"), seed)
        write(inside(journal.project, config["plan"]), plan)
        write(inside(journal.project, META), meta)
        inside(archive, "history.json").unlink(missing_ok=True)
        if archive.exists():
            archive.rmdir()
    elif version != data["version"] + 1 or config["revisions"][-1]["checkpoint"] != data["checkpoint"]:
        raise RunError("中断的修订与当前版本不符，请核对检查点")
    marker.unlink()


def recover_pending(journal):
    if (journal.path / "revision.pending").exists():
        with journal.lock(), _proof_lock(journal.project):
            _finish(journal)


@contextmanager
def _commit(journal):
    try:
        with journal.connect(write=True) as db:
            yield db
    finally:
        _finish(journal)


def _subset(goals, keys):
    todo, out = list(keys), {}
    while todo:
        key = todo.pop()
        if key in out or "#" in key:
            continue
        out[key] = g = goals[key]
        todo.extend(g.get("children", []))
        todo.extend(g.get("retired", {}).keys())
        todo.extend(g.get("retired", {}).values())
        for old in g.get("routes", []):
            todo.extend(old["children"])
    return out


def _archive(journal, version, suffix=""):
    if suffix and not re.fullmatch(r"-[0-9a-f]{64}", suffix):
        raise RunError("委托归档标识无效")
    return inside(journal.path, f"revisions/v{version}{suffix}")


def _candidates(config):
    """Index by original goal. Never silently resolve two different proofs by name."""
    result = {}
    for ref, decl in config.get("prior_proofs", {}).items():
        key = config.get("prior_goals", {}).get(ref, ref.partition("#")[2])
        result[key] = None if key in result else (ref, decl)
    return result


def _declaration(plan, targets, key):
    """A carried proof may never have had an editable declaration target."""
    ref = plan.goals.get(key, {}).get("proof")
    if ref and plan.states[key] == "done":
        return plan._resolve(ref)[1].lean_decl_name
    return targets.get(key, {}).get("decl")


def _same_archive(entry, history):
    checkpoint = entry.get("checkpoint")
    return (
        isinstance(checkpoint, str)
        and checkpoints._KEY.fullmatch(checkpoint)
        and history.get("version") == entry["version"]
        and history.get("checkpoint") == checkpoint
    )


def _historical_names(journal, config, entry, history):
    """Enrich old responses only. Never infer declarations from today's files."""
    if not _same_archive(entry, history):
        return
    version, checkpoint_id = entry["version"], entry["checkpoint"]
    pending = {}
    for node in history["nodes"]:
        ref = node.get("proof")
        if node.get("decl") or node.get("state") != "done" or not ref:
            continue
        try:
            workspace, key = reference(ref)
        except ValueError:
            continue
        name = config.get("prior_proofs", {}).get(ref)
        if (
            isinstance(name, str)
            and config.get("prior_versions", {}).get(ref) == version
            and config.get("prior_goals", {}).get(ref, key) == node.get("goal")
        ):
            node["decl"] = name
        elif not node.get("header"):
            pending.setdefault(workspace, []).append((key, node))
    # Retained goals aren't necessarily in prior_proofs. Read just the
    # version's original workspace indexes, if that checkpoint still exists.
    if not pending:
        return
    try:
        folder = inside(checkpoints._repository(journal.home, journal.id), checkpoint_id)
        entries = checkpoints._manifest(folder)["entries"]
    except (OSError, ValueError, RunError, ProofError):
        return
    for workspace, missing in pending.items():
        obj = entries.get(f"project/{workspace}/.tenon/nodes.json")
        if not isinstance(obj, str) or not checkpoints._KEY.fullmatch(obj):
            continue
        try:
            raw = inside(folder, obj).read_bytes()
            if digest(raw) != obj:
                continue
            records = json.loads(raw, object_pairs_hook=unique_keys)
        except (OSError, ValueError, RunError, ProofError):
            continue
        if not isinstance(records, list):
            continue
        names = {}
        for item in records:
            if isinstance(item, dict) and isinstance(key := item.get("id"), str):
                names[key] = None if key in names else item.get("lean_decl_name")
        for key, node in missing:
            if isinstance(names.get(key), str):
                node["decl"] = names[key]


def _legacy_ids(journal, history):
    """Replay only self-contained old plans against their own verified checkpoint."""
    from .graph import number

    folder = inside(checkpoints._repository(journal.home, journal.id), history["checkpoint"])
    entries = checkpoints._manifest(folder)["entries"]

    def checked(key):
        obj = entries[key]
        path = inside(folder, obj)
        if not checkpoints._KEY.fullmatch(obj) or checkpoints._hash(path) != obj:
            raise RunError("历史委托检查点不完整")
        return path

    path = checked("runtime.sqlite3")
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro&immutable=1", uri=True)) as db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA trusted_schema=OFF")
        row = db.execute("SELECT goal,config FROM run WHERE id=?", (journal.id,)).fetchone()
        config = json.loads(row["config"])
        scope_row, events = _numbering_history(db)
    if config.get("revision", 1) != history["version"]:
        return {}
    goals = read(checked("project/" + config["plan"]))["goals"]
    # Unknown target metadata or external dependencies could reserve different IDs.
    if (
        read(checked("project/" + META))["targets"]
        or config.get("prior_proofs", {}).keys() - {g.get("proof") for g in goals.values()}
        or goals[row["goal"]].get("kind") != "group"
        or len(goals) != len(history["nodes"]) + 1
    ):
        return {}
    for node in history["nodes"]:
        goal = goals[node["goal"]]
        if any(node.get(k) != v for k, v in goal.items()) or (goal.get("proof") and not node.get("decl")):
            return {}
        goal.update(
            decl=node.get("decl"),
            source=_origin(goal.get("source")),
            statement=_statement(goal.get("statement")),
        )
    number(dict(goals=goals, goal=row["goal"], scope=_scope(scope_row, journal.path), events=events))
    return goals


def _prior_candidates(journal, config, goals):
    """A display alias is local to a revision. Never use it to bind a proof."""
    candidates, by_version = [], {}
    for key, proof in _candidates(config).items():
        if not proof or key in goals:
            continue
        ref, decl = proof
        version = config.get("prior_versions", {}).get(ref)
        candidate = dict(goal=key, decl=decl, verified=True, version=version)
        candidates.append(candidate)
        if version:
            by_version.setdefault(version, {})[key] = (ref, candidate)

    for entry in config.get("revisions", []):
        version = entry["version"]
        if not (wanted := by_version.get(version)):
            continue
        try:
            folder = _archive(journal, version, entry.get("archive", ""))
            history = read(inside(folder, "history.json"))
            if not _same_archive(entry, history):
                continue
            nodes = {n["goal"]: n for n in history["nodes"]}
            if len(nodes) != len(history["nodes"]):
                continue
            labels = nodes
            if not any("display_id" in n for n in nodes.values()):
                _historical_names(journal, config, entry, history)
                labels = _legacy_ids(journal, history)
            ids = [g["display_id"] for g in labels.values() if g.get("display_id")]
            if len(ids) != len(set(ids)):
                continue
            titles = {i["goal"]: i["short_name"] for i in history.get("items", []) if i.get("short_name")}
            for key, (ref, candidate) in wanted.items():
                node = nodes.get(key, {})
                alias = labels.get(key, {}).get("display_id")
                if (
                    alias
                    and node.get("state") == "done"
                    and node.get("decl") == candidate["decl"]
                    and node.get("proof") == ref
                ):
                    candidate.update(
                        display_id=alias,
                        statement=_statement(node.get("statement")),
                        source=_origin(node.get("source")),
                    )
                    if title := node.get("short_name") or titles.get(key):
                        candidate["short_name"] = title
        except (
            AttributeError,
            KeyError,
            OSError,
            TypeError,
            ValueError,
            RunError,
            ProofError,
            sqlite3.Error,
        ):
            # Missing legacy checkpoints must not prevent a new revision by declaration.
            continue
    return candidates


def _contract(plan, config, targets, data, problem, keys):
    choices = data.get("reuse", {})
    single = data.get("single", False)
    if not isinstance(choices, dict) or type(single) is not bool:
        raise RunError("请核对复用要求")
    if single and keys:
        raise RunError("合并交付只含一个新目标，请将原目标改为证明依据")
    choices = dict(choices)
    for key in re.findall(r"\[\[claim:([^\]]*)\]\]", problem):
        if key in keys and key not in choices and plan.states.get(key) != "done":
            continue
        choices.setdefault(key, "prefer")
    previous = _candidates(config)
    sources = []
    for key, mode in choices.items():
        if mode not in ("prefer", "required", "direct", "exclude"):
            raise RunError("请选择有效的复用方式")
        if key in plan.goals:
            ref = plan.goals[key].get("proof")
            if not ref or plan.states[key] != "done":
                raise RunError(f"{key} 尚未通过核验，不能作为已验依据")
            decl = targets.get(key, {}).get("decl") or plan._resolve(ref)[1].lean_decl_name
            version = config.get("revision", 1)
        else:
            if not previous.get(key):
                raise RunError(f"未找到唯一的本项目已验声明 {key}，请核对引用")
            ref, decl = previous[key]
            version = config.get("prior_versions", {}).get(ref)
        sources.append(scope.proof_source(plan, key, ref, decl, mode, version))
    return dict(single=single, sources=sources) if single or sources else None


def _reviewable(journal, row, config):
    """Only an unmet call requirement on a fully proved delivery may be reconsidered."""
    if row["state"] not in ("blocked", "paused") or not config.get("revision_contract"):
        return []
    receipt = scope.delivery(journal)
    if not receipt.get("reuse_error"):
        return []
    return [
        entry
        for entry in receipt["reuse"]
        if (entry["mode"] == "direct" and entry["usage"] != "direct")
        or (entry["mode"] == "required" and entry["usage"] == "unused")
    ]


def _revise(journal, row, config, data):
    problem = scope.validate_math_text(_text(data.get("problem"))).strip()
    if not problem or len(problem) > 100000:
        raise RunError("请输入有效委托")
    version = config.get("revision", 1)
    if (
        type(data.get("version")) is not int
        or data["version"] != version
        or data.get("state") != row["state"]
        or data.get("updated", row["updated"]) != row["updated"]
    ):
        raise RunError("项目已更新，请刷新后重试")
    if row["state"] not in _IDLE or row["editable"]:
        raise RunError("请先暂停项目并等待交接完成")
    if config.get("document") != scope.document(journal):
        raise RunError("原文与接件记录不一致，请先检查项目")
    previous = scope.mandate(journal) or {}
    items = {i["goal"]: i for i in previous.get("items", [])}
    review = data.get("review_reuse")
    keys = data.get("keep", [])
    if review is not None:
        if (
            not review
            or problem != config["request"]
            or data.get("updated") != row["updated"]
            or any(data.get(k) for k in ("single", "keep", "reuse", "rebuild"))
            or review != _reviewable(journal, row, config)
        ):
            raise RunError("复用要求或项目已变化，请重新确认")
        keys = list(items)
    if (
        not isinstance(keys, list)
        or not all(isinstance(k, str) and k in items for k in keys)
        or len(set(keys)) != len(keys)
    ):
        raise RunError("请选择原委托中的目标")
    if review is None and config.get("request") == problem and not (data.get("reuse") or data.get("single")):
        if set(keys) == set(items):
            raise RunError("委托没有变化")
        if data.get("rebuild") is not True:
            raise RunError("委托内容未变，请确认重新规划未保留的目标")
    project = ProofProject.open(journal.project, recover=False)
    plan = Plan.load(project.plan)
    if plan.goals[project.goal].get("kind") != "group":
        raise RunError("固定计划不能修订")
    if any(
        k not in plan.goals[project.goal].get("children", [])
        or any(items[k].get(field) != plan.goals[k].get(field) for field in ("statement", "source"))
        for k in keys
    ):
        raise RunError("保留项与计划不一致")
    if review:
        relaxed = {r["goal"] for r in review}
        prior_contract = config["revision_contract"]
        contract = dict(
            prior_contract,
            sources=[
                dict(s, mode="prefer") if s["goal"] in relaxed else s for s in prior_contract["sources"]
            ],
        )
    else:
        contract = _contract(plan, config, project.targets, data, problem, keys)
    archive = _archive(journal, version)
    from .recovery import inspect_run, require_ok

    require_ok(inspect_run(journal))
    backup = checkpoints.checkpoint(journal)
    labels = claim_index(journal.home, journal.id)["goals"]
    # A historical rollback may already have archived this version number.
    suffix = "-" + backup["checkpoint"] if archive.exists() else ""
    archive = _archive(journal, version, suffix)
    with _journal_guard(journal.id), _proof_lock(project.root):
        with _commit(journal) as db:
            current = db.execute("SELECT * FROM run").fetchone()
            if (
                current["state"] != row["state"]
                or json.loads(current["config"]) != config
                or current["updated"] != row["updated"]
            ):
                raise RunError("项目状态已变更，请刷新后重试")
            meter = budget._meter(db, config)
            if meter.get("active"):
                raise RunError("尚有未结算的模型请求")
            budget.check(config)
            try:
                archive.mkdir(mode=0o700, parents=True)
            except FileExistsError as exc:
                raise RunError("委托归档已存在，请刷新后核对版本") from exc
            meta = read(project.root / META)
            active = read(project.plan)
            if active["goals"] != plan.goals:
                raise RunError("计划已更新，请重新确认")
            summary = dict(
                version=version,
                updated=row["updated"],
                state=row["state"],
                count=len(active["goals"]) - 1,
                requests=config.get("charged_turns", 0),
                checkpoint=backup["checkpoint"],
            )
            history = dict(
                **summary,
                problem=config["request"],
                items=list(items.values()),
                nodes=[
                    dict(
                        goal=k,
                        state="refuted"
                        if plan.states[k] == "blocked" and scope._counterevidence(plan, k, project.targets)
                        else plan.states[k],
                        **v,
                        header=meta["targets"].get(k, {}).get("header"),
                        decl=_declaration(plan, meta["targets"], k),
                        display_id=labels.get(k, {}).get("display_id"),
                    )
                    for k, v in plan.goals.items()
                    if k != project.goal
                ],
            )
            if suffix:
                summary["archive"] = suffix
            seed = inside(journal.path, "input/plan.json")
            before = [file.read_text(encoding="utf-8") for file in (seed, project.plan, project.root / META)]
            write(
                inside(journal.path, "revision.pending"),
                encode(dict(version=version, suffix=suffix, checkpoint=backup["checkpoint"], before=before)),
            )
            for name in _MOVES:
                original = inside(journal.path, name)
                if original.exists():
                    original.rename(archive / name)
            root = dict(
                kind="group",
                statement="用户委托范围 · " + problem,
                source=plan.goals[project.goal].get("source", "用户问题"),
            )
            active["goals"] = {project.goal: root}
            write(seed, encode(active))
            if review:
                # Keep the original via and output identities for dependency tracing.
                active["goals"] = plan.goals
            elif keys:
                root.update(children=list(keys), via="保留原委托目标，逐项独立核验。")
                selected = active["goals"]
                selected.update(_subset(plan.goals, keys))
                # Negations are scheduling siblings. Preserve the check even
                # when the original host was a different, removed branch.
                for check, target in project.targets.items():
                    original = target.get("refutes")
                    if check not in selected and selected.get(original, {}).get("blocked"):
                        host = next(k for k in plan.parents[original] if k in selected)
                        parent = selected[host]
                        selected[host] = dict(parent, children=[*parent["children"], check])
                        selected.update(_subset(plan.goals, [check]))
            # A reused goal ID must not acquire its predecessor's citations.
            # Join both SQLite files to the same commit/rollback boundary.
            refs = inside(journal.path, "references.sqlite3")
            if refs.exists():
                from .references import _store

                with _store(journal.path):
                    pass
                db.execute("PRAGMA trusted_schema=OFF")
                db.execute("ATTACH DATABASE ? AS refs", (str(refs),))
                history["citations"] = [dict(r) for r in db.execute("SELECT * FROM refs.cites")]
                db.executemany(
                    "DELETE FROM refs.cites WHERE goal=?",
                    [(k,) for k in plan.goals if k == project.goal or k not in active["goals"]],
                )
            summary["history_digest"] = digest(encode(history).encode())
            write(archive / "history.json", encode(history))
            write(project.plan, encode(active))
            prior = config.setdefault("prior_proofs", {})
            for item in history["nodes"]:
                k = item["goal"]
                if k not in active["goals"] and item.get("proof") and item["state"] == "done":
                    prior[item["proof"]] = item["decl"]
                    config.setdefault("prior_versions", {}).setdefault(item["proof"], version)
                    if item["proof"].partition("#")[2] != k:
                        config.setdefault("prior_goals", {}).setdefault(item["proof"], k)
            meta["targets"] = {k: v for k, v in meta["targets"].items() if k in active["goals"]}
            write(project.root / META, encode(meta))
            progress = journal.progress_record(project.next())
            config.update(
                request=problem,
                revision_contract=contract,
                revision=version + 1,
                retained=config.get("retained", []) if review else [items[k] for k in keys],
                revisions=[*config.get("revisions", []), summary],
                fixed=[k for k in config.get("fixed", []) if k in meta["targets"]],
            )
            preserve_legacy_handoffs(db, version)
            # Only the workspace and checked bindings persist. No old dispatch,
            # refutation, conditional success or acceptance event is replayed.
            tables = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            for table in (
                "drafts",
                "draft_previous",
                "draft_previous_bundle",
                "jobs",
                "agents",
                "prover_threads",
                "decisions",
                "messages",
                "events",
                "budget_threads",
            ):
                if table in tables:
                    db.execute("DELETE FROM " + table)
            if "role_grants" in tables:
                db.execute("DELETE FROM role_grants WHERE task != ''")
            db.execute(
                """UPDATE run SET state='paused',request='run',pid=NULL,detail='',
                          config=?,progress=?,updated=?""",
                (encode(config), encode(progress), now()),
            )
            record(
                db,
                "prepared",
                goal=project.goal,
                source=row["source"],
                revision=version + 1,
                reuse_review=bool(review),
                retained=keys,
                checkpoint=backup["checkpoint"],
                previous_usage=dict(
                    requests=config.get("charged_turns", 0),
                    tokens=meter["tokens"],
                    responses=meter["responses"],
                    api_cents=meter.get("api_cents", 0),
                    api_incomplete=meter.get("api_incomplete", False),
                ),
            )
            if review:
                record(db, "commission", "user", scope=dict(previous, revision_contract=contract))
    return dict(version=version + 1, state="paused", previous=summary)


def draft_status(db):
    if not all(
        required <= {r[1] for r in db.execute(f"PRAGMA table_info({table})")}
        for table, required in (
            ("drafts", {"task", "revision", "proof", "updated"}),
            ("jobs", {"id", "goal", "state", "updated"}),
        )
    ):
        return {}
    # A later assignment may exist without having changed the draft.
    return {
        row["task"]: (row["revision"], row["status"])
        for row in db.execute(
            """SELECT d.task,d.revision,
                (SELECT state FROM jobs WHERE goal=d.task AND updated>=d.updated
                 AND state IN ('conditional','rejected','invalidated','accepted')
                 ORDER BY id DESC LIMIT 1) AS status
                FROM drafts d WHERE trim(d.proof)!=''"""
        )
    }


def dispatch(home, data):
    home = home_path(home)
    folder, row, config = _owner(home, data.get("run"))
    if not can_revise(config):
        raise RunError("仅支持用户委托")
    journal = Journal(folder, home=home)
    recover_pending(journal)
    action = data.get("action", "info")
    history = config.get("revisions", [])
    if action == "info":
        items = (scope.mandate(journal) or {}).get("items", [])
        targets = read(journal.project / META)["targets"]
        plan = Plan.load(journal.project / config["plan"])
        entries = []
        with journal.connect() as db:
            drafts = draft_status(db)
        for item in items:
            key = item["goal"]
            state = plan.states.get(key)
            version, result = drafts.get(key, (None, None))
            if state == "blocked" and scope._counterevidence(plan, key, targets):
                state = "refuted"
            elif state != "done" and version:
                state = {"conditional": "conditional", "rejected": "failed_draft"}.get(result, "draft")
            elif state == "split" and targets.get(key, {}).get("decl"):
                state = "declared"
            entries.append(
                dict(
                    item,
                    state=state,
                    draft_version=version if state in ("draft", "conditional", "failed_draft") else None,
                    decl=_declaration(plan, targets, key),
                    verified=plan.states.get(key) == "done" and bool(plan.goals[key].get("proof")),
                )
            )
        candidates = _prior_candidates(journal, config, plan.goals)
        outputs = {item["goal"] for item in items}
        candidates.extend(
            dict(
                goal=k,
                decl=plan._resolve(goal["proof"])[1].lean_decl_name,
                verified=True,
                version=config.get("revision", 1),
            )
            for k, goal in plan.goals.items()
            if k not in outputs and plan.states[k] == "done" and goal.get("proof")
        )
        return dict(
            version=config.get("revision", 1),
            problem=config.get("request", ""),
            history=history,
            items=entries,
            candidates=candidates,
            review_reuse=_reviewable(journal, row, config),
            updated=row["updated"],
            usage=dict(requests=config.get("charged_turns", 0), limit=config["max_turns"]),
            state=row["state"],
            can_edit=row["state"] in _IDLE and not row["editable"] and not journal.owned(),
        )
    if action == "view":
        version = data.get("version")
        if type(version) is not int or version not in [x["version"] for x in history]:
            raise RunError("委托版本不存在")
        entry = next(x for x in history if x["version"] == version)
        folder = _archive(journal, version, entry.get("archive", ""))
        if not folder.is_dir():
            raise RunError("该旧检查点未包含此版本的归档，请在来源项目查看")
        result = read(inside(folder, "history.json"))
        _historical_names(journal, config, entry, result)
        receipt = inside(folder, "delivery.json")
        if receipt.is_file():
            saved = read(receipt)
            result["delivery"] = {
                k: saved.get(k) for k in ("state", "accepted", "all_proved", "counts", "note", "reuse_error")
            }
        return result
    if action != "revise":
        raise RunError("不支持的委托操作")
    with journal.lock():
        return _revise(journal, row, config, data)


def extend_group(project, items, retained):
    with _proof_lock(project.root):
        source = project.plan.read_text(encoding="utf-8")
        data = json.loads(source)
        goals = data["goals"]
        root = goals[project.goal]
        if items[: len(retained)] != retained or not scope.retained_root(root, retained, project.targets):
            raise RunError("保留目标与当前计划不一致")
        for i in items[len(retained) :]:
            if i["goal"] in goals:
                raise RunError("目标已存在")
            goals[i["goal"]] = dict(statement=i["statement"], source=i["source"])
            root["children"].append(i["goal"])
        write(project.plan, encode(data))
        try:
            Plan.load(project.plan)
        except Exception:
            write(project.plan, source)
            raise
        return goals
