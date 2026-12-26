"""Revision boundary for a local delegated commission. Keep one project and one budget."""

from contextlib import contextmanager
import json
import re

from tenon.plan import Plan
from . import budget, scope
from .checkpoints import checkpoint
from .commission import _owner, _text
from .monitor_data import _journal_locks
from .proof import META, ProofProject, _proof_lock, inside, read, write
from .state import Journal, RunError, encode, home_path, now, record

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


def _revise(journal, row, config, data):
    problem = _text(data.get("problem")).strip()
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
    keys = data.get("keep", [])
    if (
        not isinstance(keys, list)
        or not all(isinstance(k, str) and k in items for k in keys)
        or len(set(keys)) != len(keys)
    ):
        raise RunError("请选择原委托中的目标")
    if config.get("request") == problem and not (data.get("reuse") or data.get("single")):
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
    contract = _contract(plan, config, project.targets, data, problem, keys)
    archive = _archive(journal, version)
    from .recovery import inspect_run, require_ok

    require_ok(inspect_run(journal))
    backup = checkpoint(journal)
    # A historical rollback may already have archived this version number.
    suffix = "-" + backup["checkpoint"] if archive.exists() else ""
    archive = _archive(journal, version, suffix)
    with _journal_locks[journal.id], _proof_lock(project.root):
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
            if keys:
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
            write(archive / "history.json", encode(history))
            write(project.plan, encode(active))
            prior = config.setdefault("prior_proofs", {})
            for k, item in plan.goals.items():
                if k not in active["goals"] and item.get("proof") and plan.states[k] == "done":
                    prior[item["proof"]] = plan._resolve(item["proof"])[1].lean_decl_name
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
                retained=[items[k] for k in keys],
                revisions=[*config.get("revisions", []), summary],
                fixed=[k for k in config.get("fixed", []) if k in meta["targets"]],
            )
            # Only the workspace and checked bindings persist. No old dispatch,
            # refutation, conditional success or acceptance event is replayed.
            tables = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            for table in (
                "drafts",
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
    return dict(version=version + 1, state="paused", previous=summary)


def dispatch(home, data):
    home = home_path(home)
    folder, row, config = _owner(home, data.get("run"))
    if not (
        config.get("owner") == "llm"
        and config.get("inventory")
        and config.get("input") in ("problem", "paper")
    ):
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
        for item in items:
            key = item["goal"]
            entries.append(
                dict(
                    item,
                    state=plan.states.get(key),
                    decl=targets.get(key, {}).get("decl"),
                    verified=plan.states.get(key) == "done" and bool(plan.goals[key].get("proof")),
                )
            )
        candidates = [
            dict(goal=k, decl=value[1], verified=True, version=config.get("prior_versions", {}).get(value[0]))
            for k, value in _candidates(config).items()
            if value and k not in plan.goals
        ]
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
