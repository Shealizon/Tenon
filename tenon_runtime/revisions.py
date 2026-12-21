"""Revision boundary for a local delegated commission. Keep one project and one budget."""

from contextlib import ExitStack
import json

from tenon.plan import Plan
from . import budget, scope
from .checkpoints import checkpoint
from .commission import _owner, _text
from .monitor_data import _journal_locks
from .proof import META, ProofProject, _proof_lock, inside, read, write
from .state import Journal, RunError, encode, home_path, now, record

_IDLE = ("blocked", "paused", "completed", "failed", "stopped")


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


def _archive(journal, version):
    return inside(journal.path, f"revisions/v{version}")


def _revise(journal, row, config, data):
    problem = _text(data.get("problem")).strip()
    if not problem or len(problem) > 100000:
        raise RunError("请输入有效委托")
    version = config.get("revision", 1)
    if data.get("version") != version or data.get("state") != row["state"]:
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
    if config.get("request") == problem and set(keys) == set(items):
        raise RunError("委托没有变化")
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
    archive = _archive(journal, version)
    from .recovery import inspect_run, require_ok

    require_ok(inspect_run(journal))
    backup = checkpoint(journal)
    with _journal_locks[journal.id], _proof_lock(project.root), ExitStack() as undo:
        with journal.connect(write=True) as db:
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
            archive.mkdir(mode=0o700, parents=True)
            undo.callback(archive.rmdir)
            meta = read(project.root / META)
            active = read(project.plan)
            if active["goals"] != plan.goals:
                raise RunError("计划已更新，请重新确认")
            summary = dict(
                version=version,
                updated=row["updated"],
                state=row["state"],
                count=len(active["goals"]) - 1,
                checkpoint=backup["checkpoint"],
            )
            history = dict(
                **summary,
                problem=config["request"],
                items=list(items.values()),
                nodes=[
                    dict(goal=k, state=plan.states[k], **v, header=meta["targets"].get(k, {}).get("header"))
                    for k, v in plan.goals.items()
                    if k != project.goal
                ],
            )
            for name in ("delivery.json", "delivery.md", "scope.json", "review.md", "sessions"):
                original = inside(journal.path, name)
                if original.exists():
                    original.rename(archive / name)
                    undo.callback((archive / name).rename, original)

            def replace(file, value):
                undo.callback(write, file, file.read_text(encoding="utf-8"))
                write(file, encode(value))

            seed = inside(journal.path, "input/plan.json")
            root = dict(
                kind="group",
                statement="用户委托范围 · " + problem,
                source=plan.goals[project.goal].get("source", "用户问题"),
            )
            active["goals"] = {project.goal: root}
            replace(seed, active)
            if keys:
                root.update(children=keys, via="保留原委托目标，逐项独立核验。")
                active["goals"].update(_subset(plan.goals, keys))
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
            undo.callback((archive / "history.json").unlink)
            replace(project.plan, active)
            prior = config.setdefault("prior_proofs", {})
            for k, item in plan.goals.items():
                if k not in active["goals"] and item.get("proof") and plan.states[k] == "done":
                    prior[item["proof"]] = meta["targets"].get(k, {}).get("decl", k)
            meta["targets"] = {k: v for k, v in meta["targets"].items() if k in active["goals"]}
            replace(project.root / META, meta)
            progress = journal.progress_record(project.next())
            config.update(
                request=problem,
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
        undo.pop_all()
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
    action = data.get("action", "info")
    history = config.get("revisions", [])
    if action == "info":
        return dict(
            version=config.get("revision", 1),
            problem=config.get("request", ""),
            history=history,
            items=(scope.mandate(journal) or {}).get("items", []),
            state=row["state"],
            can_edit=row["state"] in _IDLE and not row["editable"] and not journal.owned(),
        )
    if action == "view":
        version = data.get("version")
        if type(version) is not int or version not in [x["version"] for x in history]:
            raise RunError("委托版本不存在")
        return read(inside(_archive(journal, version), "history.json"))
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
        if items[: len(retained)] != retained or root["children"] != [i["goal"] for i in retained]:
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
