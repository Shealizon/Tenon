"""Project operations shared by local clients. Transactions stay inside the runtime."""

import json
import os
import re
import sqlite3
from contextlib import ExitStack, suppress
from pathlib import Path
from typing import NamedTuple

from tenon.portable import owned
from tenon.plan import ID

from . import budget, connections, role_models
from .monitor_data import (
    _actions,
    _can_edit_settings,
    _delivery,
    _journal_guard,
    _json,
    _local_owner,
    _read,
)
from .monitor_data import _visible as visible
from .monitor_library import _boundary, _bytes, _catalog_evidence, _digest
from .project_actions import _action_locks
from .project_actions import ProjectJournal
from .project_actions import _update_project as update_project
from .state import FINISHED, LIVE, UNPREPARED, Halt, Journal, RunError, set_mode

__all__ = [
    "Workspace",
    "ActionContext",
    "ActionConflict",
    "ActionDenied",
    "InvalidAction",
    "control",
    "ProjectJournal",
    "RestartRequired",
    "accepted_proof",
    "action_context",
    "action_lock",
    "editable_folder",
    "project_owner",
    "project_operation",
    "save_budget",
    "validate_settings",
    "save_settings",
    "update_project",
    "visible",
]


class RestartRequired(RunError):
    """Switching model providers requires pausing an older worker first."""


class ActionConflict(RunError):
    """The action no longer applies or the project is busy."""


class ActionDenied(RunError):
    """Project or work area privileges are required."""


class InvalidAction(RunError):
    """Malformed action or parameters."""


class ActionContext(NamedTuple):
    folder: Path
    state: str
    owned: bool
    delegated: bool
    pending: set
    actions: list[str]


def action_lock(run_id):
    return _action_locks[run_id]


def project_owner(home, run_id):
    with _read(home, run_id) as (folder, db, row):
        return folder, row["state"], _local_owner(folder, db)


def project_operation(home, run, verb, params):
    """Recheck ownership and readiness while holding the same lock for every local client."""
    lock = action_lock(run)
    if not lock.acquire(blocking=False):
        raise ActionConflict("项目正在处理其他操作，请稍后重试")
    try:
        folder, state, owned = project_owner(home, run)
        if not owned or os.environ.get("TENON_TOKEN_FILE"):
            raise ActionDenied("仅项目所有者可操作")
        journal = ProjectJournal(folder, home=home)
        if verb == "update":
            return update_project(journal, params)
        if state in UNPREPARED:
            raise RunError("工程尚未准备就绪")
        if verb == "edit":
            from .commission import create

            return create(home, dict(params, edit=run))
        if verb == "duplicate":
            from .commission import duplicate

            return duplicate(home, run, title=params.get("title"), request_id=params.get("request_id"))
        if verb == "doctor" and not params:
            from .recovery import inspect_run

            report = inspect_run(journal, live=state in LIVE)
            return {k: [visible(i["message"]) for i in report[k]] for k in ("issues", "warnings")}
        if verb == "quota" and not params:
            from .startup import bind_codex

            if state in FINISHED or state in LIVE:
                raise RunError("请在暂停后重新读取")
            config = journal.info()["config"]
            connections.require_active(home, config.get("model"))
            budget.refresh(journal, bind_codex(journal, config), manual=True)
            return {"ok": True}
        raise InvalidAction("请检查项目参数")
    finally:
        lock.release()


def action_context(home, run_id):
    """Capture available actions and pending decisions in the same snapshot."""
    return _action_snapshot(home, run_id)[0]


def _action_snapshot(home, run_id):
    with _read(home, run_id) as (folder, db, row):
        owned = _local_owner(folder, db)
        config = _json(row.get("config"))
        delegated = config.get("owner") == "llm"
        pending = {r[0] for r in db.execute("SELECT id FROM decisions WHERE state='pending'")}
        actions = _actions(folder, db, row, pending, delegated)
        return ActionContext(folder, row["state"], owned, delegated, pending, actions), config


def control(home, run_id, data):
    """Apply one local owner action. Never grant authority from request parameters."""
    from . import project_actions
    from .state import home_path

    if os.environ.get("TENON_TOKEN_FILE"):
        raise ActionDenied("仅本机项目所有者可操作")
    if not isinstance(run_id, str) or not isinstance(data, dict):
        raise InvalidAction("请求格式无效")
    data = data.copy()
    expected = data.pop("expected_account", None) if data.get("action") == "resume" else None
    try:
        if expected is not None and (not isinstance(expected, str) or len(expected) > 48):
            raise ValueError
        project_actions._validate_action(data)
    except RunError as exc:
        raise InvalidAction(str(exc)) from exc
    except (TypeError, ValueError, RecursionError):
        raise InvalidAction("请求格式无效，请刷新后重试") from None

    home = home_path(home)
    lock = action_lock(run_id)
    if not lock.acquire(blocking=False):
        raise ActionConflict("本项目正在处理其他操作")
    with ExitStack() as scope:
        scope.callback(lock.release)
        context, config = _action_snapshot(home, run_id)
        if not context.owned or (data["action"] == "chat" and not context.delegated):
            raise ActionDenied("此项目不允许该操作")
        if (
            data["action"] not in context.actions
            or not project_actions._matches_state(data.get("expected_state", context.state), context.state)
            or ("number" in data and data["number"] not in context.pending)
        ):
            raise ActionConflict("运行状态已变化，请刷新后重试")
        if data["action"] == "resume" and (
            expected is not None or (config.get("meter") or {}).get("last_account")
        ):
            scope.enter_context(connections.route_guard(home))
            if expected is not None:
                changed = expected != connections.account_ref(home)
            else:
                # Older clients omit the confirmation. Apply the same account
                # visibility rules as the panel, before any replan is recorded.
                models = role_models.snapshot(config, editable=True, home=home)
                last, current = models.get("last_account"), models.get("next_account")
                changed = last and current and not current.endswith(":out") and last != current
            if changed:
                raise ActionConflict("账号或连接已变化，请重新确认后继续")
        journal = ProjectJournal(context.folder, home=home)
        replan = data.get("replan")
        if replan:
            from .pilot import request_replan

            try:
                request_replan(journal, context.state, replan)
            except RunError as exc:
                raise ActionConflict(str(exc)) from exc
        try:
            return project_actions._execute_action(journal, context.state, data)
        except (RuntimeError, OSError, sqlite3.Error, ImportError, ValueError, KeyError, TypeError) as exc:
            if data["action"] != "resume":
                if isinstance(exc, RunError):
                    raise ActionConflict(str(exc)) from exc
                raise
            from .codex import CredentialError
            from .state import journal_diagnostic

            if isinstance(exc, (RunError, CredentialError)):
                detail = visible(str(exc), 240)
            elif isinstance(exc, sqlite3.Error):
                detail = journal_diagnostic(exc)
            else:
                detail = f"恢复检查点时遇到 {type(exc).__name__}，请检查运行环境"
            # Only the scheduler can acknowledge a brief. A launch error
            # must leave it pending so a plain resume can retry it once.
            with suppress(OSError, sqlite3.Error, RunError):
                journal.event(
                    "resume_failed",
                    detail=detail,
                    error_type=type(exc).__name__,
                    **({"operation": "replan", "goal": replan["goal"]} if replan else {}),
                )
            raise ActionConflict(("已记录规划请求，未能确认启动。" if replan else "") + detail) from exc


def editable_folder(home, run_id):
    with _read(home, run_id) as (folder, db, row):
        return folder if _can_edit_settings(folder, db, row) else None


def validate_settings(endpoint, data):
    optional = {"efforts", "adopt"} if endpoint == "models" else set()
    if (
        set(data) - optional != {"version", "changes"}
        or type(data["version"]) is not int
        or not 0 <= data["version"] <= budget.MAX_INTEGER
        or not isinstance(data["changes"], dict)
        or (endpoint == "mode" and set(data["changes"]) != {"mode"})
    ):
        raise InvalidAction("请求格式无效，请刷新后重试")
    if endpoint == "budget":
        budget.validate(data["changes"])


def save_budget(home, folder, run_id, data):
    with _journal_guard(run_id):
        return budget.update(
            Journal(folder, home=home), data["changes"], expected_version=data["version"], channel="monitor"
        )


def save_settings(home, folder, run_id, endpoint, data):
    """Recheck write access and the client version in the write transaction."""
    if endpoint not in ("mode", "models"):
        raise ValueError("Unknown project setting")
    with ProjectJournal(folder, home=home).connect(write=True) as db:
        row = db.execute("SELECT state,config FROM run WHERE id=?", (run_id,)).fetchone()
        if not row or not _can_edit_settings(folder, db, row):
            raise PermissionError
        config = json.loads(row["config"])
        if config.get(endpoint + "_version", 0) != data["version"]:
            raise role_models.ModelConflict
        if endpoint == "mode":
            result = set_mode(db, row, data["changes"]["mode"], channel="monitor")
        else:
            from .connections import is_api

            if (
                row["state"] in LIVE
                and not config.get("model_gateway")
                and (data.get("efforts") or any(map(is_api, data["changes"].values())))
            ):
                raise RestartRequired("旧版运行进程需先暂停，切换模型后再继续")
            current = role_models.snapshot(config, editable=True, home=home)
            result = role_models.save(
                db,
                config,
                current,
                data["changes"],
                home=home,
                efforts=data.get("efforts"),
                adopt=data.get("adopt"),
            )
    return result


def accepted_proof(home, run_id, goal):
    """Serve only the exact source recorded by this run's final Lean audit."""
    from .monitor_report import _layout

    def require(ok):
        if not ok:
            raise RunError("没有可读取的已验收证明")

    require(ID.fullmatch(goal))
    with _read(Path(home).resolve(), run_id) as (folder, db, row):
        require(row["state"] == "completed" and (_delivery(folder, row) or {}).get("accepted") is True)
        job = db.execute(
            "SELECT state,workspace FROM jobs WHERE goal=? ORDER BY id DESC LIMIT 1", (goal,)
        ).fetchone()
        require(job and job["state"] == "accepted")
        workspace = job["workspace"]
        require(isinstance(workspace, str) and re.fullmatch(r"[\w-]+(?:/[\w-]+)*", workspace))
        config = _json(row["config"])
    project = folder / "project"
    boundary = _boundary(project, config.get("plan"))
    require(not boundary.pending)
    meta, goals, spaces = _layout(folder, config)
    require(workspace in spaces and isinstance(goals, dict) and goal in goals)
    target = meta.get("targets", {}).get(goal)
    require(isinstance(target, dict) and "file" in target and "decl" in target)
    name, decl = target["file"], target["decl"]
    require(target["workspace"] == workspace and re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", name))
    require(goals[goal].get("proof") == f"{workspace}#{goal}")
    root = spaces[workspace]
    source = _bytes(root / name)
    require(source)
    hashes = {workspace: {name: _digest(source)}}
    nodes, verified = _catalog_evidence(run_id, spaces, config, meta, goals, hashes, prior={})[workspace]
    require(
        _boundary(project, config.get("plan")) == boundary
        and goal in verified
        and verified[goal][0] == "verify.run"
        and nodes[goal]["lean_decl_name"] == decl
        and nodes[goal]["lean_file"] == name
    )
    return {"file": name, "code": source.decode("utf-8")}


class Workspace:
    """Local user's API. A delegated role uses Session, never the owner's workspace."""

    def __init__(self, home=None):
        from .state import home_path

        if os.getenv("TENON_TOKEN_FILE"):
            raise RunError("参与者请使用 Session 或 tenon call")
        self.home = home_path(home)
        if self.home.exists() and (not self.home.is_dir() or not owned(self.home)):
            raise RunError("请使用本机用户自己的工作区")
        self._library = self._purge = None

    @classmethod
    def open(cls, home=None):
        return cls(home)

    def attachment(self, path, *, partial=False):
        """Materialize the same text and origin receipt used by desktop uploads."""
        from .references import parse_upload

        path = Path(path).expanduser()
        pdf = path.suffix.lower() == ".pdf"
        limit = (32 if pdf else 10) << 20
        if not path.is_file() or path.stat().st_size > limit:
            raise RunError("文件不存在或过大")
        with path.open("rb") as stream:
            raw = stream.read(limit + 1)
        if len(raw) > limit:
            raise RunError("文件过大")
        if pdf:
            parsed = parse_upload(self.home, raw, partial=partial)
            return dict(name=path.name + ".txt", content=parsed["content"], origin=parsed["origin"])
        return dict(name=path.name, content=raw.decode("utf-8-sig"))

    def call(self, operation, **params):
        """Invoke a domain's own validated operation. No arbitrary imports or method lookup."""
        from . import monitor_data, monitor_report, preferences

        if os.environ.get("TENON_TOKEN_FILE"):
            raise ActionDenied("参与者请使用 Session 或 tenon call")

        group, _, verb = operation.partition(".")
        home = self.home
        if not verb or "action" in params:
            raise RunError("请指定一项工作区操作")
        if operation in ("feedback.issue", "feedback.write"):
            from .feedback import collaborate, inbox

            if operation == "feedback.write":
                row = collaborate(home, params, channel="workspace")
                return inbox(home, row["id"])
            if params.keys() - {"id", "search"} or len(params) > 1:
                raise RunError("请选择反馈编号或搜索词")
            return inbox(home, params.get("id"), query=params.get("search", ""))
        if operation == "connection.discover":
            from .connections import discover
            from .startup import codex_path

            try:
                tool = codex_path(None)
            except RunError:
                tool = None
            return discover(home, tool)[0]
        if group in ("pilot", "reference", "preset", "collection", "revision", "connection", "delivery"):
            # Keep imports lazy. Reading a project does not load model clients or paper parsers.
            if group == "pilot":
                from .pilot import dispatch
            elif group == "reference":
                from .references import dispatch

                params.setdefault("run", "@library")
            elif group == "preset":
                from .presets import dispatch
            elif group == "collection":
                from .collections import dispatch
            elif group == "revision":
                from .revisions import dispatch
            elif group == "delivery":
                from .delivery_tools import dispatch

                params["id"] = params.pop("run", None)
            else:
                from .connections import dispatch
            try:
                return dispatch(home, dict(params, action=verb))
            except Halt as exc:
                raise ActionConflict("请先检查当前项目状态") from exc
        if group == "purge":
            from .purge import Purge

            if self._purge is None:
                self._purge = Purge(home, background=False)
            return self._purge.dispatch(dict(params, action=verb))
        if operation == "settings.show":
            return preferences.load(home)
        if operation == "settings.save":
            return preferences.save(home, params)
        if operation == "project.list":
            return monitor_data.list_runs(home)
        if operation == "project.inspect":
            from .commission import inspect_directory

            return inspect_directory(params)
        if operation == "project.create":
            from .commission import create

            start = params.pop("start", False)
            if type(start) is not bool or "edit" in params:
                raise RunError("请使用明确的启动选项。修改委托请使用 revision")
            thread = params.pop("thread", None)
            return create(home, params, start=start, thread=thread)
        run = params.pop("run", None)
        if group == "project" and verb in ("edit", "update", "quota", "doctor"):
            return project_operation(home, run, verb, params)
        if operation == "project.control":
            params["action"] = params.pop("request")
            return control(home, run, params)
        folder, state, owned = project_owner(home, run)
        if not owned:
            raise RunError("仅项目所有者可操作")
        if operation == "project.events":
            return monitor_data.earlier_events(home, run, params["before"])
        if operation == "project.index":
            return monitor_data.claim_index(home, run)
        if operation == "project.activity":
            return monitor_data.owner_activity(home, run)
        if state in UNPREPARED and operation in ("project.summary", "project.export"):
            raise RunError("工程尚未准备就绪")
        if operation == "project.snapshot":
            return monitor_data.snapshot(home, run, interactive=True, **params)
        if operation == "project.template":
            from .commission import template

            return template(home, run)
        if operation == "project.summary":
            return monitor_report.summary(home, run)
        if operation == "project.export":
            return monitor_report.export(home, run, params.get("kind", "project"))
        if operation == "project.graph":
            from .graph import graph

            return graph(monitor_data.snapshot(home, run), **params)
        if operation in ("project.models", "project.mode", "project.budget"):
            validate_settings(verb, params)
            if editable_folder(home, run) is None:
                raise ActionDenied("当前项目不可修改设置")
            if verb == "budget":
                return save_budget(home, folder, run, params)
            return save_settings(home, folder, run, verb, params)
        if group == "library":
            from .monitor_library import Library

            if self._library is None:
                self._library = Library(home)
            if verb == "list":
                return self._library.read(run)
            if verb == "read":
                return self._library.read(run, params["id"])
            if verb == "accepted":
                return accepted_proof(home, run, params["goal"])
            if verb == "source":
                return self._library.goal(run, params["goal"])
            if verb == "definitions":
                return monitor_data.definitions(home, run, params["goal"])
        raise RunError("未知的工作区操作")

    def wait(self, operation, result, *, interval=0.25, timeout=None, **params):
        """Poll an existing receipt. Timing out never resubmits or cancels work."""
        import time

        begin = time.monotonic()
        run = params.get("run", "")
        if operation in ("pilot.send", "pilot.organize", "pilot.read"):
            query, args = "pilot.read", dict(thread=result["thread"]["id"], run=run)

            def active():
                return result["status"] not in ("error", "idle")
        elif operation in ("preset.audit", "preset.audit_status"):
            query, args = "preset.audit_status", dict(id=params["id"], version=params["version"])
            if "receipt" in result:
                args["receipt"] = result["receipt"]

            def active():
                return result["state"] == "running"
        elif operation in ("reference.batch", "reference.batch_retry", "reference.batch_status"):
            query, args = "reference.batch_status", dict(job=result["job"], run=run or "@library")

            def active():
                return result["state"] == "running"
        else:
            raise RunError("此操作不支持等待")
        while active():
            if timeout is not None and time.monotonic() - begin >= timeout:
                raise RunError("等待超时，任务仍可查询")
            time.sleep(max(0.05, interval))
            result = self.call(query, **args)
        return result
