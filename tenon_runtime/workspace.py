"""Project operations shared by local clients. Transactions stay inside the runtime."""

import json
import re
from pathlib import Path
from typing import NamedTuple

from tenon.plan import ID

from . import budget, role_models
from .monitor_data import (
    _actions,
    _can_edit_settings,
    _delivery,
    _file,
    _journal_locks,
    _json,
    _local_owner,
    _read,
)
from .monitor_data import _visible as visible
from .monitor_library import _bytes, _digest, _evidence
from .project_actions import _action_locks
from .project_actions import _execute_action as execute_action
from .project_actions import _finish_submission as finish_submission
from .project_actions import _matches_state as matches_state
from .project_actions import _PanelJournal as ProjectJournal
from .project_actions import _update_project as update_project
from .project_actions import _validate_action as validate_action
from .state import LIVE, Journal, RunError, set_mode

__all__ = [
    "ActionContext",
    "ProjectJournal",
    "RestartRequired",
    "accepted_proof",
    "action_context",
    "action_lock",
    "editable_folder",
    "execute_action",
    "finish_submission",
    "matches_state",
    "project_owner",
    "save_budget",
    "save_settings",
    "update_project",
    "validate_action",
    "visible",
]


class RestartRequired(RunError):
    """Switching model providers requires pausing an older worker first."""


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


def action_context(home, run_id):
    """Capture available actions and pending decisions in the same snapshot."""
    with _read(home, run_id) as (folder, db, row):
        owned = _local_owner(folder, db)
        delegated = _json(row.get("config")).get("owner") == "llm"
        pending = {r[0] for r in db.execute("SELECT id FROM decisions WHERE state='pending'")}
        actions = _actions(folder, db, row, pending, delegated)
        return ActionContext(folder, row["state"], owned, delegated, pending, actions)


def editable_folder(home, run_id):
    with _read(home, run_id) as (folder, db, row):
        return folder if _can_edit_settings(folder, db, row) else None


def save_budget(home, folder, run_id, data):
    with _journal_locks[run_id]:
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
        plan = _json(row["config"]).get("plan")
    project = folder / "project"
    meta = _file(project, ".proof-project.json")
    require(workspace in meta.get("workspaces", []) and meta.get("plan") == plan)
    target = meta["targets"][goal]
    name, decl = target["file"], target["decl"]
    require(target["workspace"] == workspace and re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", name))
    require(_file(project, plan)["goals"][goal].get("proof") == f"{workspace}#{goal}")
    root = project / workspace
    source = _bytes(root / name)
    require(source)
    nodes, verified = _evidence(root, run_id, {name: _digest(source)})
    require(
        verified.get(goal) == "verify.run"
        and nodes[goal]["lean_decl_name"] == decl
        and nodes[goal]["lean_file"] == name
    )
    return {"file": name, "code": source.decode("utf-8")}
