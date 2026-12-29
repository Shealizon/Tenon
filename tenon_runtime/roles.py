"""Run-local identities, role grants and tool permissions.

The CLI authenticates users here. Only the trusted supervisor may use internal().
A caller must supply the actual task/workspace of the requested resource. Grants
and pending assignments are read again on each call, never cached on an Actor.
"""

import os
from dataclasses import dataclass, field
import hashlib
import hmac
import json
from pathlib import Path
import re
import secrets
from typing import Optional

from tenon.portable import owned, relative_path, user_id
from .state import RunError, encode
from .tools import ROLES, TOOLS


KINDS = ("human", "llm", "program", "system")
_GRANTABLE = ("manager", "prover", "observer")
_SESSION_KEY = secrets.token_bytes(32)


@dataclass(frozen=True)
class Actor:
    name: str
    kind: str
    role: str
    run_id: str
    job_id: Optional[int] = None
    # Process-local integrity tag. A serialized role label is not a credential.
    _seal: str = field(default="", repr=False, compare=False)


def _scope(task, workspace):
    if task is not None and (not isinstance(task, str) or not re.fullmatch(r"[\w][\w.-]*", task)):
        raise RunError("无效的任务 ID")
    if workspace is not None and (
        not isinstance(workspace, str)
        or not workspace.strip()
        or not relative_path(workspace)
        or not Path(workspace).parts
        or Path(workspace).as_posix() != workspace
        or ".." in Path(workspace).parts
        or any(c in workspace for c in "#*?\0")
    ):
        raise RunError("无效的工作区")


def _matches(scopes, task, workspace):
    # A matching task and workspace must come from the same grant.
    return any((not t or task == t) and (not w or workspace == w) for t, w in scopes)


def planner(config):
    """Retain the thread identity of runs created before scoped Managers."""
    return "manager" if config.get("management") == "layered" else "director"


def worker_slots(config):
    """Named CLI aliases. The runtime schedules automatic jobs by goal."""
    return [f"worker-{i}" for i in range(1, config.get("max_agents", 4) + 1)]


def builtin_prover(name, goal, config):
    # Old single-worker runs could persist an assignment to director.
    return (
        name == "prover:" + goal
        or name in worker_slots(config)
        or name == "director"
        and config.get("max_agents", 4) <= 1 + (config.get("owner") == "llm")
    )


def _permitted(actor, tool):
    # A user owns the credentials. The model gets only the mandate, never
    # authority to change grants, decide on its own requests or raise budgets.
    if tool.name.startswith("reference."):
        return actor.role in tool.roles
    if actor.name == "owner":
        return tool.name in {
            "source.read",
            "source.search",
            "plan.show",
            "plan.next",
            "plan.check",
            "scope.show",
            "scope.assign",
            "delivery.show",
            "verify.status",
            "log.query",
            "role.tools",
        }
    if actor.name.startswith(("director:", "manager:")) and tool.writes:
        return tool.requires_task and tool.name != "task.release" and actor.role in tool.roles
    return actor.role in tool.roles


class Roles:
    def __init__(self, journal):
        self.journal = journal
        # Opening a session must not compete with the scheduler for a write
        # lock. Check the journal itself, since a restored copy clears grants.
        with journal.connect() as db:
            if self._ready(db):
                return
        # For runs created before the role tables existed the creator owns
        # runtime.sqlite3. Do not let the first caller claim that privilege.
        if os.name == "nt":
            if not owned(journal.database):
                raise RunError("本机账户与运行记录的所有者不符")
            uid = user_id()
        else:
            uid = journal.database.stat().st_uid
        with journal.connect(write=True) as db:
            if self._ready(db):  # Another session may have migrated it first.
                return
            db.execute("""CREATE TABLE IF NOT EXISTS role_actors (
                name TEXT PRIMARY KEY, kind TEXT NOT NULL,
                owner_uid INTEGER, token_hash BLOB)""")
            db.execute("""CREATE TABLE IF NOT EXISTS role_grants (
                name TEXT NOT NULL, role TEXT NOT NULL,
                task TEXT NOT NULL, workspace TEXT NOT NULL,
                PRIMARY KEY (name, role, task, workspace))""")
            db.execute("UPDATE OR REPLACE role_grants SET role='manager' WHERE role='director'")
            db.execute(
                """INSERT OR IGNORE INTO role_actors(name,kind,owner_uid)
                          VALUES ('local','human',?)""",
                (uid,),
            )
            db.execute("""INSERT OR IGNORE INTO role_grants VALUES ('local','owner','','')""")

    def _ready(self, db):
        self._run(db)
        tables = db.execute("""SELECT count(*) FROM sqlite_master WHERE type='table'
                               AND name IN ('role_actors','role_grants')""").fetchone()[0]
        return (
            tables == 2
            and db.execute("""
            SELECT 1 FROM role_actors a JOIN role_grants g ON a.name=g.name
            WHERE a.name='local' AND g.role='owner' AND g.task='' AND g.workspace=''
            AND NOT EXISTS (SELECT 1 FROM role_grants WHERE role='director')
        """).fetchone()
            is not None
        )

    def _run(self, db):
        row = db.execute("SELECT id,config FROM run").fetchone()
        if not row or row["id"] != self.journal.id:
            raise RunError("运行 ID 与本轮记录不符")
        return row

    def _digest(self, name, token):
        return hashlib.sha256(encode([self.journal.id, name, token]).encode()).digest()

    def _issue(self, name, kind, role, job_id=None):
        data = [str(self.journal.database), self.journal.id, name, kind, role, job_id]
        tag = hmac.digest(_SESSION_KEY, encode(data).encode(), "sha256").hex()
        return Actor(name, kind, role, self.journal.id, job_id, tag)

    def authenticate(self, name=None, role=None, token=None):
        """Select one currently granted role. A token never falls back to local."""
        if role == "director":
            role = "manager"
        if name is None:
            name = "local"
        if role is None and name == "local":
            role = "owner"
        if not isinstance(name, str) or role not in ROLES or role == "doctor" or name.startswith("doctor:"):
            raise RunError("请指定有效的参与者和角色")
        with self.journal.connect() as db:
            row = db.execute("SELECT * FROM role_actors WHERE name=?", (name,)).fetchone()
            if name == "local":
                ok = row and token is None and row["owner_uid"] == user_id()
            else:
                ok = (
                    row
                    and row["token_hash"]
                    and isinstance(token, str)
                    and hmac.compare_digest(row["token_hash"], self._digest(name, token))
                )
            if not ok:
                raise RunError("参与者或访问凭据无效")
            actor = self._issue(name, row["kind"], role)
            self._active(db, actor)
            return actor

    def internal(self, name, job=None):
        """Trusted scheduler entry point. Never route client names through it."""
        if name == "system:verifier" and job is None:
            actor = self._issue(name, "system", "verifier")
        elif name == "owner" and job is None:
            actor = self._issue(name, "llm", "owner")
        elif name.startswith("doctor:") and job is None:
            actor = self._issue(name, "llm", "doctor")
        elif (name in ("director", "manager") or name.startswith(("director:", "manager:"))) and job is None:
            actor = self._issue(name, "llm", "manager")
        elif (
            isinstance(job, dict)
            and job.get("agent") == name
            and type(job.get("id")) is int
            and job.get("run_id", self.journal.id) == self.journal.id
        ):
            actor = self._issue(name, "llm", "prover", job["id"])
        else:
            raise RunError("内置身份或任务分工无效")
        with self.journal.connect() as db:
            scopes = self._active(db, actor)
            if job and (job.get("goal"), job.get("workspace")) not in scopes:
                raise RunError("任务与当前分工不符")
        return actor

    def _active(self, db, actor):
        run = self._run(db)
        if not isinstance(actor, Actor) or actor.run_id != run["id"]:
            raise RunError("此身份不属于本轮")
        expected = self._issue(actor.name, actor.kind, actor.role, actor.job_id)
        if not hmac.compare_digest(actor._seal, expected._seal):
            raise RunError("未经认证的身份")
        if actor.job_id is not None:
            row = db.execute(
                """SELECT goal,workspace FROM jobs WHERE id=? AND agent=?
                                AND state IN ('assigned','delivered','applying')""",
                (actor.job_id, actor.name),
            ).fetchone()
            if not row or not builtin_prover(actor.name, row["goal"], json.loads(run["config"])):
                raise RunError("执行者没有对应的有效分工")
            _scope(row["goal"], row["workspace"])
            return [(row["goal"], row["workspace"])]
        if actor.name == "owner":
            if json.loads(run["config"]).get("owner") != "llm":
                raise RunError("本轮未委托 LLM Owner")
            return [("", "")]
        if actor.name in ("director", "system:verifier") or actor.name == planner(json.loads(run["config"])):
            return [("", "")]
        if actor.name.startswith(("director:", "manager:", "doctor:")):
            goal = actor.name.partition(":")[2]
            _scope(goal, None)
            return [(goal, "")]
        rows = db.execute(
            """SELECT g.task,g.workspace FROM role_grants g
                             JOIN role_actors a ON a.name=g.name
                             WHERE g.name=? AND a.kind=? AND g.role=?
                             AND (a.owner_uid IS NULL OR a.owner_uid=?)
                             ORDER BY g.task,g.workspace""",
            (actor.name, actor.kind, actor.role, user_id()),
        ).fetchall()
        if not rows:
            raise RunError("当前参与者未获此角色授权")
        return rows

    def scopes(self, actor):
        """Current (task, workspace) pairs. An empty component is unrestricted."""
        with self.journal.connect() as db:
            return [tuple(row) for row in self._active(db, actor)]

    def can_prove(self, name, task, workspace):
        """Check eligibility before assignment, including built-in slot limits."""
        if not isinstance(name, str) or not task:
            return False
        _scope(task, workspace)
        with self.journal.connect() as db:
            if builtin_prover(name, task, json.loads(self._run(db)["config"])):
                return True
            scopes = db.execute(
                """SELECT task,workspace FROM role_grants
                                   WHERE name=? AND role='prover'""",
                (name,),
            )
            return _matches(scopes, task, workspace)

    def authorize(self, actor, tool, *, task=None, workspace=None):
        spec = TOOLS.get(tool) if isinstance(tool, str) else None
        if not spec:
            raise RunError("未知工具")
        _scope(task, workspace)
        scopes = self.scopes(actor)
        if not _permitted(actor, spec):
            raise RunError(f"角色 {actor.role} 无权使用 {tool}")
        if spec.requires_task and task is None:
            raise RunError(f"{tool} 需要指定任务")
        if actor.name.startswith(("director:", "manager:")) and (
            not spec.writes or tool == "reference.annotate"
        ):
            # The plan and existing declarations are shared for reuse.
            return spec
        if tool == "role.tools" and task is None and workspace is None:
            return spec
        if not _matches(scopes, task, workspace):
            if tool == "task.refute" and actor.name.startswith(("manager:", "director:")):
                raise RunError("任务或工作区超出授权范围。分层 Manager 只能为本层任务申请否定检验，读取子项不授予写权限。")
            raise RunError("任务或工作区超出授权范围")
        return spec

    def tools(self, actor, *, task=None, workspace=None):
        """Without a scope return the role's catalogue; calls still check scope."""
        _scope(task, workspace)
        scopes = self.scopes(actor)
        if (task or workspace) and not _matches(scopes, task, workspace):
            return []
        return [spec.public() for spec in TOOLS.values() if _permitted(actor, spec)]

    def _owner(self, db, actor):
        self._active(db, actor)
        if actor.name != "local" or actor.role != "owner":
            raise RunError("仅本地 owner 可以管理参与者和角色")

    def register(self, owner, name, kind):
        with self.journal.connect(write=True) as db:
            self._owner(db, owner)
            if (
                not isinstance(name, str)
                or not re.fullmatch(r"[\w][\w.-]{0,63}", name)
                or name.casefold() in (*ROLES, "director", "local", "system", "pilot", "curator")
                or name.startswith("worker-")
            ):
                raise RunError("参与者名称无效或已保留")
            if kind not in KINDS or kind == "system":
                raise RunError("参与者类型须为 human、llm 或 program")
            if db.execute("SELECT 1 FROM role_actors WHERE name=?", (name,)).fetchone():
                raise RunError("参与者已经登记")
            token = secrets.token_urlsafe(32)
            db.execute(
                """INSERT INTO role_actors(name,kind,token_hash) VALUES(?,?,?)""",
                (name, kind, self._digest(name, token)),
            )
            return token

    def grant(self, owner, name, role, *, task=None, workspace=None):
        self._change(owner, name, role, task, workspace, revoke=False)

    def revoke(self, owner, name, role, *, task=None, workspace=None):
        self._change(owner, name, role, task, workspace, revoke=True)

    def _change(self, owner, name, role, task, workspace, *, revoke):
        with self.journal.connect(write=True) as db:
            self._owner(db, owner)
            if role == "director":
                role = "manager"
            if role not in _GRANTABLE:
                raise RunError("仅可授予或撤销 manager、prover 和 observer")
            _scope(task, workspace)
            if role == "prover" and not task:
                raise RunError("prover 授权需要指定任务")
            if (
                not isinstance(name, str)
                or not db.execute("SELECT 1 FROM role_actors WHERE name=?", (name,)).fetchone()
            ):
                raise RunError("请先登记参与者")
            args = (name, role, task or "", workspace or "")
            if revoke:
                changed = db.execute(
                    """DELETE FROM role_grants
                                      WHERE name=? AND role=? AND task=? AND workspace=?""",
                    args,
                )
                if not changed.rowcount:
                    raise RunError("没有匹配的角色授权")
            else:
                db.execute("INSERT OR IGNORE INTO role_grants VALUES(?,?,?,?)", args)

    def list(self, owner, *, include_internal=False):
        with self.journal.connect() as db:
            self._owner(db, owner)
            rows = db.execute("""SELECT a.name,a.kind,g.role,g.task,g.workspace
                                 FROM role_actors a LEFT JOIN role_grants g ON g.name=a.name
                                 ORDER BY a.name!='local',a.name,g.role,g.task,g.workspace""")
            result = {}
            for name, kind, role, task, workspace in rows:
                entry = result.setdefault(name, dict(name=name, kind=kind, grants=[]))
                if role:
                    entry["grants"].append(dict(role=role, task=task or None, workspace=workspace or None))
            if include_internal:
                config = json.loads(self._run(db)["config"])
                workers = worker_slots(config)
                if config.get("owner") == "llm":
                    result["owner"] = dict(
                        name="owner",
                        kind="llm",
                        internal=True,
                        grants=[dict(role="owner", task=None, workspace=None)],
                        delegated=True,
                    )
                manager = planner(config)
                for name in dict.fromkeys([manager, *workers, "system:verifier"]):
                    grants = []
                    if name in (manager, "system:verifier"):
                        role = "manager" if name == manager else "verifier"
                        grants.append(dict(role=role, task=None, workspace=None))
                    result[name] = dict(
                        name=name,
                        kind="system" if name == "system:verifier" else "llm",
                        internal=True,
                        grants=grants,
                    )
                for row in db.execute("""SELECT name FROM agents WHERE status='busy' AND
                                       (name LIKE 'director:%' OR name LIKE 'manager:%' OR name LIKE 'doctor:%')"""):
                    name = row["name"]
                    role = "doctor" if name.startswith("doctor:") else "manager"
                    result[name] = dict(
                        name=name,
                        kind="llm",
                        internal=True,
                        grants=[dict(role=role, task=name.partition(":")[2], workspace=None)],
                    )
                for row in db.execute("""SELECT id,agent,goal,workspace,state FROM jobs
                                      WHERE state IN ('assigned','delivered','applying') ORDER BY id"""):
                    name = row["agent"]
                    if name == "prover:" + row["goal"]:
                        result.setdefault(name, dict(name=name, kind="llm", internal=True, grants=[]))
                    if name not in result:
                        continue
                    result[name].setdefault("assignments", []).append(
                        dict(
                            job_id=row["id"], task=row["goal"], workspace=row["workspace"], state=row["state"]
                        )
                    )
                    if builtin_prover(name, row["goal"], config):
                        result[name]["grants"].append(
                            dict(role="prover", task=row["goal"], workspace=row["workspace"])
                        )
            return list(result.values())
