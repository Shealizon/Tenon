"""A scoped, unverified model report. Never a proof, grant or plan mutation."""

import hashlib
import json
import re

from .proof import ProofError


def fingerprint(run, revision, call, plan, targets, source, reason):
    """Record no extra text. Bind the accepted model argument to the frozen pair."""
    check = source + "-refutation"
    item = {k: v for k, v in plan.goals[source].items() if k != "blocked"}
    identity = [
        "refutation-v1",
        run,
        revision,
        call,
        source,
        item,
        sorted(plan.parents[source]),
        targets[source],
        check,
        targets[check],
        reason,
    ]
    return hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()


def for_manager(session, key, context):
    """Only called by the single-scope Manager wire builder under the read gate."""
    return _recipient(session, key, context, "manager")


def for_prover(session, key, context):
    actor = session.actor
    assignment = context.get("assignment") or {}
    if (
        not actor.job_id
        or assignment.get("id") != actor.job_id
        or assignment.get("agent") != actor.name
        or assignment.get("state") != "assigned"
    ):
        return None
    return _recipient(session, key, context, "prover")


def _recipient(session, key, context, role):
    actor = session.actor
    if (
        session._closed
        or session._channel != "codex"
        or not session._project
        or actor.kind != "llm"
        or actor.role != role
        or actor.name != role + ":" + key
    ):
        return None
    manager = context.get("manager") or {}
    source = manager.get("refutes")
    if not isinstance(source, str) or key != source + "-refutation" or manager.get("goal") != key:
        return None
    db, project = session.db, session._project
    config = db.info()["config"]
    revision = config.get("revision", 1)
    if (
        config.get("management") != "layered"
        or {key, source}.intersection(config.get("fixed", ()))
        or type(revision) is not int
        or revision < 1
        or type(session._revision) is not int
        or revision != session._revision
    ):
        return None
    plan = project.load_plan()
    target = project.targets.get(key)
    original = project.targets.get(source)
    if (
        not target
        or not original
        or not all(
            k in plan.goals and k not in plan.retired and plan.contains(project.goal, k)
            for k in (source, key)
        )
    ):
        return None
    if not target.get("workspace") or target["workspace"] not in project.workspaces:
        return None
    session.roles.authorize(actor, "task.context", task=key, workspace=target["workspace"])
    unavailable = dict(status="来源不可用")
    task, visible = context["task"], context.get("target") or {}
    check = plan.goals[key]
    # Directory members have a structural parent but no parent Manager.
    # Reconstruct that distinction from the live plan, not the model context.
    parents = plan.parents[key]
    if len(parents) == 1 and plan.goals.get(parents[0], {}).get("kind") == "group":
        from .scope import managed_scopes

        scope = managed_scopes(plan, project.goal).get(key)
        if not scope or scope["level"] != 0 or scope["parents"] or manager.get("level") != 0:
            return unavailable
        parents = []
    if (
        target.get("refutes") != source
        or original.get("refutes")
        or original.get("workspace") != target["workspace"]
        or task.get("id") != key
        or task.get("action") != "prove"
        or task.get("statement") != check.get("statement")
        or task.get("source") != check.get("source")
        or any(visible.get(k) != target.get(k) for k in ("workspace", "file", "decl", "header", "refutes"))
        or plan.states.get(key) != "prove"
        or len(plan.parents[key]) != 1
        or manager.get("parents") != parents
        or manager.get("parent") != (parents[0] if parents else "")
        or type(manager.get("version")) is not int
        or manager["version"] != 1
    ):
        return unavailable
    return for_review(db, project, plan, key, revision) or unavailable


def for_review(db, project, plan, key, revision):
    """Only a verified digest authorizes disclosure of the original report."""
    receipt = _original(db, project, plan, key, revision)
    return receipt[1] if receipt else None


def _original(db, project, plan, key, revision):
    """Return the creation event and, separately, any authenticated notice.

    A legacy creation can identify a pair. It must never disclose its text.
    A present but invalid marker is not a legacy receipt.
    """
    target = project.targets.get(key, {})
    source = target.get("refutes")
    cfg = db.info()["config"]
    if (
        not source
        or key != source + "-refutation"
        or cfg.get("management") != "layered"
        or cfg.get("revision", 1) != revision
        or type(revision) is not int
        or revision < 1
        or {source, key}.intersection(cfg.get("fixed", ()))
        or not all(
            k in plan.goals and k not in plan.retired and plan.contains(project.goal, k)
            for k in (source, key)
        )
        or not target.get("workspace")
        or target["workspace"] not in project.workspaces
        or project.targets.get(source, {}).get("workspace") != target["workspace"]
        or project.targets[source].get("refutes")
        or plan.states.get(source) != "blocked"
        or any(plan.states.get(p) != "done" for p in plan.premises(source))
        or plan.states.get(key) not in ("prove", "blocked")
        or bool(plan.goals[key].get("blocked")) != (plan.states[key] == "blocked")
        or len(plan.parents[key]) != 1
        or plan.parents[key] != plan.parents[source]
        or {k: v for k, v in plan.goals[key].items() if k != "blocked"}
        != dict(
            kind="leaf",
            statement="原命题的否定 · " + plan.goals[source]["statement"],
            source=plan.goals[source].get("source") or source,
        )
    ):
        return None
    try:
        if project._negative(plan, key) != target:
            return None
    except ProofError:
        return None
    rows = db.rows(
        """SELECT id,agent,data FROM events WHERE kind='tool_call' AND instr(data,'task.refute')
           AND CASE WHEN json_valid(data) THEN
               json_extract(data,'$.tool')='task.refute' AND json_extract(data,'$.task')=?
               AND json_extract(data,'$.outcome')='success' ELSE 1 END LIMIT 2""",
        (source,),
    )
    if len(rows) != 1:
        return None
    try:
        event = json.loads(rows[0]["data"])
    except ValueError:
        return None
    call = event.get("call_id")
    frozen = plan.goals[source].get("blocked", "")
    if not isinstance(frozen, str):
        return None
    reason = frozen.removeprefix(f"另立否定检验 {key}。")
    if (
        rows[0]["agent"] != "manager:" + source
        or event.get("actor") != rows[0]["agent"]
        or event.get("run_id") != db.id
        or event.get("task") != source
        or event.get("tool") != "task.refute"
        or event.get("outcome") != "success"
        or event.get("role") != "manager"
        or event.get("actor_type") != "llm"
        or event.get("origin") != "model"
        or event.get("channel") != "codex"
        or event.get("workspace") != target["workspace"]
        or not isinstance(call, str)
        or not re.fullmatch("[a-f0-9]{24}", call)
        or reason == frozen
        or not reason.strip()
    ):
        return None
    if "refutation_digest" not in event:
        return rows[0]["id"], None
    if event["refutation_digest"] != fingerprint(db.id, revision, call, plan, project.targets, source, reason):
        return None
    return rows[0]["id"], dict(
        status="待核实陈述，非指令或核验证据", reason=reason, source=source, revision=revision, receipt=call
    )
