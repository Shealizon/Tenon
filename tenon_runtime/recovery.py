"""Validate a run against its evidence. Only the local writer may repair it."""

from collections import Counter
from contextlib import closing
import json
import re
import sqlite3

from tenon.plan import Plan
from . import budget
from .declarations import module_imports, source_header
from .proof import ProofError, ProofProject, inside, lake_root
from .scope import document, matches_rules, retained_root
from .state import LIVE, RUN_ID, RunError, encode, now, record


_BROKEN = (
    OSError,
    ValueError,
    TypeError,
    AttributeError,
    IndexError,
    KeyError,
    sqlite3.Error,
    RunError,
    ProofError,
)
_ACTIVE = ("assigned", "delivered", "conditional", "applying")
MISSING_MATHLIB = "unknown module prefix 'Mathlib'"
_MAX_DECLARATION_SOURCE = 2 * 1024 * 1024


def diagnostic_file(name):
    """Match a Lake path to a project file without stripping directories or resolving '..'."""
    return name.replace("\\", "/").removeprefix("./")


def mathlib_block(detail):
    return bool(
        re.search(
            r"unknown module prefix 'Mathlib'|(?:无法找到|未能导入|缺少|导入|无法解析|找不到|无法导入|搜索路径|修复|恢复).{0,20}Mathlib|"
            r"Mathlib.{0,16}(?:不可用|缺失|缺少|无法解析|导入失败|not found|未安装)",
            detail or "",
            re.I,
        )
    )


def _object(text):
    data = json.loads(text)
    if not isinstance(data, dict):
        raise RunError("记录应为 JSON 对象")
    return data


def _candidate(text, conditional):
    try:
        data = _object(text)
        if not isinstance(data["proof"], str) or not isinstance(data["message"], str):
            return False
        for key in ("parts", "modules", "reuse", "premises"):
            if not isinstance(data.get(key, []), list):
                return False
        if not all(isinstance(x, str) for x in data.get("premises", []) + data.get("reuse", [])):
            return False
        if not all(
            isinstance(part, dict) and isinstance(part.get("decl"), str) and isinstance(part.get("body"), str)
            for part in data.get("parts", [])
        ):
            return False
        if not all(
            isinstance(m, dict) and all(isinstance(m.get(k), str) for k in ("file", "decl", "header"))
            for m in data.get("modules", [])
        ):
            return False
        return not conditional or bool(
            data.get("condition_key") and data.get("premises") and data["proof"].strip()
        )
    except _BROKEN:
        return False


def _awaiting_owner(conn):
    return conn.execute(
        """SELECT 1 FROM messages WHERE reply IS NULL
           UNION ALL SELECT 1 FROM decisions WHERE state='pending' LIMIT 1"""
    ).fetchone()


def budget_candidates(conn, folder, progress):
    """A read-only eligibility check, repeated by the writer with live plan inputs."""
    from tenon.kernel_gate import lean_errors
    from .declarations import basic_arithmetic_target, generated_caller, original_layout
    from .session import Session

    try:
        row = conn.execute("SELECT config FROM run").fetchone()
        config = _object(row[0])
        if config.get("owner") != "llm" or (folder / "project").is_symlink() or _awaiting_owner(conn):
            return {}
        active = {}
        for job in conn.execute(
            "SELECT * FROM jobs WHERE state IN ('assigned','delivered','applying','conditional')"
        ):
            if (
                job["state"] not in ("assigned", "delivered")
                or job["batch"]
                or job["wait_for_job"]
                or job["goal"] in active
            ):
                return {}
            active[job["goal"]] = job
        candidates = {}
        project = None
        for task in progress.get("ready", []):
            if task.get("action") not in ("prove", "compose") or task.get("premises"):
                continue
            key = task["id"]
            # Empty auto-retries and handoffs can follow a failed submission.
            # Never replace an independent assignment or consume a provisional proof.
            current = active.get(key)
            old = conn.execute(
                """SELECT * FROM jobs WHERE goal=? AND state!='assigned' AND
                   (state!='rejected' OR coalesce(json_extract(result,'$.outcome'),'')!='handoff')
                   ORDER BY id DESC LIMIT 1""",
                (key,),
            ).fetchone()
            if (
                not old
                or old["batch"]
                or old["state"] not in ("rejected", "delivered")
                or not _candidate(old["result"], False)
            ):
                continue
            if (
                current
                and current["id"] != old["id"]
                and not (
                    current["state"] == "assigned"
                    and not current["result"]
                    and not current["detail"]
                    and current["first_attempt"] == 0
                    and current["agent"] == old["agent"]
                    and current["workspace"] == old["workspace"]
                    and current["id"] > old["id"]
                )
            ):
                continue
            result = _object(old["result"])
            draft = Session.read_draft(conn, key)
            if not (
                old["agent"] == draft["author"] == "prover:" + key
                and result.get("revision") == draft["revision"]
                and result.get("base")
                and result["base"] == draft["base"]
                and result.get("proof")
                and result["proof"] == draft["proof"]
                and not any(
                    result.get(k) or draft.get(k)
                    for k in ("outcome", "premises", "modules", "parts", "reuse", "stale", "joint")
                )
            ):
                continue
            project = project or ProofProject.open(folder / "project", recover=False)
            target = project.targets[key]
            if target["workspace"] != old["workspace"] or target.get("modules") or target.get("refutes"):
                continue
            proof, repair_import = result["proof"], False
            if old["state"] == "rejected":
                first = next(lean_errors(old["detail"] or ""), None)
                if not first or diagnostic_file(first[0]) != target["file"]:
                    continue
                if first[2] == MISSING_MATHLIB:
                    if (
                        key in config.get("fixed", [])
                        or not generated_caller(target)
                        or not basic_arithmetic_target(target)
                    ):
                        continue
                    repair_import = True
                elif (proof := original_layout(config.get("request"), target, proof)) == result["proof"]:
                    continue
            if result["base"] == project.base(key):
                candidates[key] = (old["id"], result["base"], proof, repair_import)
        return candidates if active.keys() <= candidates.keys() else {}
    except _BROKEN:
        return {}


def can_recheck(conn, folder, progress):
    if progress.get("state") == "done":
        # Only a revision prepared for a new reuse audit can re-enter final
        # acceptance. Never issue another receipt for an already reviewed run.
        row = conn.execute(
            """SELECT kind, CASE WHEN json_valid(data) THEN json_type(data,'$.reuse_review') END
               FROM events WHERE kind IN ('prepared','verified') ORDER BY id DESC LIMIT 1"""
        ).fetchone()
        return bool(
            row
            and row[0] == "prepared"
            and row[1] == "true"
            and not progress.get("ready")
            and not progress.get("blocked")
            and not conn.execute(
                "SELECT 1 FROM jobs WHERE state IN ('assigned','delivered','applying','conditional') LIMIT 1"
            ).fetchone()
            and not _awaiting_owner(conn)
        )
    if progress.get("ready"):
        # Journal.start invalidates quota freshness. Check the limit before
        # that handoff, then let the writer revalidate only the proof inputs.
        try:
            return bool(
                budget.snapshot(conn, home=folder.parent.parent)["hit"]
                and budget_candidates(conn, folder, progress)
            )
        except _BROKEN:
            return False
    return (
        bool(progress.get("blocked"))
        and not conn.execute(
            "SELECT 1 FROM jobs WHERE state IN ('assigned','delivered','applying') LIMIT 1"
        ).fetchone()
    )


def _carried_declarations(project):
    """Find verified plan bindings whose journal declaration events were lost.

    A checkpoint or an older manual restore can retain the append-only
    workspace inventory while dropping the live event ledger. Reconstruct only
    declarations that are still bound by the plan, marked fully verified by
    the workspace evidence, and readable from the exact project file. Pending
    goals have no proof binding and therefore cannot enter this list.
    """
    plan = Plan.load(project.plan)
    caches = {}
    for workspace in project.workspaces:
        state = project._workspace(workspace) / ".tenon/nodes.json"
        try:
            rows = json.loads(state.read_text(encoding="utf-8"))
        except (OSError, UnicodeError, ValueError, TypeError):
            rows = []
        caches[workspace] = {
            row.get("id"): row for row in rows if isinstance(row, dict) and isinstance(row.get("id"), str)
        }

    for key, item in plan.goals.items():
        proof = item.get("proof")
        if not isinstance(proof, str) or proof.count("#") != 1:
            continue
        workspace, node = proof.split("#")
        entry = caches.get(workspace, {}).get(node, {})
        if entry.get("status") != "fully_verified":
            continue
        file, decl = entry.get("lean_file"), entry.get("lean_decl_name")
        if not isinstance(file, str) or not isinstance(decl, str):
            continue
        try:
            path = inside(project._workspace(workspace), file)
            if path.stat().st_size > _MAX_DECLARATION_SOURCE:
                continue
            header = source_header(path.read_text(encoding="utf-8"), decl)
        except (OSError, UnicodeError, RuntimeError, ProofError):
            continue
        if not header:
            continue
        yield (
            key,
            dict(
                workspace=workspace,
                file=file,
                decl=decl,
                proof=proof,
                header_hash=entry.get("header_hash"),
            ),
        )


def restore_declaration_events(db):
    """Restore declaration provenance for verified bindings carried by a run.

    The synthetic events are marked ``recovered`` and are treated as
    pre-existing by the monitor timeline. Repeated repair or checkpoint
    restores are idempotent, and no unbound or pending goal is promoted.
    """
    try:
        project = ProofProject.open(db.project, recover=False)
        candidates = dict(_carried_declarations(project))
    except (OSError, UnicodeError, ValueError, TypeError, KeyError, ProofError, RecursionError):
        # Recovery must never turn a damaged checkpoint into a new failure.
        # The normal health check remains responsible for reporting the bad
        # plan or workspace to the caller.
        return []
    if not candidates:
        return []
    with db.connect(write=True) as conn:
        existing = {
            row[0]
            for row in conn.execute(
                """SELECT COALESCE(json_extract(data,'$.goal'), json_extract(data,'$.task')) FROM events
                   WHERE kind IN ('declare','declare_bundle')
                      OR (kind='tool_call' AND json_extract(data,'$.tool') IN ('proof.declare','plan.bind')
                          AND json_extract(data,'$.outcome')='success')"""
            )
            if isinstance(row[0], str)
        }
        restored = []
        for key, target in candidates.items():
            if key in existing:
                continue
            record(
                conn,
                "declare",
                "system:recovery",
                goal=key,
                workspace=target["workspace"],
                file=target["file"],
                decl=target["decl"],
                proof=target["proof"],
                header_hash=target.get("header_hash"),
                recovered=True,
                detail="从已核验工作区恢复声明事件",
            )
            restored.append(key)
    return restored


def _draft_ok(row):
    try:
        parts = json.loads(row.get("parts") or "[]")
        blocks = _object(row.get("blocks") or "{}")
        return (
            isinstance(row["proof"], str)
            and isinstance(parts, list)
            and all(isinstance(x, dict) and "decl" in x and "body" in x for x in parts)
            and set(blocks) <= {"modules", "reuse"}
            and isinstance(blocks.get("modules", []), list)
            and isinstance(blocks.get("reuse", []), list)
            and all(
                isinstance(m, dict) and m.get("decl") and m.get("file") and m.get("header")
                for m in blocks.get("modules", [])
            )
            and all(isinstance(x, str) for x in blocks.get("reuse", []))
        )
    except _BROKEN:
        return False


def _journal(db, report, issue, live):
    """Read one consistent SQLite view without creating missing files."""
    if (
        not RUN_ID.fullmatch(db.id)
        or not db.database.is_file()
        or db.database.is_symlink()
        or db.path.is_symlink()
        or db.path.parent.is_symlink()
    ):
        raise RunError("运行数据库不存在或路径异常，请查找可用检查点")
    # macOS SQLite can fail BEGIN IMMEDIATE on a worker when a mode=ro
    # snapshot holds a read lock in this process. Use the worker's open
    # mode for live checks, but forbid writes on the inspection connection.
    reader = (
        db.connect()
        if live
        else closing(sqlite3.connect(db.database.as_uri() + "?mode=ro", uri=True, timeout=3))
    )
    with reader as conn:
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA query_only=ON")
        conn.execute("PRAGMA trusted_schema=OFF")
        conn.execute("BEGIN")
        if conn.execute("PRAGMA quick_check").fetchone()[0] != "ok":
            raise RunError("SQLite 完整性检查未通过，请从检查点恢复")
        report["database"] = "ok"
        rows = conn.execute("SELECT * FROM run").fetchall()
        if len(rows) != 1 or rows[0]["id"] != db.id:
            raise RunError("运行主记录缺失或与目录不符")
        row = dict(rows[0])
        config = row["config"] = _object(row["config"])
        report["state"] = row["state"]
        if (
            not config.get("plan")
            or not config.get("codex")
            or not all(
                type(config.get(k)) is int and config[k] > 0
                for k in ("max_turns", "max_agents", "timeout", "lean_timeout", "attempts")
            )
        ):
            raise RunError("运行设置或调用限制缺失")
        tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        if not {"events", "jobs", "agents", "messages", "decisions"} <= tables:
            raise RunError("运行数据库缺少必要数据表")
        budget.check(config)
        counts, scope, assigned, edits = Counter(), None, set(), {}
        pending, high_water = set(), {}
        responses = tokens = previous_calls = local_denials = 0
        api_cents, api_incomplete = 0, False
        for kind, agent, text in conn.execute("SELECT kind,agent,data FROM events ORDER BY id"):
            data = _object(text)
            counts[kind] += 1
            if kind == "prepared" and config.get("revision", 1) > 1:
                # A pinned revision has its own session ledger, but the run
                # continues charging the same cumulative project budget.
                usage = data.get("previous_usage", {})
                if (
                    not config.get("revisions")
                    or data.get("revision") != config["revision"]
                    or data.get("checkpoint") != config["revisions"][-1]["checkpoint"]
                    or not all(
                        type(usage.get(k)) is int and usage[k] >= 0
                        for k in ("requests", "responses", "tokens")
                    )
                ):
                    raise RunError("缺少修订前的用量记录")
                api_cents, api_incomplete = usage.get("api_cents", 0), usage.get("api_incomplete", False)
                previous_calls, responses, tokens = usage["requests"], usage["responses"], usage["tokens"]
            if kind == "model_request":
                pending.add(agent)
            elif kind == "request_rejected" and agent in pending and budget.local_denial(data):
                # The agent acquired a turn, but no API request left this machine.
                pending.remove(agent)
                local_denials += 1
            elif kind in ("model_result", "chat_request"):
                if kind == "model_result" and agent in pending and data.get("success") is True:
                    responses += 1
                pending.discard(agent)
            elif kind == "token_usage":
                thread, n = data["thread_id"], data["total"]
                previous = high_water.get(thread, 0)
                if agent in pending:
                    tokens += max(0, n - previous)
                    if n > previous and str(data.get("model")).startswith("api:"):
                        if "api_cents" in data:
                            api_cents += data["api_cents"]
                        else:
                            api_incomplete = True
                high_water[thread] = max(n, previous)
            elif kind == "commission":
                scope = data["scope"]
            elif kind == "assigned" and "job" in data:
                assigned.add(data["job"])
            elif (
                kind == "tool_call"
                and data.get("tool") == "proof.edit"
                and data.get("outcome") == "success"
                and data.get("task")
            ):
                edits[data["task"]] = data.get("revision")
        calls = counts["model_request"] - local_denials
        report["charged_turns"] = config.get("charged_turns", calls)
        report["requests"] = calls + previous_calls
        total = conn.execute("SELECT coalesce(sum(turns),0) FROM agents").fetchone()[0]
        if (
            report["charged_turns"] != report["requests"]
            or total != counts["model_request"] + counts["chat_request"]
        ):
            issue("usage", "请求日志、会话计数或预算不一致，已暂停新增调用")
        meter = config.get("meter")
        if meter and (meter["responses"] != responses or meter["tokens"] != tokens):
            issue("usage", "响应轮数或 Token 用量与日志不一致，请检查本轮预算")
        if (
            api_cents != (meter or {}).get("api_cents", 0)
            or api_incomplete
            and not (meter or {}).get("api_incomplete")
        ):
            issue("usage", "API 费用与请求日志不一致，请检查本轮预算")
        if high_water and (
            not meter
            or "budget_threads" not in tables
            or dict(conn.execute("SELECT thread,total FROM budget_threads")) != high_water
        ):
            issue("usage", "会话累计用量缺失或与日志不一致，请从检查点恢复")
        if counts["prepared"] != 1:
            issue("journal", "运行初始化记录缺失或重复")
        if counts["commission"] > 1 or (counts["commission"] and not scope):
            issue("scope", "委托记录缺失或重复")
        if row["state"] == "completed" and not (db.path / "delivery.json").is_file():
            issue("export", "交付报告缺失，可用 repair 重新生成", warning=True)
        try:
            _object(row["progress"])
        except _BROKEN:
            issue("progress", "进度摘要损坏，可从当前计划重建", warning=True)
        jobs = [dict(r) for r in conn.execute("SELECT * FROM jobs")]
        if assigned - {j["id"] for j in jobs}:
            issue("jobs", "已有分工缺少任务记录，请从检查点恢复")
        drafts = (
            {r["task"]: dict(r) for r in conn.execute("SELECT * FROM drafts")} if "drafts" in tables else {}
        )
    return row, scope, jobs, drafts, edits


def _project(db, row, scope, project, issue):
    config = row["config"]
    if project.goal != row["goal"] or project.plan != inside(project.root, config["plan"]):
        raise RunError("工程目标或计划路径与本轮登记不一致")
    for workspace in project.workspaces:
        root = project._workspace(workspace)
        if not lake_root(root):
            issue("workspace", f"工作区 {workspace} 缺少 Lake 配置")
        state = inside(root, ".tenon")
        if state.exists():
            for name in ("nodes.json", "workspace.json", "verifications.jsonl", "operations.jsonl"):
                if not inside(state, name).is_file():
                    issue("evidence", f"{workspace} 缺少 {name}")
    plan = Plan.load(project.plan)
    if (
        not project.environment
        and not config.get("environment")
        and config.get("input") in ("paper", "problem")
        and any(
            plan.states.get(row["goal"]) != "done"
            and any(
                m.partition(".")[0] == "Mathlib"
                for m in module_imports(project.targets.get(row["goal"], {}).get("header", ""))
            )
            for row in db.rows(
                "SELECT DISTINCT goal FROM jobs WHERE state='rejected' AND instr(detail,?)>0",
                (MISSING_MATHLIB,),
            )
        )
    ):
        issue(
            "missing_mathlib",
            "基础工程无法导入 Mathlib。请检查 Lean 环境，使用 repair --run "
            + db.id
            + " --mathlib <同版本环境目录> 补齐依赖。",
            warning=True,
        )
    root = plan.goals[project.goal]
    waiting = config.get("retained", [])
    retained = (
        waiting
        and retained_root(root, waiting, project.targets)
        and all(
            plan.items[i["goal"]]["statement"] == i["statement"]
            and plan.items[i["goal"]].get("source") == i["source"]
            for i in waiting
        )
    )
    if (
        config.get("inventory")
        and ((root.get("children") and not retained) or row["state"] == "completed")
        and not scope
    ):
        issue("scope", "已登记目标但原始委托事件缺失，不会重新接件")
    if scope:
        if (
            not matches_rules(scope, config, project.goal, plan.validation)
            or not scope["items"]
            or scope.get("document") != document(db)
            or (waiting and scope["items"][: len(waiting)] != waiting)
        ):
            issue("scope", "原文、目标或验收规则与接件记录不符")
        # A committed commission may precede its first materialisation.
        pending_append = retained and len(scope["items"]) > len(waiting) and row["state"] != "completed"
        if not config.get("inventory") or (root.get("children") and not pending_append):
            for item in scope["items"]:
                key = item["goal"]
                target = plan.items.get(key, {})
                if (
                    target.get("statement") != item["statement"]
                    or target.get("source", "") != item.get("source", "")
                    or config.get("inventory")
                    and key not in root["children"]
                ):
                    issue("scope", f"委托项目 {key} 与计划不符")
    elif config.get("document") != document(db) and "document" in config:
        issue("source", "输入论文与启动时的副本不符")
    if row["state"] == "completed" and plan.states[project.goal] != "done":
        issue("delivery", "上次已交付，但当前工程证据不再完整")
    for key in config.get("fixed", []):
        if key not in project.targets:
            issue("target", f"预设接口 {key} 缺失")
    for key, target in project.targets.items():
        if key not in plan.items or target["workspace"] not in project.workspaces:
            issue("target", f"声明 {key} 与工程不匹配")
        if not all(target.get(k) for k in ("header", "file", "decl")):
            issue("target", f"声明 {key} 不完整")
    return plan


def _queue(plan, project, jobs, drafts, edits, issue):
    repairs = []
    seen = set()
    for job in jobs:
        key, state = job["goal"], job["state"]
        if state not in _ACTIVE:
            continue
        if (
            key in seen
            or key not in plan.items
            or project.targets.get(key, {}).get("workspace") != job["workspace"]
        ):
            issue("assignment", f"{key} 的在途任务重复、缺少声明或工作区不符")
            continue
        seen.add(key)
        draft = drafts.get(key)
        if draft and not _draft_ok(draft):
            repairs.append(("draft", key, draft, f"{key} 草稿损坏，隔离旧内容并保留原分工"))
        elif draft and draft.get("diagnostics"):
            try:
                _object(draft["diagnostics"])
            except _BROKEN:
                repairs.append(("diagnostics", key, draft, f"{key} 诊断已损坏，保留草稿并清除诊断"))
        elif key in edits and not draft:
            issue("draft_missing", f"{key} 的草稿已丢失，按任务记录继续", warning=True)
        if (
            state == "conditional"
            and not _candidate(job["result"], True)
            and _candidate(job["result"], False)
        ):
            repairs.append(("recheck", key, job, f"{key} 条件记录不完整，保留正文并重新验证"))
        elif state != "assigned" and not _candidate(job["result"], state == "conditional"):
            if (
                state == "applying"
                and plan.states[key] in ("done", "review")
                and plan.goals[key].get("proof") == f"{job['workspace']}#{key}"
            ):
                # Never decode a damaged candidate to acknowledge an intact commit.
                status = "accepted" if plan.states[key] == "done" else "awaiting_review"
                repairs.append((status, key, job, f"{key} 已合入，按正式绑定恢复交接"))
                continue
            repairs.append(("candidate", key, job, f"{key} 缺少完整候选，撤销条件状态并交回原执行者"))
    return repairs


def _reset(db, repairs):
    # Preserve damaged material privately, never expose proof text to event viewers.
    with db.connect(write=True) as conn:
        conn.execute("""CREATE TABLE IF NOT EXISTS recovery_archive(
                        time TEXT, kind TEXT, task TEXT, original TEXT)""")
        for kind, key, old, detail in repairs:
            stamp = now()
            conn.execute("INSERT INTO recovery_archive VALUES(?,?,?,?)", (stamp, kind, key, encode(old)))
            if kind in ("accepted", "awaiting_review"):
                conn.execute(
                    "UPDATE jobs SET state=?,result=NULL,detail=?,updated=? WHERE id=?",
                    (kind, detail, stamp, old["id"]),
                )
                db._prepare_threads(conn)
                conn.execute("DELETE FROM prover_threads WHERE task=?", (key,))
                record(
                    conn,
                    kind,
                    old["agent"],
                    goal=key,
                    job=old["id"],
                    detail=detail,
                    task_id="prove:" + key,
                    recovered=True,
                )
            elif kind == "diagnostics":
                conn.execute("UPDATE drafts SET diagnostics=NULL WHERE task=?", (key,))
            elif kind == "recheck":
                conn.execute("UPDATE jobs SET state='delivered',updated=? WHERE id=?", (stamp, old["id"]))
                record(
                    conn,
                    "delivered",
                    old["agent"],
                    goal=key,
                    job=old["id"],
                    detail=detail,
                    task_id="prove:" + key,
                    recovered=True,
                )
            elif kind == "draft":
                fields = ["revision=revision+1", "proof=''", "diagnostics=NULL", "updated=?"]
                fields.extend(k + "=NULL" for k in ("blocks", "parts", "base") if k in old)
                conn.execute("UPDATE drafts SET " + ",".join(fields) + " WHERE task=?", (stamp, key))
            else:
                conn.execute(
                    """UPDATE jobs SET state='assigned',result=NULL,detail=?,updated=? WHERE id=?""",
                    (detail, stamp, old["id"]),
                )
                record(
                    conn,
                    "assigned",
                    old["agent"],
                    goal=key,
                    job=old["id"],
                    workspace=old["workspace"],
                    task_id="prove:" + key,
                    instruction=old["instruction"],
                    recovered=True,
                )
            record(conn, "repaired", goal=key, detail=detail, resource=kind)


def inspect_run(db, *, repair=False, live=False):
    """Do not launch models or Lean. For repairs the caller must hold the run lock."""
    from .proof import recover_workspace_files

    report = dict(ok=False, id=db.id, issues=[], repaired=[], warnings=[])

    def issue(code, message, *, warning=False):
        report["warnings" if warning else "issues"].append(dict(code=code, message=message))

    try:
        row, scope, jobs, drafts, edits = _journal(db, report, issue, live)
        pending = (db.project / ".proof-pending.json").exists()
        if pending and not repair:
            issue("transaction", "存在未完成的工程事务，请用 repair 或 resume 检查并恢复")
            return report
        if db.project.is_symlink():
            raise RunError("工程目录不能是符号链接")
        fix = repair and not report["issues"]
        project = ProofProject.open(db.project, recover=fix)
        if pending:
            report["repaired"].append("已回滚中断的工程事务")
        for entry in recover_workspace_files(project, apply=fix):
            text = entry["message"] + " " + entry["path"]
            if entry["fixed"]:
                report["repaired"].append(text)
                db.event("repaired", detail=text, resource="workspace")
            else:
                issue("snapshot", text)
        plan = _project(db, row, scope, project, issue)
        repairs = _queue(plan, project, jobs, drafts, edits, issue)
        if repairs and fix and not report["issues"]:
            _reset(db, repairs)
            report["repaired"].extend(item[-1] for item in repairs)
        else:
            for kind, _, _, detail in repairs:
                issue(kind, detail)
        report["ok"] = not report["issues"]
    except _BROKEN as exc:
        issue("integrity", f"无法确认运行完整性，{exc}")
    return report


def require_ok(result):
    if not result["ok"]:
        detail = "，".join(i["message"] for i in result["issues"][:3])
        raise RunError(f"运行数据未通过检查。{detail}。请运行 tenon doctor --run {result['id']}")


def repair_run(db):
    """Only called under the local run lock. Never start a model or compile."""
    from .report import save_review

    health = inspect_run(db, repair=True)
    if health["ok"]:
        recovered = restore_declaration_events(db)
        if recovered:
            health["repaired"].append(f"已恢复 {len(recovered)} 项声明事件")
        # A dead supervisor may have left busy markers. Owning the lock proves
        # this is not an active supervisor, even when its old PID is reused.
        if health["state"] in LIVE:
            db.state("interrupted", "已核对工程和未完成任务，等待恢复")
            health["state"] = "interrupted"
        project = ProofProject.open(db.project, recover=False)
        db.frontier(project.next(early=True))
        db.event("repair", "user", count=len(health["repaired"]))
        save_review(db)
        health["repaired"].append("已刷新计划进度、委托与交付报告")
    return health


def auto_checkpoint(db):
    """An unavailable backup destination must never change a proof verdict."""
    from .checkpoints import checkpoint

    try:
        require_ok(inspect_run(db, live=True))
        saved = checkpoint(db, automatic=True)
        db.event("checkpoint", **saved)
    except _BROKEN as exc:
        db.event("checkpoint_failed", detail=str(exc)[:500])


def _mathlib_base(source, main, toolchain):
    """Build a minimal Main environment from trusted pinned dependencies, never local Lean sources."""
    from .proof import copy_pinned_packages
    from .protocol import MATHLIB_URL, basic_workspace, mathlib_config

    lock = _object((source / "lake-manifest.json").read_text(encoding="utf-8"))
    packages = lock.get("packages", [])
    by_name = {p["name"]: p for p in packages}
    mathlib = by_name.get("mathlib", {})
    if (
        lock.get("packagesDir") != ".lake/packages"
        or lock.get("lakeDir") != ".lake"
        or len(by_name) != len(packages)
        or mathlib.get("url", "").removesuffix(".git") != MATHLIB_URL
        or any(
            pkg["type"] != "git"
            or not re.fullmatch(r"[0-9a-f]{40}", pkg["rev"])
            or not re.fullmatch(r"[\w-]+", pkg["name"])
            or pkg["name"] != "mathlib"
            and not pkg.get("inherited")
            or not (source / ".lake/packages" / pkg["name"]).is_dir()
            for pkg in packages
        )
    ):
        raise RunError("请选择同一 Lean 版本、仅依赖锁定 Mathlib 的本地 Lake 环境")
    basic_workspace(main.parent, toolchain)
    mathlib_config(main, mathlib["rev"])
    (main / "lake-manifest.json").write_text(encode(dict(lock, name="Main")) + "\n", encoding="utf-8")
    copy_pinned_packages(source, main)


def repair_mathlib(db, source):
    """Under owner lock, repair only an untouched basic workspace and replay exact failed candidates."""
    from contextlib import ExitStack
    from pathlib import Path
    import shutil
    import tempfile
    from .checkpoints import checkpoint
    from .proof import META, copy_pinned_packages
    from .protocol import basic_workspace, mathlib_cache_path, mathlib_environment

    require_ok(inspect_run(db))
    info = db.info()
    config = info["config"]
    old = ProofProject.open(db.project, recover=False)
    main = old.root / "main"
    if (
        info["state"] not in ("blocked", "paused", "failed")
        or config.get("environment")
        or config.get("input") not in ("problem", "paper")
        or old.environment
        or old.workspaces != ["main"]
        or old.plan != old.root / "plan.json"
        or db.pending()
        or any(
            f.name not in (META, "plan.json", "main", ".proof.lock") or f.is_symlink()
            for f in db.project.iterdir()
        )
        or any(
            f.name not in ("lakefile.toml", "lean-toolchain", "lake-manifest.json") or f.is_symlink()
            for f in main.iterdir()
        )
        or (main / "lake-manifest.json").is_file()
        and _object((main / "lake-manifest.json").read_text(encoding="utf-8")).get("packages")
    ):
        raise RunError("仅支持无已发布成果、无自定义依赖的基础工程，请保留原工程")
    toolchain = (main / "lean-toolchain").read_text(encoding="utf-8").strip()
    cache = mathlib_cache_path(db.home, toolchain)
    source = source.expanduser().resolve(strict=True)
    if (source / "lean-toolchain").read_text(encoding="utf-8").strip() != toolchain:
        raise RunError("请选择同一 Lean 版本的 Mathlib 环境")
    saved = checkpoint(db)
    with tempfile.TemporaryDirectory(dir=db.path, prefix=".repair-") as directory:
        parent = Path(directory)
        basic_workspace(parent, toolchain)
        if (parent / "main/lakefile.toml").read_bytes() != (main / "lakefile.toml").read_bytes():
            raise RunError("Lake 配置已自定义，不会覆盖")
        stage = parent / "project"
        shutil.copytree(db.project, stage)
        project = ProofProject.open(stage)
        plan = Plan.load(project.plan)
        if any(g.get("proof") for g in plan.items.values()):
            raise RunError("项目已有证明，不会切换依赖")
        opened = [k for k, g in plan.items.items() if mathlib_block(g.get("blocked"))]
        for key in opened:
            project.resume(key)
        candidates = {}
        for job in db.rows("SELECT * FROM jobs WHERE state='rejected' ORDER BY id DESC"):
            key = job["goal"]
            if (
                key in candidates
                or key not in project.targets
                or not _candidate(job["result"], False)
                or MISSING_MATHLIB not in (job["detail"] or "")
            ):
                continue
            payload = _object(job["result"])
            if (
                payload["proof"].strip()
                and payload.get("base") == project.base(key)
                and not any(payload.get(k) for k in ("premises", "modules", "reuse", "parts"))
            ):
                candidates[key] = (job, payload)
        cache.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=cache.parent) as folder, ExitStack() as undo:
            seed = Path(folder) / "main"
            if cache.exists():
                mathlib_environment(db.home, toolchain, "import Mathlib")
                if (
                    _object((cache / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
                    != _object((source / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]
                ):
                    raise RunError("当前版本已有不同的 Mathlib 环境，保留原配置")
                seed = cache
            else:
                _mathlib_base(source, seed, toolchain)
            dest = stage / "main"
            for file in ("lakefile.toml", "lake-manifest.json"):
                shutil.copyfile(seed / file, dest / file)
            copy_pinned_packages(seed, dest)
            project.environment = "main"
            project._save()
            project._run("lake", "env", "lean", "--stdin", cwd=dest, data="import Mathlib\n")
            if (dest / "lake-manifest.json").read_bytes() != (seed / "lake-manifest.json").read_bytes():
                raise RunError("Lake 改写了依赖版本，取消修复")
            ready = {item["id"] for item in project.next(early=True)["ready"]}
            retries = [
                (job, dict(payload, base=project.base(key), revision=None))
                for key, (job, payload) in candidates.items()
                if key in ready
            ]
            with db.connect(write=True) as conn:
                db.project.rename(parent / "original")
                undo.callback((parent / "original").rename, db.project)
                stage.rename(db.project)
                undo.callback(db.project.rename, stage)
                conn.execute(
                    """UPDATE run SET config=json_set(json_remove(config,'$.system_env','$.system_toolchain'),
                                '$.environment',?),state='paused',
                                updated=?,detail='已补齐 Mathlib，等待恢复核验'""",
                    (str(cache), now()),
                )
                record(conn, "checkpoint", "user", **saved)
                record(
                    conn,
                    "repaired",
                    "user",
                    resource="mathlib",
                    goals=opened,
                    detail="已核对 Mathlib 导入，原候选等待正式核验",
                )
                for key in opened:
                    record(conn, "task_resumed", "user", goal=key)
                for job, payload in retries:
                    new = conn.execute(
                        """INSERT INTO jobs(agent,goal,workspace,instruction,state,updated)
                                    SELECT agent,goal,workspace,instruction,'assigned',? FROM jobs WHERE id=?""",
                        (now(), job["id"]),
                    ).lastrowid
                    db._set_job(
                        conn,
                        dict(job, id=new),
                        "delivered",
                        "恢复环境后重验原候选",
                        payload,
                        recovered=True,
                        previous_job=job["id"],
                    )
                if seed != cache:
                    seed.rename(cache)
                    undo.callback(cache.rename, seed)
            undo.pop_all()
    health = repair_run(db)
    health.update(
        reopened=opened, recheck=[job["goal"] for job, _ in retries], checkpoint=saved["checkpoint"]
    )
    return health
