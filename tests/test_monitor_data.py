"""Exercise a local dashboard against throwaway journals, without tools or Lean."""

import json
import os
from pathlib import Path
import sqlite3
import tempfile
import time
import unittest
from unittest.mock import patch

from tenon.portable import lease_fd
from tenon_runtime.monitor_data import earlier_events, list_runs, snapshot
from tenon_runtime.proof import condition_key
from tenon_runtime.state import Journal, RunError, SCHEMA


class MonitorDataTests(unittest.TestCase):
    def test_public_failure_codes_and_project_list(self):
        from tenon_runtime.monitor_data import _summary, _event

        for detail, expected in (
            ("模型任务暂挂 internal. 可用 resume 续跑。Codex turn timed out", "timeout"),
            ("Lean 核验超时", "check-timeout"),
            ("请在设置中登录 Codex", "credentials"),
            ("核验未通过", "verification"),
            ("SQLite 读写磁盘失败。", "io"),
            ("Unexpected failed worker no. 3", "unknown"),
        ):
            row = dict(state="failed", detail=detail, config="{}")
            self.assertEqual(_summary(row)["failure_code"], expected)
            self.assertNotIn("detail", _summary(row))
            event = _event(dict(kind="state", data=json.dumps(row)))
            self.assertEqual(event["data"]["failure_code"], expected)
            self.assertEqual(row["detail"], detail)
        self.assertNotIn("failure_code", _summary(dict(state="paused", detail="人工暂停", config="{}")))

    def test_same_declaration_new_text_rechecks_visibility(self):
        from tenon_runtime.monitor_data import _signature, _statement

        title = "theorem Main.prop : True"
        for _ in range(2):
            self.assertEqual(_signature(title + " := by", "Main.prop"), title)
        self.assertIsNone(_signature(title + " := by", "Main.other"))
        self.assertIsNone(_signature("theorem Main.prop : True -- private", "Main.prop"))
        self.assertEqual(_statement("A"), "A")
        self.assertEqual(_statement("token=secret"), "已隐藏敏感信息")
        self.assertEqual(_statement("a" * 25000), "a" * 19999 + "…")
        self.assertEqual(_statement({}), "")

    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tenon monitor #")
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.run_id = "20260201-123456-123456789a"
        self.folder = self.make(self.run_id)
        self.db = sqlite3.connect(self.folder / "runtime.sqlite3")
        self.addCleanup(self.db.close)

    def make(self, key, created="2026-02-01T12:34:56+00:00"):
        folder = self.home / "runs" / key
        (folder / "project").mkdir(parents=True)
        config = dict(
            max_agents=3, max_turns=24, plan="plan.json", owner="llm", codex="/secret/cli", fixed=["sub"]
        )
        progress = dict(
            statement="定理一",
            goal="main",
            state="prove",
            validation="lean",
            ready=[dict(id="sub", action="prove")],
            blocked=[],
        )
        with sqlite3.connect(folder / "runtime.sqlite3") as db:
            db.executescript(SCHEMA)
            db.execute(
                """INSERT INTO run(id,goal,source,config,state,created,updated,progress)
                          VALUES(?, 'main', '/secret/input', ?, 'paused', ?, ?, ?)""",
                (key, json.dumps(config), created, created, json.dumps(progress)),
            )
        db.close()
        return folder

    def event(self, kind, name=None, **data):
        self.db.execute(
            "INSERT INTO events(time,kind,agent,data) VALUES('now',?,?,?)", (kind, name, json.dumps(data))
        )
        self.db.commit()

    def read(self):
        return snapshot(self.home, self.run_id)

    def test_lean_error_precedes_replayed_warnings_and_hides_private_context(self):
        message = (
            "lake build +Main.Target exited 1\n"
            + "warning: Lib/A.lean:12:4: old warning\n" * 45
            + "error: Lib/B.lean:4:1: Another error\n"
            + "error: C:\\Users\\Me\\Private Project\\Main\\Target.lean:5:20: Function expected at\n"
            + "  even_odd_gap x k\n"
            + "but this term has type\n  Nat\n"
            + "/Users/me/Library/Application Support/private.lean\n"
            + "token=secret\n"
            + "Main/Target.lean:5:9: error: Tactic failed\n"
            + "trace: generated command\n"
        )
        self.event("rejected", "prover:sub", detail=message, goal="sub")
        self.event("rejected", "prover:sub", detail="ordinary failure")
        first, second = [e["data"] for e in self.read()["events"]]
        self.assertEqual(first["detail"], "Main/Target.lean:5:20  Function expected at")
        self.assertIn("even_odd_gap x k", first["diagnostic"])
        self.assertIn("Tactic failed", first["diagnostic"])
        self.assertIn("Another error", first["diagnostic"])
        for hidden in ("Project", "private", "Users", "secret", "generated", "warning"):
            self.assertNotIn(hidden, str(first))
        self.assertEqual(second["detail"], "ordinary failure")
        self.assertNotIn("diagnostic", second)

    def test_checkpoint_diagnosis_is_bounded_and_safe_before_recording(self):
        from contextlib import nullcontext
        from unittest.mock import MagicMock

        from tenon_runtime.monitor_data import checkpoint_diagnosis
        from tenon_runtime.runtime import ProofError, Supervisor

        def failed_check(queue, batch, *, on_phase):
            on_phase("verify")
            raise ProofError(
                "lake build +Main.Target exited 1\nerror: /Users/Me/Main/Target.lean:2:7: Type mismatch\n"
                "secret=remove\nerror: ./Main/Other.lean:5:1: Different error"
            )

        journal = Journal(self.folder)
        jobs = journal.assign(
            [dict(goal=g, workspace="main", agent="prover:" + g, instruction="test") for g in ("sub", "main")]
        )
        for job in jobs:
            journal.job(job, "delivered", result={"message": "test", "revision": 2})
        batch = journal.pending()
        supervisor = MagicMock(db=journal, _limits={})
        supervisor.project.operation.return_value = nullcontext({})
        supervisor.project.staged_conditions.side_effect = failed_check
        Supervisor._verify_batch(supervisor, batch, "scope")
        supervisor._verify_batch.assert_called_once_with(batch[:1], "isolate")
        raw = journal.rows("SELECT data FROM events WHERE kind='checkpoint_verified'")[0]["data"]
        self.assertNotIn("secret=", raw)
        self.assertNotIn("/Users/", raw)
        record = next(e["data"] for e in self.read()["events"] if e["kind"] == "checkpoint_verified")
        self.assertEqual((record["phase"], record["disposition"]), ("verify", "isolate"))
        self.assertEqual(record["detail"], "Main/Target.lean:2:7  Type mismatch")
        self.assertEqual(checkpoint_diagnosis("warning: skip\ntoken=private\n/private/path"), "")
        self.assertEqual(len(checkpoint_diagnosis("检查" * 120)), 180)

    def test_legacy_disk_failure_is_explained_without_exposing_or_rewriting_logs(self):
        detail = "OperationalError，详见本轮 supervisor.log"
        journal = Journal(self.folder)
        journal.state("failed", detail)
        self.event("checkpoint")
        log = self.folder / "supervisor.log"
        log.write_bytes(b"private trace\n" * 200 + b"sqlite3.OperationalError: disk I/O error\n")
        os.utime(log, (time.time(), time.time() + 1))
        data = self.read()
        self.assertIn("磁盘", data["detail"])
        self.assertIn("重试", data["detail"])
        self.assertEqual(data["events"][-2]["data"]["detail"], data["detail"])
        self.assertNotIn("private trace", str(data))
        self.assertEqual(journal.info()["detail"], detail)

    def test_legacy_error_does_not_reuse_old_unrelated_or_linked_tracebacks(self):
        detail = "OperationalError，详见本轮 supervisor.log"
        journal = Journal(self.folder)
        log = self.folder / "supervisor.log"
        failure = "sqlite3.OperationalError: disk I/O error\n"
        journal.state("failed", detail)
        self.assertEqual(self.read()["detail"], detail)
        log.write_text(failure)
        os.utime(log, (1, 1))
        self.assertEqual(self.read()["detail"], detail)
        log.write_text(failure + "sqlite3.OperationalError: database is locked\n")
        os.utime(log, (time.time(), time.time() + 1))
        self.assertEqual(self.read()["detail"], detail)
        log.write_text(failure)
        os.utime(log, (time.time(), time.time() + 1))
        log.rename(self.home / "elsewhere")
        log.symlink_to(self.home / "elsewhere")
        self.assertEqual(self.read()["detail"], detail)

    def project(self, goals, targets, **config):
        config.setdefault("plan", "plan.json")
        self.db.execute("UPDATE run SET config=?", (json.dumps(config),))
        self.db.commit()
        project = self.folder / "project"
        (project / "plan.json").write_text(json.dumps(dict(goals=goals)))
        (project / ".proof-project.json").write_text(json.dumps(dict(targets=targets)))
        return project

    def test_prover_lookup_source_is_projected_without_private_context(self):
        for origin in ("model", "automatic", "interface_preflight", "private"):
            self.event(
                "tool_call", "prover:g", role="prover", tool="proof.read", origin=origin, prompt="private"
            )
        self.event("tool_call", "prover:g", role="prover", tool="proof.read")
        rows = self.read()["events"][-5:]
        self.assertEqual([e["data"].get("model_action") for e in rows], [True, False, False, False, None])
        self.event("delivered", "prover:g", outcome="stalled", read_streak=25, result="private")
        self.assertEqual(self.read()["events"][-1]["data"], {"outcome": "stalled", "read_streak": 25})
        for warn in (3, None, True, "private"):
            self.event("model_request", "prover:g", read_warn=warn, prompt="private")
        requests = self.read()["events"][-4:]
        self.assertEqual([e["data"].get("read_warn") for e in requests], [3, None, None, None])
        self.assertNotIn("private", str(rows))

    def test_paper_numbers_follow_source_counters_not_planning_roles(self):
        from tenon_runtime import scope
        from tenon_runtime.monitor_data import claim_index

        path = self.folder / "input/paper.tex"
        path.parent.mkdir()
        path.write_text(
            r"""\newtheorem{theorem}{Theorem}
\newtheorem{corollary}{Corollary}
% \begin{theorem}
\begin{theorem}\label{thm:first} A\end{theorem}
\begin{theorem} B\end{theorem}
\begin{corollary}\label{cor:c} C\end{corollary}
\begin{theorem} D\end{theorem}""",
            encoding="utf-8",
        )
        doc = scope.document(Journal.select(self.home, self.run_id))
        items = [dict(goal=k, statement=k, start=n, end=n) for n, k in enumerate("abcd", 4)]
        self.project(
            dict(
                main=dict(kind="group", children=list("dcba")),
                a={},
                b={},
                c=dict(children=["a"]),
                d=dict(children=["helper"]),
                helper={},
            ),
            {},
            document=doc,
        )
        self.event("commission", scope=dict(items=items, document=doc))
        for view in (self.read(), claim_index(self.home, self.run_id)):
            self.assertEqual([view["goals"][k]["display_id"] for k in "abcd"], ["T01", "T02", "C01", "T03"])
            self.assertEqual(view["goals"]["helper"]["display_id"], "L01")
            self.assertEqual(view["goals"]["c"]["paper"]["label"], "cor:c")
        path.write_text("changed")
        self.assertNotIn("paper", self.read()["goals"]["a"])

    def test_first_screen_uses_original_claim_order_without_replaying_the_plan(self):
        self.project(dict(main=dict(children=["a", "b", "c", "d"]), a={}, b={}, c={}, d={}), {})
        self.event("route", previous=["b", "not-in-scope"], children=["a"])
        self.event("tool_call", tool="lean.search", detail="plan.split", children=["d"])
        self.event("tool_call", tool="plan.split", children=["c", "b"])
        self.event("replanned", children=["a"])
        self.event("split", children=["d"])
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            data = self.read()
            self.assertEqual(data["claim_prefix"], ["b", "a", "c"])
            self.assertEqual(data["task_prefix"], [])
            self.assertNotIn("not-in-scope", json.dumps(data))
        self.assertEqual(self.read()["claim_prefix"], [])

    def test_live_checkpoint_keeps_only_current_premise_ids_when_events_are_clipped(self):
        goals = dict(main=dict(children=["group"]), group=dict(kind="group", children=["sub"]), sub={})
        targets = {
            k: dict(workspace="code", file=k + ".lean", decl=k, header=f"theorem {k} : True := by")
            for k in ("main", "sub")
        }
        self.project(goals, targets)
        result = dict(
            premises=["sub"],
            condition_key=condition_key(targets, "main", ["sub"]),
            proof="private-proof-body",
        )
        self.db.execute(
            """INSERT INTO jobs(agent,goal,workspace,instruction,state,result,updated)
                           VALUES('worker-1','main','code','','applying',?,'now')""",
            (json.dumps(result),),
        )
        self.db.commit()
        for state in ("applying", "delivered"):
            self.db.execute("UPDATE jobs SET state=?", (state,))
            self.db.commit()
            data = self.read()
            self.assertEqual(data["jobs"][0]["premises"], ["sub"])
            self.assertEqual(data["goals"]["main"]["proof_status"], "conditional")
            self.assertNotIn("private-proof-body", json.dumps(data))
            self.assertNotIn(result["condition_key"], json.dumps(data))
        goals["main"]["children"] = []
        self.project(goals, targets)
        self.assertEqual(self.read()["jobs"][0]["premises"], [])
        self.assertEqual(self.read()["goals"]["main"]["proof_status"], "pending")
        goals["main"]["children"] = ["sub"]
        targets["sub"]["header"] = "theorem sub : False := by"
        self.project(goals, targets)
        self.assertEqual(self.read()["jobs"][0]["premises"], [])
        self.assertEqual(self.read()["goals"]["main"]["proof_status"], "pending")
        self.db.execute("UPDATE jobs SET state='rejected'")
        self.db.commit()
        self.assertNotIn("premises", self.read()["jobs"][0])

    def test_template_origin_and_sanitized_declarations(self):
        source = "/secret/path/Article.tex 第 30–45、47 行"
        goals = dict(
            main=dict(statement="定理一", source=source, via="合成前提", children=["sub"]),
            sub=dict(statement="前提"),
        )
        aux = dict(file="Demo/Aux.lean", decl="Demo.aux", header="def Demo.aux : Nat :=")
        target = dict(
            workspace="code",
            decl="Demo.main",
            file="Demo/Main.lean",
            modules=[aux],
            header="import Demo.Aux\n\ntheorem Demo.main\n  (n : Nat) : Claim n := by\n secret",
        )
        project = self.project(goals, dict(main=target), input="case", fixed=["main"])
        src = project / "code/Demo"
        src.mkdir(parents=True)
        (src / "Main.lean").write_text("secret")
        (src / "Aux.lean").symlink_to(src / "Main.lean")
        self.event(
            "commission",
            "owner",
            scope=dict(
                root="main",
                owner="owner",
                instruction="先验证前提",
                assumptions="使用原设定",
                items=[dict(goal="main", statement="定理一", source=source)],
            ),
        )
        self.event(
            "assigned",
            "worker-1",
            goal="main",
            workspace="code",
            job=1,
            instruction="检查候选。" * 65 + "secret",
        )
        data = self.read()
        self.assertEqual(
            data["input"],
            dict(
                kind="case",
                file="Article.tex",
                explicit=False,
                text="定理一",
                source="Article.tex 第 30–45、47 行",
            ),
        )
        self.assertEqual(data["scope"]["event_id"], 1)
        self.assertEqual(data["events"][0]["data"]["instruction"], "先验证前提")
        self.assertEqual(data["scope"]["items"][0]["source"], data["input"]["source"])
        self.assertEqual(len(data["events"][1]["data"]["instruction"]), 280)
        item = data["goals"]["main"]
        self.assertEqual(item["via"], "合成前提")
        self.assertEqual(item["header"], "theorem Demo.main\n  (n : Nat) : Claim n")
        self.assertEqual(item["declared_event"], 0)
        self.assertEqual(item["path"], "code/Demo/Main.lean")
        self.assertEqual(item["modules"][0]["header"], "def Demo.aux : Nat")
        self.assertIsNone(item["modules"][0]["path"])
        self.assertNotIn("secret", json.dumps(data))

    def test_user_selection_and_refutation_timeline(self):
        goals = {
            "main": dict(statement="Root", children=["a", "a-refutation"]),
            "a": dict(statement="原始条目"),
            "a-refutation": dict(statement="否定"),
        }
        targets = {
            "a": dict(decl="A", header="theorem A : Claim := by"),
            "a-refutation": dict(decl="B", header="theorem B : ¬ Claim := by", refutes="a"),
        }
        self.project(goals, targets, input="paper", request="请处理第七行。")
        self.db.execute("UPDATE run SET source='/secret/selected.tex'")
        self.event(
            "commission",
            "owner",
            scope=dict(
                root="main",
                instruction="token=secret",
                items=[dict(goal="a", statement="核验第七行", start=7, end=8)],
            ),
        )
        self.event("split", "director", goal="main", text="原要求")
        self.event("declare", "director", goal="a")
        self.event("tool_call", "director", task="a", tool="task.refute", outcome="success")
        data = self.read()
        self.assertEqual(data["input"]["text"], "请处理第七行。")
        self.assertTrue(data["input"]["explicit"])
        self.assertEqual(data["input"]["file"], "selected.tex")
        self.assertEqual(data["scope"]["items"][0]["start"], 7)
        self.assertNotIn("secret", json.dumps(data))
        self.assertEqual(data["goals"]["a"]["declared_event"], 3)
        self.assertEqual(data["goals"]["a-refutation"]["declared_event"], 4)
        self.assertEqual(data["events"][1]["data"]["children"], ["a"])
        self.assertTrue(data["events"][1]["data"]["children_inferred"])
        self.event("split", "director", goal="main")
        self.assertNotIn("children", self.read()["events"][1]["data"])
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 2):
            self.assertEqual(self.read()["scope"]["event_id"], 1)

    def test_event_pages_preserve_ids_declarations_and_redaction_on_append(self):
        self.event("start")
        self.event("declare", "manager", goal="a", secret="sensitive")
        self.event("route", "manager", goal="a", declared=["b"])
        self.event("task_ready", goal="a")
        self.event("model_request", "worker-1", goal="a")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 2):
            tail = self.read()["events"]
            self.event("state", state="paused")
            page = earlier_events(self.home, self.run_id, tail[0]["id"])
            first = earlier_events(self.home, self.run_id, page["events"][0]["id"])
        self.assertEqual([e["id"] for e in first["events"] + page["events"] + tail], [1, 2, 3, 4, 5])
        self.assertEqual(page["declarations"], {"a": 2, "b": 3})
        self.assertNotIn("sensitive", str(page))

    def test_recovered_declaration_is_visible_as_preexisting(self):
        self.project(
            dict(main=dict(statement="已核验目标", proof="code#main")),
            dict(
                main=dict(
                    workspace="code",
                    file="Main.lean",
                    decl="Demo.main",
                    header="theorem Demo.main : True := by",
                )
            ),
            fixed=[],
        )
        self.event(
            "declare",
            "system:recovery",
            goal="main",
            workspace="code",
            file="Main.lean",
            decl="Demo.main",
            recovered=True,
        )
        data = self.read()
        self.assertEqual(data["goals"]["main"]["declared_event"], 0)
        self.assertEqual(data["events"][0]["kind"], "declare")

    def test_grouped_preparation_survives_clipping_without_exposing_private_fields(self):
        for goal in ("a", "b"):
            self.event("assigned", "prover:" + goal, task_id="prove:" + goal, goal=goal)
            self.event(
                "task_preparing",
                "prover:" + goal,
                role="prover",
                goal=goal,
                task_id="prove:" + goal,
                group="a",
                prompt="sensitive",
            )
        self.event("background_built", goal="a")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            view = self.read()
        preparing = [e["data"] for e in view["task_prefix"] if e["kind"] == "task_preparing"]
        self.assertEqual([(d["goal"], d["group"]) for d in preparing], [("a", "a"), ("b", "a")])
        self.assertNotIn("sensitive", str(view))

    def test_model_recovery_public_labels_survive_clipping_without_private_diagnostics(self):
        fields = dict(
            role="prover",
            goal="a",
            task_id="prove:a",
            category="invalid_output",
            diagnostic="private",
            correction="private",
            prompt="private",
        )
        self.event("assigned", "prover:a", **fields)
        self.event("model_retry", "prover:a", **fields, repair="rebuild")
        self.event("task_queued", "prover:a", **fields)
        self.event("model_request", "prover:a", **fields)
        self.event("model_result", "prover:a", **fields, success=False)
        self.event("task_deferred", "prover:a", **fields)
        self.event("model_recovery", "prover:a", **fields, stage="split", goals=["a", "b"])
        self.event("checkpoint")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            events = self.read()["task_prefix"]
        self.assertEqual(events[1]["data"]["repair"], "rebuild")
        self.assertEqual(events[-1]["data"]["stage"], "split")
        self.assertEqual(events[-1]["data"]["goals"], ["a", "b"])
        self.assertNotIn("private", str(events))

    def test_reference_receipts_omit_raw_queries_and_download_details(self):
        private = dict(query="private", text="private", detail="private", url="private", goal="a")
        self.event("reference_requested", "manager:a", **private)
        self.event(
            "reference_result",
            "manager:a",
            **private,
            status="ready",
            existing=True,
            title="Public article",
            duration_ms=234,
            reason="private",
        )
        self.event(
            "reference_result",
            "manager:a",
            **private,
            status="unavailable",
            title="private",
            reason="Network error /private/file.pdf",
        )
        self.event("doctor_decision", "doctor:a", goal="a", decision="acquire", detail="private")
        request, hit, miss, advice = self.read()["events"]
        self.assertEqual(request["data"], {"goal": "a"})
        self.assertEqual(hit["data"]["detail"], "Public article")
        self.assertTrue(hit["data"]["existing"])
        self.assertEqual(hit["data"]["duration_ms"], 234)
        self.assertIn("Network error", miss["data"]["detail"])
        self.assertEqual(advice["data"]["decision"], "acquire")
        self.assertNotIn("private", str([request, hit, miss, advice]))

    def test_doctor_receipts_keep_decision_and_drop_private_evidence_on_clipped_views(self):
        props = dict(role="doctor", task_id="diagnose:b", goal="b", fingerprint="private")
        self.event(
            "doctor_requested",
            "doctor:b",
            **props,
            location=dict(decl="Main.seed", source_line=13, source_column=702, excerpt="private"),
        )
        self.event("task_queued", "doctor:b", **props)
        self.event("model_request", "doctor:b", **props, prompt="private")
        self.event("model_result", "doctor:b", **props, success=True)
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            self.event("doctor_decision", "doctor:b", **props, decision="defer", detail="先解决依赖")
            view = self.read()
            self.assertEqual(
                [e["kind"] for e in view["task_prefix"]],
                ["doctor_requested", "task_queued", "model_request", "model_result"],
            )
            self.assertEqual(view["task_prefix"][0]["data"]["detail"], "Main.seed · 13:702")
            self.assertEqual(view["events"][0]["data"]["decision"], "defer")
            self.assertNotIn("private", str(view))
            self.event("task_finished", "doctor:b", **props)
            self.assertFalse(self.read()["task_prefix"])

    def test_dispatch_hold_survives_a_clipped_window_until_preparation_or_restart(self):
        worker = dict(goal="b", task_id="prove:b", job=4)
        hold = dict(**worker, owner="a", pending_job=3, conflict="import", resource="Main.Shared")
        self.event("dispatch_wait", "system:scheduler", goal="b", owner="a", pending_job=3)
        self.event("assigned", "prover:b", **worker)
        self.event("dispatch_wait", "system:scheduler", **hold, status="waiting", prompt="private")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            self.event("dispatch_wait", "system:scheduler", **hold, status="released", duration_ms=460000)
            view = self.read()
            self.assertEqual([e["kind"] for e in view["task_prefix"]], ["assigned", "dispatch_wait"])
            self.assertEqual(view["task_prefix"][-1]["data"], dict(hold, status="waiting"))
            self.assertEqual(view["events"][0]["data"], dict(hold, status="released", duration_ms=460000))
            self.event("dispatch_wait", "system:scheduler", **hold, status="waiting")
            self.event("start")
            self.event("state", state="running")
            self.assertEqual([e["kind"] for e in self.read()["task_prefix"]], ["assigned"])
            self.event("dispatch_wait", "system:scheduler", **hold, status="waiting")
            self.event("task_preparing", "prover:b", **worker)
            self.event("checkpoint")
            self.assertEqual([e["kind"] for e in self.read()["task_prefix"]], ["assigned", "task_preparing"])

    def test_alternative_is_not_an_unfinished_planning_or_proof_job(self):
        self.event("assigned", "prover:b", goal="b", job=4, task_id="prove:b")
        key = "alternative:b"
        self.event("task_queued", "manager:b", task_id=key, goal="b", task="plan")
        self.event("model_request", "manager:b", task_id=key, task="plan", alternative_job=4)
        self.event("model_result", "manager:b", task_id=key, success=True)
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            prefix = self.read()["task_prefix"]
            self.assertEqual([e["kind"] for e in prefix], ["assigned", "model_request"])
            self.assertEqual(prefix[1]["data"]["alternative_job"], 4)
            self.event("alternative_ready", "manager:b", goal="b", job=4, task_id=key)
            self.event(
                "delivered",
                "prover:b",
                goal="b",
                job=4,
                task_id="prove:b",
                proposed_by="manager:b",
                proof="private",
            )
            data = self.read()
            self.assertEqual([e["kind"] for e in data["task_prefix"]], ["assigned"])
            self.assertEqual(data["events"][-1]["data"]["proposed_by"], "manager:b")
            self.assertNotIn("private", str(data))
            self.event("task_queued", "manager:c", task_id="alternative:c", goal="c")
            self.event("alternative_skipped", "manager:c", task_id="alternative:c", job=5, goal="c")
            self.event("accepted", "prover:b", job=4, task_id="prove:b", goal="b")
            self.assertTrue(all(e["agent"] == "prover:b" for e in self.read()["task_prefix"]))

    def test_truncated_queue_retains_only_unfinished_tasks(self):
        self.event("task_ready", "director:a", task_id="plan:a", text="/secret/a")
        self.event("task_ready", "director:b", task_id="plan:b")
        self.event("task_finished", "director:b", task_id="plan:b")
        self.event("assigned", "prover:b", task_id="prove:b", goal="b")
        self.event("task_queued", "prover:b", task_id="prove:b", goal="b")
        self.event("model_request", "prover:b", task_id="prove:b", task="b")
        self.event("model_result", "prover:b", task_id="prove:b")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            view = self.read()
        self.assertEqual([e["id"] for e in view["task_prefix"]], [1, 4, 5, 6])
        self.assertEqual([e["id"] for e in view["events"]], [7])
        self.assertNotIn("/secret/", str(view))

    def test_clipped_history_recovers_first_start_across_resumes(self):
        for state in ("running", "paused", "running", "completed"):
            self.event("state", state=state)
        stamp = "2026-02-01T12:39:12+00:00"
        for i, second in enumerate((12, 17, 40, 44), 1):
            self.db.execute("UPDATE events SET time=? WHERE id=?", (f"2026-02-01T12:39:{second}+00:00", i))
        self.db.commit()
        expected = dict(ms=9000, since=None)
        self.assertEqual(self.read()["run_clock"], expected)
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 2):
            data = self.read()
            self.assertEqual(data["started_at"], stamp)
            self.assertEqual(data["run_clock"], expected)
            self.db.execute("DELETE FROM events WHERE id=2")
            self.db.commit()
            self.assertIsNone(self.read()["run_clock"])

    def test_active_clock_uses_boundaries_outside_the_live_window(self):
        for second, state in ((0, "running"), (5, "blocked"), (30, "running")):
            self.event("state", state=state)
            self.db.execute(
                "UPDATE events SET time=? WHERE id=(SELECT max(id) FROM events)",
                (f"2026-02-01T12:39:{second:02d}Z",),
            )
        self.event("task_ready")
        self.db.execute("UPDATE run SET state='running'")
        self.db.commit()
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            with patch("tenon_runtime.monitor_data._alive", return_value=True):
                self.assertEqual(
                    self.read()["run_clock"], dict(ms=5000, since="2026-02-01T12:39:30.000+00:00")
                )
            # A dead supervisor has no reliable timestamp for the final stop.
            self.assertIsNone(self.read()["run_clock"])

    def test_complete_history_receives_a_stable_tail_with_full_metadata(self):
        self.event("task_ready", "manager:a", task_id="plan:a")
        self.event("declare", "manager:a", goal="a")
        for i in range(4):
            self.event("tool_call", "worker-1", tool="lean.search", task="b")
        with (
            patch("tenon_runtime.monitor_data.EVENT_LIMIT", 4),
            patch("tenon_runtime.monitor_data.RECENT_EVENTS", 2),
        ):
            full = self.read()
            self.assertTrue(full["task_prefix"])
            for cursor in (0, 3, 7):
                self.assertEqual(snapshot(self.home, self.run_id, after=cursor), full)
            with patch("tenon_runtime.monitor_data._task_prefix", side_effect=AssertionError):
                for cursor in (4, 5, 6):
                    delta = snapshot(self.home, self.run_id, after=cursor)
                    self.assertEqual(delta, dict(full, events=full["events"][-2:], task_prefix=[]))
            self.db.execute("DELETE FROM events WHERE id=2")
            self.db.commit()
            self.assertEqual(snapshot(self.home, self.run_id, after=5), self.read())

    def test_snapshot_releases_reader_before_history_replay_without_mixing_commits(self):
        from tenon_runtime import monitor_data

        self.db.execute("PRAGMA busy_timeout=0")
        self.db.execute("INSERT INTO messages VALUES(1,'now','original',NULL)")
        self.event("assigned", "prover:a", task_id="prove:a", goal="a")
        self.event("task_queued", "prover:a", task_id="prove:a", goal="a")
        self.event("model_request", "prover:a", task_id="prove:a", goal="a")
        replay = monitor_data._task_prefix

        def publish(history):
            # Another process must be able to commit here, even in DELETE mode.
            self.db.execute("UPDATE messages SET reply='new'")
            self.db.execute("UPDATE run SET state='stopped'")
            self.event("task_finished", "prover:a", task_id="prove:a", goal="a")
            return replay(history)

        with (
            patch.object(monitor_data, "EVENT_LIMIT", 1),
            patch.object(monitor_data, "_task_prefix", side_effect=publish),
        ):
            first = snapshot(self.home, self.run_id, interactive=True)
        self.assertEqual((first["event_count"], first["state"]), (3, "paused"))
        self.assertEqual([r["kind"] for r in first["task_prefix"]], ["assigned", "task_queued"])
        self.assertFalse(first["messages"][0]["reply"])
        second = snapshot(self.home, self.run_id, interactive=True)
        self.assertEqual((second["event_count"], second["state"]), (4, "stopped"))
        self.assertEqual(second["messages"][0]["reply"], "new")

    def test_truncated_window_keeps_preparing_separate_from_model_queue(self):
        self.event("task_ready", "manager:a", task_id="plan:a", goal="a")
        self.event("task_preparing", "manager:a", task_id="plan:a", goal="a")
        self.event("assigned", "prover:b", task_id="prove:b", goal="b")
        self.event("task_preparing", "prover:b", task_id="prove:b", goal="b")
        self.event("task_queued", "prover:b", task_id="prove:b", goal="b")
        self.event("manager_state", "manager:a", goal="a", status="planning")
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            view = self.read()
        self.assertEqual([e["id"] for e in view["task_prefix"]], [1, 2, 3, 5])

    def test_manager_history_declarations_and_clipped_open_issues(self):
        first = dict(
            version=1,
            via="拆分为两项",
            steps=["检查边界"],
            children=["old", "aux"],
            reason="无法推广到 /secret/path",
        )
        self.project(
            dict(
                main=dict(routes=[first], children=["aux"], steps=["展开定义"], via="直接代入"),
                old=dict(statement="旧路线"),
                aux=dict(kind="definition", statement="边界定义"),
                unrelated=dict(statement="不属于此范围"),
            ),
            dict(
                aux=dict(
                    workspace="main", decl="Demo.val", file="Demo.lean", header="def Demo.val : Nat := by"
                )
            ),
            fixed=[],
        )
        self.event("manager_state", "manager:main", goal="main", status="planning", level=0, version=1)
        self.event(
            "route",
            "manager:main",
            goal="main",
            version=1,
            via="拆分为两项",
            steps=["检查边界"],
            children=["old", "aux"],
            declared=["aux"],
            children_info=[
                dict(
                    id="aux",
                    statement="边界定义",
                    kind="definition",
                    source="/secret/map/H.tex",
                    target={"header": "secret code"},
                )
            ],
        )
        self.event("manager_state", "manager:aux", goal="aux", status="waiting", level=1, parent="main")
        self.event("issue_opened", "manager:main", goal="main", source="old", detail="存在反例")
        self.event("issue_opened", "manager:main", goal="main", source="aux", detail="缺乏定义")
        self.event("issue_resolved", "manager:main", goal="main", source="aux")
        self.event("manager_state", "manager:main", goal="main", status="revising", level=0, version=1)
        self.event(
            "route",
            "manager:main",
            goal="main",
            version=2,
            via="直接代入",
            steps=["展开定义"],
            children=["aux"],
            previous=["old", "aux"],
            removed=["old"],
            affected=["other"],
        )
        data = self.read()
        self.assertEqual(set(data["goals"]), {"main", "old", "aux"})
        self.assertEqual(data["goals"]["aux"]["declared_event"], 2)
        self.assertEqual(data["goals"]["aux"]["header"], "def Demo.val : Nat")
        self.assertEqual(data["goals"]["main"]["routes"][0]["steps"], ["检查边界"])
        self.assertEqual(data["events"][1]["data"]["children_info"][0]["kind"], "definition")
        self.assertEqual(data["events"][2]["data"]["level"], 1)
        self.assertEqual(data["events"][2]["data"]["parent"], "main")
        for field, values in (("affected", ["other"]), ("removed", ["old"]), ("steps", ["展开定义"])):
            self.assertEqual(data["events"][-1]["data"][field], values)
        self.assertNotIn("secret", str(data))
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 1):
            prefix = self.read()["task_prefix"]
        self.assertEqual([e["id"] for e in prefix], [3, 4, 7])
        self.assertEqual(prefix[1]["data"]["source"], "old")

    def test_bound_plan_interface_and_problem_without_source(self):
        project = self.project(dict(main=dict(proof="repo#external")), {}, input="plan")
        ws = project / "repo"
        (ws / ".tenon").mkdir(parents=True)
        (ws / ".tenon/nodes.json").write_text(
            json.dumps([dict(id="external", lean_decl_name="Demo.item", lean_file="Demo.lean")])
        )
        (ws / "Demo.lean").write_text("theorem Demo.item : Claim := by\n  secret")
        result = self.read()["goals"]["main"]
        self.assertEqual(result["header"], "theorem Demo.item : Claim")
        self.assertEqual(result["path"], "repo/Demo.lean")
        self.project(
            dict(main=dict(statement="目标")),
            {},
            input="problem",
            request="theorem Main.goal : Claim := by\n  secret",
        )
        data = self.read()
        self.assertIn("theorem Main.goal : Claim", data["input"]["text"])
        self.assertIsNone(data["input"]["file"])
        self.assertNotIn("secret", json.dumps(data))

    def test_only_project_environment_names_and_versions_are_visible(self):
        project = self.project(
            dict(main=dict(statement="目标")), {}, input="problem", environment="/secret/original"
        )
        meta = dict(plan="plan.json", workspaces=["my base", "dep", "../secret", "/secret/path"])
        (project / ".proof-project.json").write_text(json.dumps(meta))
        base, dep = project / "my base", project / "dep"
        base.mkdir()
        dep.mkdir()
        (base / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        manifest = dict(
            name="Base",
            packages=[
                dict(name="mathlib", url="https://secret.example"),
                dict(name="Aux", dir="/secret/aux"),
                dict(name="sk-secretkey"),
                dict(name="/secret/path"),
                None,
            ],
        )
        (base / "lake-manifest.json").write_text(json.dumps(manifest))
        (dep / "lean-toolchain").symlink_to(base / "lean-toolchain")
        (dep / "lake-manifest.json").symlink_to(base / "lake-manifest.json")
        data = self.read()
        self.assertEqual(
            data["environments"],
            [
                dict(name="my base", version="4.35.0", package="Base", dependencies=["mathlib", "Aux"]),
                dict(name="dep", version=None, package=None, dependencies=None),
            ],
        )
        self.assertNotIn("secret", json.dumps(data))
        (base / "lean-toolchain").write_text("token=secret")
        (base / "lake-manifest.json").write_text('{"packages": []}')
        data = self.read()
        self.assertIsNone(data["environments"][0]["version"])
        self.assertEqual(data["environments"][0]["dependencies"], [])
        self.assertNotIn("secret", json.dumps(data))

    def test_projection_is_read_only_and_excludes_private_fields(self):
        self.db.execute("INSERT INTO agents VALUES('owner','secret-uuid','idle',NULL,1,'now')")
        self.db.execute("""INSERT INTO jobs(id,agent,goal,workspace,instruction,state,result,detail,updated)
                         VALUES(1,'worker-1','sub','work','secret-prompt',
                         'accepted','secret-body','已交回','now')""")
        self.event("assigned", "worker-1", job=1, instruction="secret-prompt", goal="sub")
        self.event("reply", "director", text="已交接至 /secret/path")
        self.event("invalid_action", "owner", reason="token=secret-password")
        self.event(
            "tool_call",
            "worker-1",
            outcome="success",
            task="sub",
            tool="proof.submit",
            proof="secret",
            header="secret",
            token="secret",
        )
        self.event("model_result", "owner", text="诊断\n```lean\nsecret\n```", thread_id="secret")
        project = self.folder / "project"
        (project / "plan.json").write_text(
            json.dumps(
                dict(
                    goals={
                        "main": dict(statement="目标", children=["sub"]),
                        "sub": dict(statement="引理", kind="leaf", proof="work#sub"),
                        "outside": dict(statement="secret"),
                    }
                )
            )
        )
        (project / ".proof-project.json").write_text(
            json.dumps(
                dict(
                    targets=dict(
                        sub=dict(decl="Main.Sub", file="Main/Sub.lean", header="secret", check="secret")
                    )
                )
            )
        )
        (self.folder / "delivery.json").write_text(
            json.dumps(
                dict(
                    id=self.run_id,
                    state="paused",
                    counts={"proved": 1},
                    accepted=False,
                    all_answered=True,
                    items=[dict(goal="sub", status="proved", header="secret")],
                    scope={"instruction": "secret"},
                )
            )
        )

        def files():
            return {p: (p.stat().st_mtime_ns, p.read_bytes()) for p in self.folder.rglob("*") if p.is_file()}

        before = files()
        data = self.read()
        self.assertNotIn("secret", json.dumps([data, list_runs(self.home)]))
        self.assertEqual(files(), before)
        self.assertEqual(set(data["goals"]), {"main", "sub"})
        self.assertEqual(data["fixed"], ["sub"])
        self.assertEqual(data["event_count"], 5)
        self.assertEqual(data["goals"]["sub"]["file"], "Main/Sub.lean")
        self.assertEqual(data["goals"]["sub"]["proof"], "work#sub")
        self.assertEqual(data["jobs"][0]["detail"], "已交回")
        self.assertIn("已交接", data["events"][1]["data"]["text"])
        self.assertEqual(data["delivery"]["items"], [dict(goal="sub", status="proved")])

    def test_active_to_stale_with_no_lock_created(self):
        self.db.execute("UPDATE run SET state='running'")
        self.db.execute("INSERT INTO agents VALUES('director',NULL,'busy','sub',1,'now')")
        self.event("model_request", "director", task="sub", role="prover")
        lock = self.folder / "owner.lock"
        self.assertEqual(self.read()["state"], "interrupted")
        self.assertFalse(lock.exists())
        with os.fdopen(lease_fd(lock), "w"):
            data = self.read()
            self.assertEqual(data["state"], "running")
            self.assertEqual(data["agents"][0]["role"], "prover")
            self.assertIn("director", data["activity"])
            self.db.execute("UPDATE agents SET status='idle',task=NULL")
            self.db.execute("UPDATE run SET state='pausing',request='drain'")
            self.event("tenon", text="tenon verify ./work --brief")
            self.assertEqual(self.read()["activity"], "tenon verify ./work --brief")
            self.assertEqual(list_runs(self.home)[0]["state"], "pausing")
        self.assertEqual(list_runs(self.home)[0]["state"], "interrupted")
        self.assertFalse(self.read()["activity"])

    def test_legacy_events_and_bounded_history(self):
        self.db.execute("UPDATE run SET config='{}'")
        self.db.execute("INSERT INTO agents VALUES('worker-1',NULL,'idle',NULL,2,'now')")
        self.event("model_request", "worker-1", task="sub")
        self.event("chat_request", "director")
        self.event("model_request", "worker-1", task="sub")
        self.event("model_result", "worker-1", success=True, duration_ms=110)
        with patch("tenon_runtime.monitor_data.EVENT_LIMIT", 2):
            data = self.read()
        self.assertTrue(data["events_truncated"])
        self.assertEqual(data["event_count"], 4)
        self.assertEqual(data["fixed"], [])
        self.assertEqual([e["id"] for e in data["events"]], [3, 4])
        self.assertEqual(data["model_calls"], 2)
        self.assertEqual(data["agents"][0]["role"], "prover")
        self.assertEqual(data["goals"], {})
        self.assertIsNone(data["delivery"])

    def test_pending_decision_and_previous_pause_export(self):
        self.db.execute("UPDATE run SET state='waiting'")
        self.db.execute("INSERT INTO decisions VALUES(1,'now','继续原目标？','pending',NULL)")
        self.event("decision", "owner", number=1, question="继续原目标？")
        (self.folder / "delivery.json").write_text(
            json.dumps(dict(id=self.run_id, state="paused", counts={"pending": 2}, items=[]))
        )
        snapshot_data = self.read()
        self.assertEqual(snapshot_data["state"], "waiting")
        self.assertEqual(snapshot_data["decisions"][0]["question"], "继续原目标？")
        self.assertIsNone(snapshot_data["delivery"])
        with os.fdopen(lease_fd(self.folder / "owner.lock"), "w"):
            self.db.execute("UPDATE run SET state='running'")
            self.event("tool_started", "system:verifier", actor="system:verifier", tool="verify.run")
            current = self.read()
            self.assertIn("verify.run", current["activity"])
            self.assertIsNone(current["delivery"])

    def test_unavailable_journals_do_not_hide_other_runs(self):
        newer = self.make("20260101-123456-aaaaaaaaaa", "2026-02-02T10:00:00+00:00")
        broken = self.home / "runs" / "20260101-000000-ffffffffff"
        broken.mkdir()
        for invalid in (broken.name, None, ".", "..", "../" + self.run_id):
            with self.assertRaises(RunError):
                snapshot(self.home, invalid)
        path = broken / "runtime.sqlite3"
        self.assertFalse(path.exists())
        path.write_text("invalid")
        self.assertEqual([r["id"] for r in list_runs(self.home)], [newer.name, self.run_id])
        with self.assertRaises(RunError):
            snapshot(self.home, broken.name)
        path.unlink()
        path.symlink_to(self.folder / path.name)
        with self.assertRaises(RunError):
            snapshot(self.home, broken.name)
        other = self.home / "other.json"
        other.write_text(json.dumps(dict(goals=dict(main=dict(statement="secret")))))
        (self.folder / "project/plan.json").symlink_to(other)
        self.assertFalse(self.read()["goals"])
