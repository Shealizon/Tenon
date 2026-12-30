"""Pilot draft revisions, immutable documents and single-commit intake."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from tests.local_workers import spawn

from tenon_runtime import pilot, pilot_drafts as drafts
from tenon_runtime.codex import Codex
from tenon_runtime.state import RunError


class DraftTests(unittest.TestCase):
    def defer_start(self):
        """Keep the same descriptor and immutable request across the simulated handoff."""
        self.work = []

        def hold(entry, payload, *, pass_fds, key_home=None):
            (fd,) = pass_fds
            self.assertEqual(fd, payload["fd"])
            request = json.loads(json.dumps(payload))
            request["fd"] = os.dup(fd)
            self.work.append(lambda: entry(request))

        worker = patch("tenon_runtime.commission.background.spawn", side_effect=hold)
        self.addCleanup(worker.stop)
        worker.start()

    def test_confirmation_publishes_the_input_before_launch(self):
        from tenon_runtime import project_actions, monitor_data, commission

        file = dict(name="original.tex", content="题面")
        self.action.update(max_agents=8, lean_slots=3)
        card = self.propose(files=[file])
        request = dict(action="confirm_draft", thread=self.thread, start=True, proposal=card["proposal"])
        self.defer_start()
        result = pilot.dispatch(self.home, request, language="en")
        key = result["id"]
        self.assertTrue(result["preparing"])
        self.assertEqual(pilot.dispatch(self.home, request), dict(id=key, applied=True))
        self.assertEqual(len(self.work), 1)
        first = monitor_data.snapshot(self.home, key, interactive=True)
        self.assertEqual((first["max_agents"], first["lean_slots"]), (8, 3))
        self.assertEqual(first["state"], "preparing")
        self.assertEqual(first["actions"], ["stop"])
        self.assertFalse(first["budget_editable"])
        self.assertEqual(commission.template(self.home, key)["files"], [file])
        self.assertEqual(
            pilot.dispatch(self.home, dict(action="read", run=key, thread=self.thread))["thread"]["id"],
            self.thread,
        )
        from tenon_runtime import budget, state

        stage = state.Journal.select(self.home, key)
        self.assertEqual(stage.info()["config"]["language"], "en")
        with self.assertRaises(RunError):
            budget.update(stage, {"min_remaining_percent": 50})
        with stage.connect(write=True) as db, self.assertRaises(RunError):
            state.set_mode(db, db.execute("SELECT * FROM run").fetchone(), "fast", channel="cli")
        (stage.path / ".submitted" / file["name"]).write_text("unexpected edit")
        with patch.object(project_actions, "_execute_action") as resume:
            self.work.pop()()
            resume.assert_called_once()
        ready = monitor_data.snapshot(self.home, key, interactive=True)
        self.assertEqual((ready["max_agents"], ready["lean_slots"]), (8, 3))
        self.assertEqual(commission.template(self.home, key)["lean_slots"], 3)
        self.assertEqual(ready["state"], "paused")
        self.assertEqual(ready["events"][0], first["events"][0])
        self.assertEqual([e["kind"] for e in ready["events"]], ["setup", "setup", "setup", "prepared"])
        self.assertEqual(commission.template(self.home, key)["files"], [file])
        with self.assertRaises(RunError):
            stage.control("stop", expected_state="preparing")
        self.assertEqual(stage.info()["state"], "paused")
        self.assertEqual(stage.info()["config"]["language"], "en")

    def test_aborted_handoff_releases_lock_and_keeps_the_original(self):
        from tenon_runtime import monitor_data, commission
        from tenon_runtime.state import Journal

        data = dict(problem="原题", system_env="basic", request_id="request_123456789")
        with patch("tenon_runtime.commission.background.spawn", side_effect=OSError):
            key = commission.create(self.home, data, start=True)["id"]
        self.assertFalse(Journal.select(self.home, key).owned())
        self.assertEqual(monitor_data.snapshot(self.home, key)["state"], "setup_failed")
        self.assertEqual(commission.template(self.home, key)["problem"], "原题")
        with patch("tenon_runtime.commission.background.spawn") as launch:
            self.assertEqual(commission.create(self.home, data, start=True)["id"], key)
            launch.assert_not_called()

    def test_cancellation_or_failed_preflight_never_launches(self):
        from tenon_runtime import project_actions, monitor_data, commission
        from tenon_runtime.state import Journal

        file = dict(name="original.tex", content="题面")
        data = dict(problem="试验", system_env="basic", files=[file])
        with patch.object(project_actions, "_execute_action") as resume:
            self.defer_start()
            for cancel in (False, True):
                key = commission.create(self.home, data, start=True)["id"]
                if cancel:
                    Journal.select(self.home, key).control("stop")
                with patch.object(commission, "start", side_effect=RunError("导入失败")):
                    self.work.pop()()
                snap = monitor_data.snapshot(self.home, key, interactive=True)
                self.assertEqual(snap["state"], "stopped" if cancel else "setup_failed")
                self.assertNotIn("resume", snap["actions"])
                self.assertEqual(commission.template(self.home, key)["files"], [file])
            resume.assert_not_called()

    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.home = Path(root.name).resolve()
        self.action = dict(
            kind="create",
            title="级数",
            value="按原文证明有限等比级数",
            mode="economy",
            max_agents=4,
            environment="basic",
            strategy="auto",
            models=[],
            attachments=None,
        )
        self.thread = ""

    def ask(self, command, **args):
        return pilot.dispatch(self.home, dict(action=command, thread=self.thread, **args))

    def propose(self, **args):
        with (
            patch.object(pilot, "spawn", spawn),
            patch("tenon_runtime.startup.codex_path", return_value="/mock/codex"),
            patch("tenon_runtime.budget._query_quota", return_value=([{"remaining": 90}], None)),
            patch.object(Codex, "turn", return_value=("session", dict(message="已拟好", action=self.action))),
        ):
            view = self.ask("send", message="请生成委托", **args)
            self.thread = view["thread"]["id"]
            for _ in range(200):
                view = self.ask("read")
                if view["status"] == "idle":
                    return view["messages"][-1]["card"]
                self.assertFalse(view["error"], view["error"])
                time.sleep(0.02)
            self.fail("draft not committed")

    def test_versions_duplicate_names_recovery_and_only_one_run(self):
        first = dict(name="target.tex", content="original")
        self.action.update(attachments=[first["name"]])
        a = self.propose(files=[first])
        self.action.update(title="新标题", attachments=None)
        b = self.propose(files=[dict(name="target.tex", content="new")])
        self.assertEqual(self.ask("get_draft", proposal=b["proposal"])["files"], [first])
        with self.assertRaises(RunError):
            self.ask("confirm_draft", proposal=a["proposal"])
        self.ask("undo_draft", proposal=b["proposal"])
        c = self.ask("read")["messages"][-1]["card"]
        self.assertEqual(c["revision"], 3)
        self.assertEqual(c["params"]["title"], "级数")
        key = c["params"]["files"][0]["key"]
        self.assertEqual(self.ask("preview_file", key=key), first)
        other = pilot.dispatch(
            self.home, dict(action="fork", thread=self.thread, at=self.ask("read")["messages"][1]["id"])
        )
        self.assertFalse(other["messages"][1].get("card"))
        created = self.ask("confirm_draft", proposal=c["proposal"])
        retry = self.ask("confirm_draft", proposal=c["proposal"])
        self.assertEqual(retry, {"id": created["id"], "applied": True})
        self.assertEqual(self.ask("read", confirmation=c["proposal"])["confirmed"], created["id"])
        self.assertEqual(self.ask("read", run=created["id"])["thread"]["id"], self.thread)
        self.assertEqual(len(list((self.home / "runs").glob("*/runtime.sqlite3"))), 1)
        with self.assertRaises(RunError):
            self.ask("confirm_draft", proposal="bogus")

    def test_manual_only_file_and_extra_attachments(self):
        c = self.propose()
        params = self.ask("get_draft", proposal=c["proposal"])
        params.update(problem="", files=[dict(name="file.tex", content="全新附件")])
        self.ask("update_draft", proposal=c["proposal"], draft=params)
        revised = self.ask("read")["messages"][-1]["card"]
        self.assertEqual(self.ask("get_draft", proposal=revised["proposal"])["files"], params["files"])
        with self.assertRaises(RunError):
            self.ask("update_draft", proposal=revised["proposal"], draft=dict(params, files=[]))
        with patch("tenon_runtime.commission.create", side_effect=RunError("预检失败")):
            with self.assertRaisesRegex(RunError, "预检失败"):
                self.ask("confirm_draft", proposal=revised["proposal"])
        self.assertEqual(self.ask("read")["status"], "idle")

    def test_budget_revision_diff_and_changed_floor(self):
        self.action["budget"] = [
            {"field": "max_tokens", "value": 1000},
            {"field": "min_remaining_percent", "value": 30},
        ]
        self.propose()
        self.action["budget"] = [
            {"field": "max_tokens", "value": None},
            {"field": "min_remaining_percent", "value": None},
        ]
        b = self.propose()
        self.assertEqual(b["params"]["budget"]["min_remaining_percent"], 30)
        self.assertEqual(b["priorBudget"]["max_tokens"], 1000)
        with pilot._store(self.home) as db:
            db.execute("UPDATE preferences SET floor=32")
        with self.assertRaisesRegex(RunError, "下限已提高"):
            self.ask("confirm_draft", proposal=b["proposal"])
        with pilot._store(self.home) as db:
            db.execute("UPDATE preferences SET access='read'")
        with self.assertRaisesRegex(RunError, "只读"):
            self.ask("confirm_draft", proposal=b["proposal"])

    def test_default_environment_and_one_version_of_paper(self):
        docs = [dict(name="arXiv-2004.02763v1." + ext, content=ext) for ext in ("pdf.txt", "tex")]
        self.action.update(environment="keep")
        data = drafts.propose(self.home, "", self.action, {}, None, docs)["params"]
        self.assertEqual(data["system_env"], "mathlib")
        self.assertFalse(data["files"])
        self.action.update(attachments=[docs[1]["name"]])
        data = drafts.propose(self.home, "", self.action, {}, None, docs)["params"]
        self.assertEqual(data["files"], [drafts.reference(docs[1])])
        self.assertEqual(data["budget"], dict(max_turns=60))
        self.action.update(attachments=[], environment="local")
        with self.assertRaisesRegex(RunError, "本机 Lean"):
            drafts.propose(self.home, "", self.action, {}, None, docs)
        chosen = drafts.propose(self.home, "", self.action, {}, None, docs, local="/selected")["params"]
        self.assertFalse(chosen["files"])
        self.assertNotIn("/selected", json.dumps(drafts.describe(dict(params=chosen))))
        with self.assertRaises(RunError):
            drafts.propose(
                self.home, "", dict(self.action, environment="keep", attachments=["missing"]), {}, None, docs
            )

    def test_cost_range_from_local_completed_comparable_runs_only(self):
        from tenon_runtime import commission, monitor_data
        import sqlite3

        data = dict(mode="economy", max_agents=4, strategy="auto", problem="自然数加法", system_env="basic")
        self.assertEqual(drafts.estimate(self.home, data, []), {"count": 0})
        with patch("tenon_runtime.startup.codex_path", return_value="/mock/codex"):
            for i in range(4):
                run = commission.create(self.home, data)["id"]
                with monitor_data._read(self.home, run) as (folder, db, row):
                    cfg = json.loads(row["config"])
                cfg.update(meter=dict(tokens=10000 + i, incomplete=i == 3), charged_turns=40 + i)
                with sqlite3.connect(folder / "runtime.sqlite3") as db:
                    db.execute("UPDATE run SET state='completed',config=?", (json.dumps(cfg),))
                    for state, seconds in (
                        ("running", 0),
                        ("paused", 10),
                        ("running", 30),
                        ("completed", 40),
                    ):
                        db.execute(
                            "INSERT INTO events(kind,time,data) VALUES('state',?,?)",
                            (f"2026-01-01T10:00:{seconds:02d}+00:00", json.dumps(dict(state=state))),
                        )
        result = drafts.estimate(self.home, data, [])
        self.assertEqual(result["count"], 3)
        self.assertEqual(result["seconds"], [20, 20])
        self.assertEqual(result["tokens"], [10000, 10002])
        self.assertEqual(result["requests"], [40, 42])
        self.assertEqual(result["suggested"], 60)
        self.assertEqual(drafts.estimate(self.home, dict(data, system_env="mathlib"), [])["count"], 0)
        self.assertEqual(drafts.estimate(self.home, dict(data, mode="fast"), [])["count"], 0)
