"""Fault injection with isolated journals, simulated peers and request budgets."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import sqlite3
import sys
import tempfile
from threading import Barrier, Event
import time
import unittest
from unittest.mock import patch

from tenon_runtime.codex import Codex, CodexError, CodexTimeout
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Halt, Supervisor
from tenon_runtime.state import BudgetExhausted, Journal, JournalOpenError

if __package__:
    from .test_runtime_codex import _SERVER, SCHEMA
else:
    from test_runtime_codex import _SERVER, SCHEMA


class ModelResilienceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        folder = self.root = Path(tmp.name).resolve()
        (folder / "mode").write_text("")
        server = _SERVER.replace(
            'error={"code": -1, "message": "TEST_SECRET"}',
            'error={"code": -32600, "message": "no rollout found for thread id TEST_SECRET"}',
        )
        peer = folder / "peer"
        peer.write_text(f"#!{sys.executable}\n" + server)
        peer.chmod(0o700)
        db = self.db = Journal.new(folder)
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0", inventory=True)
        self.p = ProofProject.prepare(source, db.project)
        db.init(
            self.p,
            source,
            dict(
                management="layered",
                max_agents=2,
                max_turns=20,
                attempts=2,
                codex=str(peer),
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.runner = Supervisor(db)
        self.runner.project = self.p
        self.agents = self.runner.agents
        self.addCleanup(self.agents.close)

    def events(self, kind):
        return [event["data"] for event in self.db.events() if event["kind"] == kind]

    def wait_event(self, kind):
        until = time.monotonic() + 5
        while not self.events(kind):
            self.assertLess(time.monotonic(), until, kind)
            time.sleep(0.01)

    def ask(self, goal, text="hello"):
        return self.agents.turn("prover:" + goal, goal, (text, SCHEMA), proving=True)

    def test_bounded_transport_retries_reuse_one_thread_and_charge_every_attempt(self):
        with patch.object(self.agents, "_backoff") as delay, self.assertRaises(CodexError):
            self.ask("a", "crash")
        self.assertEqual([call.args[0] for call in delay.call_args_list], [1, 2, 4])
        self.assertEqual([v["retry"] for v in self.events("model_retry")], [1, 2, 3])
        self.assertEqual(len(self.events("model_request")), 4)
        self.assertEqual(len(self.events("model_result")), 4)
        self.assertEqual(len(self.events("thread_started")), 1)
        self.assertEqual(len(self.events("thread_resumed")), 3)
        self.assertEqual(self.ask("a"), {"reply": "hello"})

    def test_retry_honors_existing_budget(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.max_turns',1)")
        with (
            patch.object(self.agents, "RETRY_DELAYS", (0,)),
            patch.object(Codex, "turn", side_effect=CodexTimeout("timeout")),
            self.assertRaises(BudgetExhausted),
        ):
            self.ask("a")
        self.assertEqual(len(self.events("model_request")), 1)
        self.assertEqual(self.events("model_retry")[0]["category"], "timeout")

    def test_backoff_releases_slot_and_pause_is_prompt(self):
        self.agents.limit = 1
        with patch.object(self.agents, "RETRY_DELAYS", (60,)), ThreadPoolExecutor(2) as pool:
            stalled = pool.submit(self.ask, "a", "crash")
            try:
                self.wait_event("model_retry")
                self.assertEqual(pool.submit(self.ask, "b").result(timeout=5), {"reply": "hello"})
            finally:
                self.runner.control.signal.set()
            with self.assertRaises(Halt) as halted:
                stalled.result(timeout=2)
        self.assertEqual(halted.exception.state, "paused")
        self.assertEqual(len(self.events("model_request")), 2)

    def test_missing_thread_only_rebuilds_that_task_but_foreign_thread_is_never_replaced(self):
        self.ask("a")
        self.ask("b")
        first = self.agents.clients["prover:a"]._thread
        second = self.agents.clients["prover:b"]._thread
        self.agents.close()
        (self.root / first).rename(self.root / "Tremoved")
        self.assertEqual(self.ask("a"), {"reply": "hello"})
        self.assertEqual(self.events("model_retry")[0]["category"], "thread_missing")
        self.assertNotEqual(self.agents.clients["prover:a"]._thread, first)
        self.assertEqual(self.ask("b"), {"reply": "hello"})
        self.assertEqual(self.agents.clients["prover:b"]._thread, second)
        self.agents.close()
        (self.root / second).write_text("foreign")
        with self.assertRaisesRegex(CodexError, "another session"):
            self.ask("b")
        self.assertEqual([v["target"] for v in self.events("thread_reset")], ["prover:a"])
        self.assertNotIn("TEST_SECRET", str(self.db.events()))

    def test_shared_transient_failures_close_admission(self):
        barrier = Barrier(2)

        def offline(*args, **kwargs):
            barrier.wait(5)
            raise CodexError("disconnected", "api_connection")

        with patch.object(Codex, "turn", side_effect=offline), ThreadPoolExecutor(2) as pool:
            tasks = [pool.submit(self.ask, goal) for goal in "ab"]
            for task in tasks:
                with self.assertRaises(CodexError):
                    task.result(timeout=6)
        with self.assertRaises(CodexError):
            self.ask("c")
        self.assertTrue(self.events("model_service_paused")[0]["shared"])
        self.assertEqual(len(self.events("model_request")), 2)

    def test_wake_retries_inflight_streams_without_flagging_shared_outage(self):
        awake = Event()
        barrier = Barrier(2, action=awake.set)

        def request(*args, **kwargs):
            if not awake.is_set():
                barrier.wait(5)
                raise CodexError("broken stream", "transport")
            return None, {"reply": "ok"}

        with (
            patch("tenon_runtime.runtime._suspend_total", side_effect=lambda: 30 if awake.is_set() else 0),
            patch.object(Codex, "turn", side_effect=request),
            patch.object(self.agents, "_backoff"),
            ThreadPoolExecutor(2) as pool,
        ):
            responses = list(pool.map(self.ask, "ab"))
            self.assertEqual(responses, [{"reply": "ok"}] * 2)
            self.assertEqual(len(self.events("model_request")), 4)
            self.assertEqual(len(self.events("model_result")), 4)
            self.assertEqual([v["category"] for v in self.events("model_retry")], ["wake"] * 2)
            self.assertFalse(self.events("model_service_paused"))
            self.assertFalse(self.agents.incidents)
            self.assertFalse(self.agents.active)

    def test_wake_does_not_mask_an_outage_or_trigger_unbounded_retries(self):
        awake = Event()
        barrier = Barrier(2, action=awake.set)

        def offline(*args, **kwargs):
            barrier.wait(5)
            raise CodexError("offline", "api_connection")

        with (
            patch("tenon_runtime.runtime._suspend_total", side_effect=lambda: 30 if awake.is_set() else 0),
            patch.object(Codex, "turn", side_effect=offline),
            patch.object(self.agents, "RETRY_DELAYS", (0,)),
            patch.object(self.agents, "_backoff"),
            ThreadPoolExecutor(2) as pool,
        ):
            attempts = [pool.submit(self.ask, goal) for goal in "ab"]
            for call in attempts:
                with self.assertRaises(CodexError):
                    call.result(timeout=6)
        self.assertEqual(len(self.events("model_request")), 4)
        self.assertTrue(self.events("model_service_paused")[0]["shared"])

    def test_provider_spending_limit_is_not_transient(self):
        with (
            patch("tenon_runtime.runtime._suspend_total", side_effect=[0, 30]),
            self.assertRaisesRegex(CodexError, "usage_limit"),
        ):
            self.ask("a", 'fail "usageLimitExceeded"')
        with self.assertRaisesRegex(CodexError, "usage_limit"):
            self.ask("b")
        self.assertEqual(len(self.events("model_request")), 1)
        self.assertFalse(self.events("model_retry"))
        self.assertFalse(self.events("model_service_paused")[0]["shared"])

    def declare(self, keys):
        self.p.split("problem", "test", [dict(id=k, statement=k) for k in keys])
        for key in keys:
            self.p.declare(
                key,
                dict(
                    workspace="main",
                    file=f"Main/{key}.lean",
                    decl=f"Main.{key}",
                    header=f"import Init\ntheorem Main.{key} (n : Nat) : n = n := by",
                ),
            )
        return self.db.assign(
            [dict(agent="prover:" + k, goal=k, workspace="main", instruction=k) for k in keys]
        )

    def test_rebuilt_manager_gets_outline_and_latest_tool_result(self):
        self.runner.paper.write_text("sample")
        self.p.split("problem", "test", [dict(id="a", statement="a")])
        report = self.p.next(early=True)
        prompts = []

        def reply(prompt, schema, **kwargs):
            prompts.append(json.loads(prompt.splitlines()[-1]))
            if len(prompts) == 1:
                self.db.thread("manager:a", "old")
                return None, dict(message="read", action=dict(kind="read", start=1, end=1))
            if len(prompts) == 2:
                raise CodexError("gone", "thread_missing")
            return None, dict(message="end", action=dict(kind="reply"))

        with patch.object(Codex, "turn", side_effect=reply):
            self.runner._direct(report, report["ready"], "a")
        self.assertTrue(prompts[1]["manuscript"]["unchanged"])
        self.assertEqual(prompts[0]["manuscript"], prompts[2]["manuscript"])
        self.assertEqual(prompts[2]["feedback"]["result"]["excerpt"], [[1, "sample"]])
        self.assertEqual([e["target"] for e in self.events("thread_reset")], ["manager:a"])

    def test_rebuilt_prover_sees_draft_after_intervening_lookup(self):
        (job,) = self.declare("a")
        prompts = []

        def reply(prompt, schema, *, thread_id, **kwargs):
            prompts.append(json.loads(prompt.splitlines()[-1]))
            if len(prompts) == 1:
                self.db.thread("prover:a", "old", proof="a")
                proof = dict(kind="proof.edit", proof="saved draft")
            elif len(prompts) == 2:
                proof = dict(kind="lean.diagnostics")
            elif len(prompts) == 3:
                raise CodexError("gone", "thread_missing")
            else:
                self.assertIsNone(thread_id)
                proof = dict(kind="proof.submit")
            return None, dict(message="test", proof=proof)

        with patch.object(Codex, "turn", side_effect=reply):
            self.runner._propose(job)
        self.assertNotIn("proof", prompts[2]["context"]["draft"])
        self.assertEqual(prompts[3]["context"]["draft"]["proof"], "saved draft")
        self.assertEqual(self.db.pending()[0]["result"]["revision"], 1)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_isolated_failure_preserves_other_provers_and_their_handoffs(self):
        self.declare("abc")
        # Both peers wait for a's failure. Keep a third slot available even
        # when the supervisor refreshes the live limit from the journal.
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.max_agents',3)")
        self.agents.configure(3)
        started = Event()

        def respond(prompt, schema, *, cancel, **kwargs):
            key = json.loads(prompt.splitlines()[-1])["assignment"]
            if key == "a":
                self.assertTrue(started.wait(5))
                raise CodexError("one bad response", "invalid_request")
            started.set()
            self.wait_event("task_deferred")
            self.assertFalse(cancel.is_set())
            return None, dict(message="candidate", proof="rfl")

        with self.db.lock(), patch.object(Codex, "turn", side_effect=respond):
            self.db.start()
            self.runner.run()
        self.assertEqual(self.db.info()["state"], "failed")
        self.assertEqual(self.events("task_deferred")[0]["goal"], "a")
        self.assertCountEqual([v["goal"] for v in self.events("accepted")], ["b", "c"])
        self.assertEqual([j["goal"] for j in self.db.pending()], ["a"])
        self.assertEqual(len(self.events("model_request")), 3)

        with (
            self.db.lock(),
            patch.object(Codex, "turn", return_value=(None, dict(message="ok", proof="rfl"))),
        ):
            self.db.start()
            Supervisor(self.db).run()
        self.assertEqual(self.db.info()["state"], "completed", self.db.info()["detail"])
        self.assertCountEqual([v["goal"] for v in self.events("accepted")], ["a", "b", "c"])
        self.assertEqual(len(self.events("model_request")), 4)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_prover_session_io_defers_only_that_job_before_charging(self):
        first, _ = self.declare("ab")
        open_session = self.runner._session

        def unavailable(name, job=None):
            if name == "prover:a":
                raise JournalOpenError("begin", 3, sqlite3.OperationalError("disk I/O error"))
            return open_session(name, job)

        with (
            self.db.lock(),
            patch.object(Codex, "turn", return_value=(None, dict(message="candidate", proof="rfl"))) as model,
        ):
            self.db.start()
            with patch.object(self.runner, "_session", side_effect=unavailable):
                self.runner.run()
            self.assertEqual(self.db.info()["state"], "paused", self.db.info()["detail"])
            self.assertIn("SQLite", self.db.info()["detail"])
            self.assertEqual([e["category"] for e in self.events("task_deferred")], ["journal_io"])
            self.assertEqual([e["goal"] for e in self.events("accepted")], ["b"])
            self.assertEqual([j["id"] for j in self.db.pending()], [first["id"]])
            self.assertEqual(model.call_count, 1)
            self.db.start()
            Supervisor(self.db).run()
            self.assertEqual(self.db.info()["state"], "completed", self.db.info()["detail"])
            self.assertEqual(model.call_count, 2)
            self.assertEqual(len(self.events("model_request")), 2)
            self.assertEqual([e["goal"] for e in self.events("accepted")], ["b", "a"])

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_authentication_failure_stops_new_calls_but_keeps_admitted_reply(self):
        self.declare("abc")
        barrier = Barrier(2)

        def respond(prompt, schema, *, cancel, **kwargs):
            if barrier.wait(10) == 0:
                raise CodexError("access denied", "authentication")
            self.wait_event("model_service_paused")
            self.assertFalse(cancel.cancel_workers.wait(0.1))
            return None, dict(message="candidate", proof="rfl")

        with self.db.lock(), patch.object(Codex, "turn", side_effect=respond):
            self.db.start()
            self.runner.run()
        self.assertEqual(self.db.info()["state"], "failed")
        self.assertIn("authentication", self.db.info()["detail"])
        self.assertFalse(self.events("model_retry"))
        self.assertEqual(len(self.events("model_request")), 2)
        self.assertEqual(len(self.events("delivered")), 1)
