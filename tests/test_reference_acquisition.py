"""Network waits must not own model slots, journal writes or proof evidence."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
import time
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon.plan import Plan
from tenon_runtime import pilot_web, reference_fetch, references
from tenon_runtime.acquisition import Acquisitions
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import BudgetExhausted, Journal

READY = dict(status="ready", title="An example", id="article")
PENDING = dict(status="queued", key="canonical")
FAILED = dict(status="unavailable", reason="offline")


class RetrievalTests(unittest.TestCase):
    def test_concurrent_requests_share_download_with_separate_receipts(self):
        db = Mock()
        service = Acquisitions(db)
        started, finish = Event(), Event()

        def fetch(*_):
            started.set()
            self.assertTrue(finish.wait(5))
            return READY

        with (
            patch.object(reference_fetch, "prepare", return_value=PENDING),
            patch.object(reference_fetch, "fetch", side_effect=fetch) as download,
            ThreadPoolExecutor(2) as pool,
        ):
            first = pool.submit(service.resolve, "A1", "manager:a", "a")
            self.assertTrue(started.wait(3))
            second = pool.submit(service.resolve, "A1 Theorem 2", "manager:b", "b")
            until = time.monotonic() + 3
            while service.waiting != 2 and time.monotonic() < until:
                time.sleep(0.005)
            finish.set()
            self.assertEqual(first.result(), READY)
            self.assertEqual(second.result(), dict(READY, shared=True))
        download.assert_called_once()
        self.assertEqual(service.waiting, 0)
        self.assertEqual(len([c for c in db.event.call_args_list if c.args[0] == "reference_result"]), 2)

    def test_transient_failure_does_not_starve_manual_upload_or_swallow_budget(self):
        service = Acquisitions(Mock())
        with (
            patch.object(reference_fetch, "prepare", side_effect=[PENDING] * 3 + [READY]),
            patch.object(reference_fetch, "fetch", side_effect=[BudgetExhausted("limit"), FAILED]) as fetch,
        ):
            with self.assertRaises(BudgetExhausted):
                service.resolve("a", "owner")
            self.assertEqual(service.resolve("a", "owner"), FAILED)
            self.assertTrue(service.resolve("a", "owner")["cached"])
            self.assertEqual(service.resolve("a", "owner"), READY)
            self.assertEqual(fetch.call_count, 2)


class PlanningTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Journal.new(Path(tmp.name).resolve())
        source = new_input(self.db.path / "input", "task", None, None, "leanprover/lean4:v4.35.0")
        self.p = ProofProject.prepare(source, self.db.project)
        self.db.init(
            self.p,
            source,
            dict(
                management="layered",
                owner="llm",
                strategy="auto",
                max_agents=1,
                max_turns=10,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.p.split("problem", "two", [dict(id=k, statement=k) for k in ("a", "b")])
        self.s = Supervisor(self.db)
        self.s.project = self.p

    def test_reopen_after_restart_requires_both_papers_and_preserves_manual_blocks(self):
        s = self.s
        with s._session("manager:b") as manager:
            manager.call("task.block", task="b", reason="manual")
        report = s._next()
        task = next(row for row in report["ready"] if row["id"] == "a")
        turns = [dict(action=dict(kind="reference.acquire", query=q), message="missing") for q in ("X", "Y")]
        turns.append(dict(action=dict(kind="blocked"), message="missing"))
        with (
            patch.object(s.agents, "turn", side_effect=turns),
            patch.object(reference_fetch, "prepare", return_value=FAILED),
        ):
            s._direct(report, [task], "a")
        restored = Supervisor(self.db)
        restored._open()
        self.assertEqual(restored._watches["a"]["watch"]["queries"], ["X", "Y"])
        for name in ("X", "Y"):
            references.dispatch(
                self.db.home,
                dict(
                    run=self.db.id,
                    action="upload",
                    file=dict(name=name + ".md", content="# " + name + "\n\nPaper " + name),
                ),
            )
            restored._retry_changed({})
            if name == "X":
                self.assertTrue(Plan.load(self.p.plan).items["a"].get("blocked"))
        plan = Plan.load(self.p.plan)
        self.assertFalse(plan.items["a"].get("blocked"))
        self.assertEqual(plan.items["b"]["blocked"], "manual")
        self.assertNotEqual(plan.states["a"], "done")
        restored._retry_changed({})
        self.assertEqual(len([e for e in self.db.events() if e["kind"] == "reference_reopened"]), 1)

    def test_manager_releases_writer_and_model_during_fetch(self):
        s = self.s
        report = s._next()
        task = next(row for row in report["ready"] if row["id"] == "a")

        def acquire(*_):
            self.assertIsNone(s.queue.writer)
            self.assertEqual(s.queue.active, 0)
            self.assertEqual(s.agents.snapshot()["running"], 0)
            return READY

        from tenon_runtime.state import Halt

        with (
            patch.object(
                s.agents,
                "turn",
                side_effect=[
                    dict(message="need paper", action=dict(kind="reference.acquire", query="Key")),
                    Halt("paused", "user pause after fetch"),
                ],
            ) as model,
            patch.object(reference_fetch, "prepare", return_value=PENDING),
            patch.object(reference_fetch, "fetch", side_effect=acquire),
        ):
            with self.assertRaisesRegex(Halt, "user pause after fetch"):
                s._direct(report, [task], "a")
            self.assertIn('"article"', model.call_args.args[2][0])

    def test_doctor_can_request_replanning_but_cannot_certify(self):
        s = self.s
        before = self.p.plan.read_bytes()
        with (
            patch.object(s.agents, "diagnose", return_value=dict(decision="acquire", message="A1")),
            patch.object(s.papers, "resolve", return_value=READY) as lookup,
            s._session("manager:a") as session,
        ):
            result = s._rescue(session, "a", dict(missing_references=["A1"]), "missing", forced=True)
            lookup.assert_called_once_with("A1", "doctor:a", "a")
            self.assertIn("article", result)
        self.assertEqual(before, self.p.plan.read_bytes())
        self.assertFalse(self.db.pending())

    def test_doctor_keeps_explicit_papers_separate_from_text_mentions(self):
        s = self.s
        context = dict(missing_papers=["X"], missing_references=["term"])
        with (
            patch.object(s.agents, "diagnose", return_value=dict(decision="acquire", message="Y")),
            patch.object(s.papers, "resolve", return_value=FAILED),
            s._session("manager:a") as session,
        ):
            self.assertTrue(s._rescue(session, "a", context, "missing", forced=True))
        restored = Supervisor(self.db)
        restored._open()
        self.assertEqual(restored._watches["a"]["watch"]["queries"], ["X", "Y"])
        for name in ("Paper", "X", "Y"):
            references.dispatch(
                self.db.home,
                dict(
                    run=self.db.id,
                    action="upload",
                    file=dict(name=name + ".md", content="# " + name + "\n\nterm X and Y"),
                ),
            )
            restored._retry_changed({})
            self.assertEqual(bool(Plan.load(self.p.plan).items["a"].get("blocked")), name != "Y")
        self.assertEqual(len([e for e in self.db.events() if e["kind"] == "doctor_reopened"]), 1)

    def test_isolated_web_turn_charges_exactly_once_and_keeps_planning_thread(self):
        s = self.s
        url = "https://arxiv.org/abs/2201.12345"

        s.agents.config["language"] = "en"

        def search(query, model, exe, turn, *, home, language):
            self.assertEqual(language, "en")
            client = SimpleNamespace(turn=Mock(return_value=("ephemeral", {})))
            turn(client, query, {})
            self.assertFalse(client.turn.call_args.kwargs.get("thread_id"))
            self.assertNotIn("private", query)
            return dict(results=[dict(url=url)])

        with patch.object(pilot_web, "search", side_effect=search):
            self.assertEqual(s.agents.search_paper("manager:a", "a", "A public title"), [url])
        self.assertEqual(self.db.info()["config"]["charged_turns"], 1)
        self.assertFalse(self.db.rows("SELECT thread_id FROM agents WHERE name='manager:a'")[0]["thread_id"])
        self.assertFalse(s.agents.active)

    def test_owner_does_not_retry_exhausted_search_as_invalid_action(self):
        s = self.s
        action = dict(message="need paper", action=dict(kind="reference.acquire", query="Key"))
        with (
            patch.object(s.agents, "turn", return_value=action) as model,
            patch.object(s.papers, "resolve", side_effect=BudgetExhausted("limit")),
        ):
            with self.assertRaises(BudgetExhausted):
                s._owner("intake")
        self.assertEqual(model.call_count, 1)
        self.assertFalse([e for e in self.db.events() if e["kind"] == "invalid_action"])
