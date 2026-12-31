"""Synthetic editor transports. No project, run or model."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Queue
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import Mock, patch

from tenon.hot import Server
from tenon_runtime import lean
from tenon_runtime.editor_wait import DiagnosticUnavailable, EditorRequests


class EditorOutages(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "lakefile.toml").write_text('name = "Mock"')
        self.gate = EditorRequests()
        self.clock = Mock(return_value=1000.0)
        for cm in [patch.object(lean, "requests", self.gate), patch.object(lean.host_resources, "ENABLED", False),
                   patch("tenon_runtime.editor_wait.monotonic", self.clock)]:
            cm.start()
            self.addCleanup(cm.stop)
        factory = patch.object(lean, "Server")
        self.factory = factory.start()
        self.addCleanup(factory.stop)
        self.server = self.factory.return_value
        self.server.proc.poll.return_value = None
        self.server.version = 1
        self.server.check.return_value = []
        self.server.at.return_value = None
        self.text = "theorem demo : True := by trivial"
        self.first = lean.LeanTools(timeout=1200)
        self.second = lean.LeanTools(timeout=1200)
        self.addCleanup(self.first.close)
        self.addCleanup(self.second.close)

    def query(self, tools=None, *, goals=False, base="a", extra="", current=None):
        tool = tools or self.first
        args = dict(line=1, column=4) if goals else {}
        method = tool.goals if goals else tool.check
        return method(self.root, "Draft.lean", self.text + extra, revision=(base, current or (lambda: base)), **args)

    def test_wait_for_diagnostics_timeout_covers_goals_without_new_server(self):
        self.server.check.side_effect = TimeoutError()
        with self.assertRaises(DiagnosticUnavailable) as error:
            self.query()
        self.assertEqual(error.exception.phase, "diagnostics")
        self.assertIn("cleanup", error.exception.timing)
        self.server.close.assert_called_once_with(force=True)
        with self.assertRaises(DiagnosticUnavailable) as error:
            self.query(self.second, goals=True)
        self.assertGreater(error.exception.retry, 0)
        self.assertEqual(self.factory.call_count, 1)

    def test_next_admitted_probe_is_bounded_and_recovers(self):
        self.server.check.side_effect = [TimeoutError(), []]
        with self.assertRaises(DiagnosticUnavailable):
            self.query()
        self.clock.return_value += 16
        self.assertTrue(self.query()["ok"])
        self.assertLessEqual(self.server.timeout, 30)
        self.assertFalse(self.gate.failures)

    def test_changed_document_and_dependencies_are_independent(self):
        self.server.check.side_effect = [TimeoutError(), [], []]
        with self.assertRaises(DiagnosticUnavailable):
            self.query()
        self.assertTrue(self.query(base="b")["ok"])
        self.assertTrue(self.query(extra=" ")["ok"])

    def test_goal_only_failure_does_not_suppress_check(self):
        self.server.at.side_effect = TimeoutError()
        with self.assertRaises(DiagnosticUnavailable) as ex:
            self.query(goals=True)
        self.assertEqual(ex.exception.phase, "goals")
        self.assertTrue(self.query()["ok"])

    def test_cancel_is_never_cached(self):
        self.server.check.side_effect = [InterruptedError(), []]
        with self.assertRaises(lean.LeanError) as exc:
            self.query()
        self.assertNotIsInstance(exc.exception, DiagnosticUnavailable)
        self.assertTrue(self.query()["ok"])

    def test_lean_errors_are_diagnostics(self):
        self.server.check.return_value = [dict(severity=1, message="bad",
                                               range=dict(start=dict(line=0, character=0),
                                                          end=dict(line=0, character=1)))]
        self.assertFalse(self.query()["ok"])
        self.assertFalse(self.gate.failures)

    def test_inflight_shares_only_same_input_and_rechecks(self):
        entered, release, joined = Event(), Event(), Event()

        def check(*args, **kw):
            entered.set()
            self.assertTrue(release.wait(3))
            return []

        self.server.check.side_effect = check
        with ThreadPoolExecutor(2) as pool:
            leader = pool.submit(self.query, goals=True)
            self.assertTrue(entered.wait(3))
            flight = next(iter(self.gate.active.values()))[1]
            real_wait = flight.done.wait

            def wait(delay):
                joined.set()
                return real_wait(delay)

            with patch.object(flight.done, "wait", wait):
                follower = pool.submit(self.query, self.second)
                self.assertTrue(joined.wait(3))
                release.set()
                a, b = leader.result(3), follower.result(3)
        self.assertEqual(self.factory.call_count, 1)
        self.assertTrue(b["coalesced"])
        self.assertNotIn("goals", b)
        b["diagnostics"].append("independent")
        self.assertEqual(a["diagnostics"], [])
        self.assertFalse(self.gate.active)

    def test_stale_follower_cannot_consume_answer(self):
        entered, release = Event(), Event()

        def action(limit):
            entered.set()
            release.wait(3)
            return {"ok": True}, None

        def invalidate():
            raise lean.LeanInputsChanged()

        with ThreadPoolExecutor(2) as pool:
            leader = pool.submit(self.gate.run, "doc", (None, None), action, lambda: 3, lambda: None)
            self.assertTrue(entered.wait(3))
            flight = next(iter(self.gate.active.values()))[1]
            wait = flight.done.wait
            with patch.object(flight.done, "wait", lambda delay: release.set() or wait(delay)):
                with self.assertRaises(lean.LeanInputsChanged):
                    self.gate.run("doc", (None, None), action, lambda: 3, invalidate)
            self.assertTrue(leader.result(3)[0]["ok"])

    def test_steady_unrelated_notifications_do_not_extend_deadline(self):
        s = Server(self.root / "X.lean", 0.4)
        s.send = Mock()
        s.inbox = Queue()
        for _ in range(10):
            s.inbox.put(dict(method="noise"))
        with patch("tenon.hot.monotonic", side_effect=[0, .1, .2, .3, .4]):
            with self.assertRaises(TimeoutError):
                s.request(1, "textDocument/waitForDiagnostics", {})
        self.assertEqual(s.inbox.qsize(), 7)
