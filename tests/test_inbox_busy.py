"""Offline contention tests. No model, network, Lean or command-line worker."""

from contextlib import nullcontext
from pathlib import Path
import sqlite3
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import checkpoints, commission
from tenon_runtime.runtime import Agents, Control, SessionDeferred, Supervisor
from tenon_runtime.state import Halt, Journal, JournalBusy


class InboxBusyTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        run = commission.create(self.home, dict(problem="Inbox", system_env="basic", budget={"max_turns": 8}))
        self.db = Journal.select(self.home, run["id"])
        self.control = Control(self.db)
        self.mid = self.db.send("one")
        self.holder = sqlite3.connect(self.db.database)
        self.addCleanup(self.holder.close)

    def lock(self):
        self.holder.execute("BEGIN EXCLUSIVE")

    def test_short_exclusive_lock_closes_reader_before_retry_and_keeps_one_message(self):
        reads = []
        connect = sqlite3.connect

        def open_reader(*args, **kwargs):
            db = connect(*args, **kwargs)
            reads.append(db)
            return db

        def release(delay):
            self.assertLessEqual(delay, 0.05)
            self.assertEqual(len(reads), 1)
            with self.assertRaises(sqlite3.ProgrammingError):
                reads[0].execute("SELECT 1")
            self.holder.rollback()

        self.lock()
        with patch("sqlite3.connect", side_effect=open_reader), patch("tenon_runtime.state.time.sleep", release):
            self.assertTrue(self.db.has_messages(self.control))
        self.assertEqual(len(reads), 2)
        messages = self.db.messages()
        self.assertEqual([m["id"] for m in messages], [self.mid])
        self.db.reply(messages, "once")
        self.assertFalse(self.db.has_messages(self.control))
        self.assertEqual([ev["kind"] for ev in self.db.events()].count("reply"), 1)

    def test_pause_during_lock_uses_signal_without_nested_poll(self):
        self.lock()
        with (
            patch("tenon_runtime.state.time.sleep", side_effect=lambda _: self.control.signal.set()),
            patch.object(self.db, "requested", side_effect=AssertionError("nested poll")),
            self.assertRaises(Halt) as raised,
        ):
            self.db.has_messages(self.control)
        self.assertEqual(raised.exception.state, "paused")
        self.holder.rollback()
        self.assertEqual([m["id"] for m in self.db.messages()], [self.mid])

    def test_committed_pause_or_stop_wins_on_fresh_read(self):
        for request, expected in (("pause", "paused"), ("stop", "stopped")):
            self.lock()
            self.holder.execute("UPDATE run SET request=?", (request,))
            with (
                self.subTest(request=request),
                patch("tenon_runtime.state.time.sleep", side_effect=lambda _: self.holder.commit()),
                self.assertRaises(Halt) as raised,
            ):
                self.db.has_messages(self.control)
            self.assertEqual(raised.exception.state, expected)
            self.assertEqual([m["id"] for m in self.db.messages()], [self.mid])

    def test_non_busy_errors_keep_original_exception_without_retry(self):
        for code, message in ((6, "database is locked"), (10, "disk I/O error"), (517, "database is locked")):
            error = sqlite3.OperationalError(message)
            error.sqlite_errorcode = code
            db = Mock(in_transaction=False)
            db.execute.side_effect = error
            with (
                self.subTest(code=code),
                patch.object(self.db, "connect") as connect,
                patch("tenon_runtime.state.time.sleep") as wait,
            ):
                connect.return_value.__enter__.return_value = db
                with self.assertRaises(sqlite3.OperationalError) as raised:
                    self.db.has_messages(self.control)
                self.assertIs(raised.exception, error)
                connect.assert_called_once()
                wait.assert_not_called()

    def test_legacy_busy_and_busy_during_open_have_distinct_boundaries(self):
        reader = Mock()
        reader.execute.side_effect = sqlite3.OperationalError("database is locked")

        with (
            patch.object(self.db, "connect", side_effect=[nullcontext(reader), self.db.connect()]),
            patch("tenon_runtime.state.time.sleep") as wait,
        ):
            self.assertTrue(self.db.has_messages(self.control))
            wait.assert_called_once()
        error = sqlite3.OperationalError("database is locked")
        with (
            patch("sqlite3.connect", side_effect=error) as connect,
            self.assertRaises(sqlite3.OperationalError) as raised,
        ):
            self.db.has_messages(self.control)
        self.assertIs(raised.exception, error)
        connect.assert_called_once()

    def test_retry_reads_fresh_queue_after_other_worker_answers(self):
        self.lock()

        def complete(_):
            self.holder.rollback()
            self.db.reply(self.db.messages(), "another worker")

        with patch("tenon_runtime.state.time.sleep", side_effect=complete):
            self.assertFalse(self.db.has_messages(self.control))
        self.assertEqual([ev["kind"] for ev in self.db.events()].count("reply"), 1)

    def test_pending_inbox_defers_real_admission_before_model_or_debit(self):
        agents = Agents(self.db, self.control, self.db.info()["config"])
        self.addCleanup(agents.close)
        agents.limit = 2
        self.lock()
        with (
            patch("tenon_runtime.state.time.sleep", side_effect=lambda _: self.holder.rollback()),
            self.assertRaises(SessionDeferred),
            agents._slot("backup:first", "first", 1, False, alternative="first"),
        ):
            self.fail("the owner message must keep priority")
        self.assertEqual(self.db.info()["config"].get("charged_turns", 0), 0)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind IN ('task_queued','model_request')"))
        self.assertEqual([m["id"] for m in self.db.messages()], [self.mid])

    def test_drain_waits_for_the_ordinary_boundary(self):
        self.lock()
        self.holder.execute("UPDATE run SET request='drain'")
        with patch("tenon_runtime.state.time.sleep", side_effect=lambda _: self.holder.commit()):
            self.assertTrue(self.db.has_messages(self.control))
        with self.assertRaises(Halt) as raised:
            self.control.checkpoint(boundary=True)
        self.assertEqual(raised.exception.state, "paused")

    def test_persistent_lock_pauses_without_replaying_turn_and_checkpoint_roundtrip(self):
        self.db.begin_turn("manager", "plan")
        self.db.end_turn("manager", 1, True)
        (job,) = self.db.assign([dict(goal="first", workspace="main", instruction="trial", agent="worker-1")])
        self.db.job(job, "delivered", result=dict(revision=1))
        self.db.job(job, "accepted", "synthetic journal receipt")
        receipt = self.db.rows("SELECT * FROM jobs WHERE id=?", (job["id"],))
        used = self.db.info()["config"]["charged_turns"]
        self.assertEqual(used, 1)
        runner = Mock(db=self.db, control=self.control)

        def cycle():
            self.lock()
            try:
                self.db.has_messages(self.control)
            except JournalBusy as exc:
                self.assertEqual(exc.phase, "has_messages")
                self.assertIsInstance(exc.__cause__, sqlite3.OperationalError)
                raise
            finally:
                self.holder.rollback()
            self.fail("must not admit a new turn")

        runner._cycle.side_effect = cycle
        start = time.monotonic()
        # Exercise actual state persistence even with a mocked worker loop.
        runner._finish_state = Supervisor._finish_state.__get__(runner)
        Supervisor.run(runner)
        self.assertLess(time.monotonic() - start, 5)
        runner._cycle.assert_called_once()
        self.assertEqual(self.db.info()["state"], "paused")
        self.assertIn("读取待办消息", self.db.info()["detail"])
        backup = checkpoints.checkpoint(self.db)
        saved = checkpoints.restore(self.home, self.db.id, backup["checkpoint"])
        restored = Journal.select(self.home, saved["id"])
        for db in (self.db, restored):
            self.assertEqual(db.info()["config"]["charged_turns"], used)
            self.assertEqual([m["id"] for m in db.messages()], [self.mid])
            kinds = [ev["kind"] for ev in db.events()]
            self.assertEqual(db.rows("SELECT * FROM jobs"), receipt)
            self.assertEqual(kinds.count("delivered"), 1)
            self.assertEqual(kinds.count("accepted"), 1)
            self.assertEqual(kinds.count("model_request"), 1)
            self.assertEqual(kinds.count("model_result"), 1)
            self.assertNotIn("task_queued", kinds)
        restored.reply(restored.messages(), "once")
        self.assertFalse(restored.has_messages())
        self.assertEqual([ev["kind"] for ev in restored.events()].count("reply"), 1)
