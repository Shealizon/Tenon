"""In-memory cursor views and local locks only. Never construct a project or run."""

from contextlib import contextmanager
from pathlib import PurePosixPath
import sqlite3
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import project_actions as actions, state


class Clock:
    def __init__(self):
        self.now = 0.0

    def monotonic(self):
        return self.now

    def sleep(self, delay):
        self.now += delay


class Queue:
    """Simulate contention at specific points on a common monotonic clock."""

    def __init__(self, clock, wait):
        self.clock, self.wait = clock, wait
        self.limits = []
        self.held = False

    def acquire(self, blocking=True, timeout=None):
        if not blocking:
            return False
        self.limits.append(timeout)
        self.held = self.wait is not None and self.wait <= timeout
        self.clock.sleep(self.wait if self.held else timeout)
        return self.held

    def release(self):
        assert self.held
        self.held = False


def control():
    return SimpleNamespace(signal=threading.Event(), cancel_workers=threading.Event())


class InboxTest(unittest.TestCase):
    def setUp(self):
        self.clock = Clock()
        self.timeouts, self.reads = [], []
        self.journal = object.__new__(actions.ProjectJournal)
        self.journal.id = "fixture"
        self.journal.database = PurePosixPath("/__never_opened__/unused")
        self.connect = sqlite3.connect
        self.lock = threading.Lock()
        self.locks = {self.journal.id: self.lock}
        self.reply, self.request = None, "run"
        for obj, key, value in (
            (state.sqlite3, "connect", self.memory),
            (actions, "_journal_locks", self.locks),
            (actions, "time", self.clock),
            (state, "time", self.clock),
        ):
            scope = patch.object(obj, key, value)
            scope.start()
            self.addCleanup(scope.stop)

    def memory(self, database, *, uri, timeout):
        self.assertTrue(uri)
        self.timeouts.append(timeout)
        db = self.connect(":memory:")
        db.execute("CREATE TEMP TABLE messages(reply TEXT)")
        if self.reply != "empty":
            db.execute("INSERT INTO messages VALUES (?)", (self.reply,))
        db.execute("CREATE TEMP TABLE run(request TEXT)")
        db.execute("INSERT INTO run VALUES (?)", (self.request,))
        db.commit()
        db.execute("PRAGMA query_only=ON")
        db.set_trace_callback(self.reads.append)
        return db

    def queued(self, wait):
        local = self.locks[self.journal.id] = Queue(self.clock, wait)
        return local

    def test_empty_pending_replied_read_only(self):
        for journal in (self.journal, object.__new__(state.Journal)):
            journal.database = self.journal.database
            for ctl in (None, control()):
                for reply, expected in (("empty", False), (None, True), ("answered", False)):
                    self.reply = reply
                    self.assertIs(journal.has_messages(ctl), expected)
        self.assertEqual(len(self.reads), 12)
        self.assertTrue(all(sql.startswith("SELECT ") for sql in self.reads))
        self.assertEqual(self.timeouts, [0.15] * 12)

    def test_contention_deducted_before_sqlite(self):
        local = self.queued(0.04)
        self.assertTrue(self.journal.has_messages())
        with self.journal.connect(timeout=0.09):
            self.assertTrue(local.held)
        self.assertEqual(local.limits, [0.15, 0.09])
        self.assertEqual(len(self.timeouts), 2)
        self.assertAlmostEqual(self.timeouts[0], 0.11)
        self.assertAlmostEqual(self.timeouts[1], 0.05)
        self.assertFalse(local.held)

    def test_expired_after_acquire_does_not_open(self):
        local = self.queued(0.1)
        with self.assertRaises(state.JournalBusy) as error:
            with self.journal.connect(write=True, timeout=0.1):
                self.fail("expired write")
        self.assertEqual(error.exception.phase, "local_lock")
        self.assertFalse(local.held)
        self.assertEqual(self.timeouts, [])

    def test_local_contention_uses_inbox_deadline(self):
        local = self.queued(None)
        with self.assertRaises(state.JournalBusy) as error:
            self.journal.has_messages()
        self.assertEqual(error.exception.phase, "has_messages")
        self.assertEqual(error.exception.__cause__.phase, "local_lock")
        self.assertAlmostEqual(self.clock.now, 2)
        self.assertTrue(all(0 < value <= 0.15 for value in local.limits))
        self.assertEqual(self.timeouts, [])

    def test_local_and_sqlite_busy_share_deadline(self):
        local = self.queued(0.04)
        clock = self.clock
        attempts, closed = [], []

        class Reader:
            def __init__(self, database, *, uri, timeout):
                self.timeout = timeout

            def __enter__(self):
                return self

            def __exit__(self, *exc):
                pass

            def close(self):
                closed.append(local.held)

            def execute(self, sql):
                attempts.append(self.timeout)
                clock.sleep(self.timeout)
                raise sqlite3.OperationalError("database is locked")

        with patch.object(state.sqlite3, "connect", Reader):
            with self.assertRaises(state.JournalBusy) as error:
                self.journal.has_messages()
        self.assertEqual(error.exception.phase, "has_messages")
        self.assertEqual(len(attempts), 10)
        self.assertEqual(closed, [True] * len(attempts))
        self.assertFalse(local.held)
        for limit, remaining in zip(local.limits, attempts):
            self.assertAlmostEqual(remaining, limit - 0.04)
        self.assertAlmostEqual(clock.now, 2)

    def test_cancellation_during_local_contention(self):
        for field in ("signal", "cancel_workers"):
            ctl = control()
            local = self.queued(None)
            getattr(ctl, field).set()
            with self.assertRaises(state.Halt) as error:
                self.journal.has_messages(ctl)
            self.assertEqual(error.exception.state, "paused")
            self.assertEqual(local.limits, [0.15])
        self.assertEqual(self.timeouts, [])

    @contextmanager
    def holder(self):
        ready, release = threading.Event(), threading.Event()

        def hold():
            with self.lock:
                ready.set()
                release.wait(5)

        worker = threading.Thread(target=hold)
        worker.start()
        try:
            self.assertTrue(ready.wait(2))
            yield release, worker
        finally:
            release.set()
            worker.join(2)
            self.assertFalse(worker.is_alive())

    def test_real_mutex_timeout_and_recovery(self):
        with self.holder():
            for delay in (0, 0.01):
                with self.assertRaises(state.JournalBusy):
                    with self.journal.connect(timeout=delay, write=True):
                        self.fail("write should not run")
            self.assertEqual(self.timeouts, [])
        with self.journal.connect(timeout=0):
            self.assertTrue(self.lock.locked())
        self.assertEqual(self.timeouts, [0])
        self.assertFalse(self.lock.locked())

    def test_pause_after_local_wait(self):
        self.request = "pause"
        ctl = control()
        with self.holder() as (release, worker):
            def release_after_wait():
                release.set()
                worker.join(2)
                return False

            ctl.signal = SimpleNamespace(is_set=release_after_wait)
            with self.assertRaises(state.Halt) as error:
                self.journal.has_messages(ctl)
            self.assertEqual(error.exception.state, "paused")
        self.assertEqual(len(self.reads), 1)
        self.assertIn("EXISTS", self.reads[0])
        self.assertFalse(self.lock.locked())

    def test_no_retry_other_open_boundary(self):
        for exc in (state.JournalBusy("begin"), sqlite3.OperationalError("database is locked")):
            with patch.object(state.sqlite3, "connect", side_effect=exc) as attempt:
                with self.assertRaises(type(exc)) as error:
                    self.journal.has_messages()
                self.assertIs(error.exception, exc)
                self.assertEqual(attempt.call_count, 1)
                self.assertFalse(self.lock.locked())


if __name__ == "__main__":
    unittest.main()
