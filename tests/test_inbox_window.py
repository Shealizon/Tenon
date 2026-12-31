"""Read contention with a synthetic in-memory DB. No proof, RPC or project."""

from contextlib import contextmanager
import os
import sqlite3
import threading
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import state
from tenon_runtime.runtime import Control, Supervisor


class InboxTests(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.db.row_factory = sqlite3.Row
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE run(id,created,pid,state,request);
            CREATE TABLE events(id,kind);
            INSERT INTO events VALUES(1,'start');
            CREATE TABLE messages(reply);
            INSERT INTO messages VALUES(NULL);
            CREATE TABLE receipts(charges,applied);
            INSERT INTO receipts VALUES(1,1);
        """)
        self.db.execute("INSERT INTO run VALUES('test',1,?,'running','run')", (os.getpid(),))
        self.journal = object.__new__(state.Journal)
        self.journal.id = "test"
        self.now = self.until = 0
        self.journal.connect = self.connect
        self.control = Control(self.journal)
        self.gate = self.journal.inbox_window = state.InboxWindow(self.journal, self.control)
        self.until = 3
        self.interrupt = None
        self.local = False
        self.slices = []
        self.writes = []
        self.db.set_trace_callback(lambda s: self.writes.append(s) if not s.startswith("SELECT") else None)
        timer = patch.object(state, "time", self)
        timer.start()
        self.addCleanup(timer.stop)

    @contextmanager
    def connect(self, timeout=None):
        if self.now < self.until:
            self.slices.append(timeout)
            self.now += timeout
            if self.local:
                raise state.JournalBusy("local_lock")
            yield self
        else:
            yield self.db

    def execute(self, sql):
        raise sqlite3.OperationalError("database is locked")

    def sleep(self, seconds):
        if self.interrupt and self.gate.readers:
            self.interrupt()
        self.now += seconds

    def monotonic(self):
        return self.now

    def read(self):
        return self.journal.has_messages(self.control)

    def tearDown(self):
        self.assertEqual(self.gate.readers, 0)
        self.assertEqual(tuple(self.db.execute("SELECT * FROM receipts").fetchone()), (1, 1))

    def test_offline_cycle_does_not_install_a_worker_gate(self):
        # An in-memory review can enter the planning loop without taking
        # ownership. Stop before even opening a project.
        self.db.execute("UPDATE run SET pid=NULL")
        self.until = 0
        self.journal.inbox_window = None
        worker = Mock(db=self.journal, control=self.control)
        worker._open.side_effect = state.Halt("paused", "offline")
        with patch("tenon_runtime.runtime.latest", return_value={}):
            with self.assertRaisesRegex(state.Halt, "offline"):
                Supervisor._cycle(worker)
        self.assertIsNone(self.journal.inbox_window)

    def test_worker_installs_and_retires_gate_around_loop(self):
        self.until = 0
        self.journal.inbox_window = None
        self.journal.state = Mock()
        worker = Mock(db=self.journal, control=self.control, delegated=False)
        worker.queue.lean_snapshot.return_value = {"queue_samples": 0}

        def cycle():
            self.journal.state.assert_called_once_with("running", pid=os.getpid())
            self.assertIsInstance(self.journal.inbox_window, state.InboxWindow)
            self.until = 3
            self.assertTrue(self.read())
            raise state.Halt("paused", "finished")

        worker._cycle.side_effect = cycle
        Supervisor.run(worker)
        self.assertIsNone(self.journal.inbox_window)
        self.assertEqual(worker._last_readings, {"inbox_windows": 1, "inbox_wait_ms": round(self.now * 1000)})
        worker._finish_state.assert_called_once_with("paused", "finished")

    def test_read_recovers_without_replaying_receipts(self):
        self.assertTrue(self.read())
        self.assertFalse(self.writes)
        self.assertLessEqual(max(self.slices), 0.15)
        self.assertEqual(self.gate.windows, 1)
        self.assertEqual(self.gate.wait_ms, round(self.now * 1000))
        self.journal._admit_work()

    def test_newest_pending_and_drain_state(self):
        self.db.execute("UPDATE run SET state='pausing',request='drain'")
        self.db.execute("UPDATE messages SET reply='already answered'")
        self.assertFalse(self.read())
        with self.assertRaises(state.Halt):
            self.control.checkpoint(boundary=True)

    def test_deadline_suspends_and_blocks_admission(self):
        self.until = 100
        with self.assertRaises(state.JournalBusy):
            self.read()
        self.assertAlmostEqual(self.now, 30)
        with self.assertRaises(state.Halt):
            self.journal._admit_work()
        self.assertFalse(self.writes)

    def test_ordinary_probe_still_limited(self):
        with self.assertRaises(state.JournalBusy):
            self.journal.has_messages()
        self.assertAlmostEqual(self.now, 2)

    def test_changed_start_invalidates_read(self):
        self.db.execute("INSERT INTO events VALUES(2,'start')")
        with self.assertRaises(state.Halt):
            self.read()

    def test_changed_pid_or_status(self):
        self.db.execute("UPDATE run SET pid=0")
        with self.assertRaises(state.Halt):
            self.read()

    def test_persisted_stop_precedes_message(self):
        self.db.execute("UPDATE run SET request='stop',state='stopping'")
        with self.assertRaises(state.Halt) as exc:
            self.read()
        self.assertEqual(exc.exception.state, "stopped")

    def test_interrupt_does_not_consult_another_reader(self):
        self.interrupt = self.control.signal.set
        with self.assertRaises(state.Halt):
            self.read()
        self.assertLess(self.now, 2.6)

    def test_local_mutex_uses_shared_deadline(self):
        self.local = True
        self.assertTrue(self.read())
        self.assertFalse(self.writes)

    def test_held_work_waits_without_locking_out_recovery(self):
        entered, released = threading.Event(), threading.Event()

        def admission():
            entered.set()
            self.journal._admit_work()
            released.set()

        with self.gate.waiting(self.now, "test"):
            t = threading.Thread(target=admission)
            t.start()
            self.assertTrue(entered.wait(1))
            self.assertFalse(released.wait(0.02))
            self.assertTrue(self.gate.pending(self.db))
        t.join(1)
        self.assertTrue(released.is_set())

    def test_failed_grace_cannot_begin_turn_or_dispatch(self):
        self.interrupt = self.control.cancel_workers.set
        with self.assertRaises(state.Halt):
            self.read()
        with self.assertRaises(state.Halt):
            self.journal.assign([])
        with self.assertRaises(state.Halt):
            self.journal.begin_turn("agent", "plan")
        self.assertFalse(self.writes)

    def test_failed_commit_is_never_replayed(self):
        class LostReceipt:
            calls = 0
            in_transaction = False

            def commit(self):
                self.calls += 1
                raise sqlite3.OperationalError("database is locked")

        db = LostReceipt()
        with self.assertRaises(sqlite3.OperationalError):
            state._write_boundary(db, begin=False)
        self.assertEqual(db.calls, 1)

    def test_no_grace_for_unknown_failure(self):
        with patch.object(self, "execute", side_effect=sqlite3.OperationalError("disk full")):
            with self.assertRaisesRegex(sqlite3.OperationalError, "disk full"):
                self.read()
        self.assertLess(self.now, 1)
