"""No projects, snapshots or files. Real mutexes and ephemeral SQLite only."""

from contextlib import nullcontext
from pathlib import PurePosixPath
import sqlite3
from threading import Event, Lock, Thread
from types import SimpleNamespace
from unittest import TestCase, main
from unittest.mock import patch

from tenon_runtime import monitor_data as monitor, project_actions as actions, state, workspace


A = "19990101-000000-0000000001"
B = "19990101-000000-0000000002"


def journal(key):
    j = object.__new__(actions.ProjectJournal)
    j.id = key
    j.database = PurePosixPath("/__never_opened__") / key
    return j


class Mutex:
    """Observe contention. Bound even untimed attempts so a regression cannot hang this test."""

    def __init__(self):
        self.lock = Lock()
        self.waiting = Event()
        self.calls = []

    def acquire(self, blocking=True, timeout=-1):
        self.calls.append((blocking, timeout))
        if not blocking:
            return self.lock.acquire(False)
        if self.lock.locked():
            self.waiting.set()
        return self.lock.acquire(timeout=timeout if timeout >= 0 else 3)

    def release(self):
        self.lock.release()

    def __enter__(self):
        if not self.acquire():
            raise AssertionError("unexpected wait")
        return self

    def __exit__(self, *_):
        self.release()


class JournalCross(TestCase):
    def setUp(self):
        self.locks = {A: Mutex(), B: Mutex()}
        self.mutex = self.locks[A]
        self.j = journal(A)
        self.opens, self.sql, self.closed = [], [], []
        self.connect = sqlite3.connect
        self.assertIs(actions._journal_locks, monitor._journal_locks)
        for scope in (
            patch.dict(monitor._journal_locks, self.locks),
            patch.object(monitor, "run_path", return_value=None),
            patch.object(monitor, "_read_folder", side_effect=lambda *args: nullcontext("read")),
            patch.object(state.sqlite3, "connect", self.memory),
        ):
            scope.start()
            self.addCleanup(scope.stop)

    def memory(self, database, *, uri, timeout):
        self.assertTrue(uri)
        self.assertIn(database, (self.j.database.as_uri()+"?mode=rw", journal(B).database.as_uri()+"?mode=rw"))
        closed = self.closed

        class Connection(sqlite3.Connection):
            def close(self):
                try:
                    self.set_trace_callback(None)
                    closed.append((self.in_transaction, self.execute("SELECT count(*) FROM marks").fetchone()[0]))
                finally:
                    super().close()

        self.opens.append(timeout)
        db = self.connect(":memory:", factory=Connection)
        db.executescript("CREATE TABLE marks(x); CREATE TABLE messages(reply); INSERT INTO messages VALUES(NULL);")
        db.set_trace_callback(self.sql.append)
        return db

    def outer(self, mode):
        if mode == "read":
            return monitor._read(None, A)
        return self.j.connect(write=mode == "write")

    def test_reentry_precedes_lock_sql_and_busy_retry(self):
        for mode in ("read", "query", "write"):
            with self.subTest(mode=mode), self.outer(mode):
                before = (len(self.mutex.calls), len(self.opens))
                j = journal(A)
                for nested in (
                    lambda: monitor._read(None, A), lambda: j.connect(timeout=0),
                    lambda: j.connect(write=True), lambda: monitor._journal_guard(A),
                ):
                    with self.assertRaises(monitor.JournalReentryError):
                        with nested():
                            self.fail("unexpected nested entry")
                with self.assertRaises(monitor.JournalReentryError):
                    j.has_messages()
                with patch.object(workspace, "Journal", side_effect=AssertionError("unexpected write")):
                    with self.assertRaises(monitor.JournalReentryError):
                        workspace.save_budget(None, None, A, {})
                self.assertTrue(self.mutex.lock.locked())
                self.assertEqual(before, (len(self.mutex.calls), len(self.opens)))
            self.assertFalse(self.mutex.lock.locked())
            self.assertTrue(self.j.has_messages())

    def test_indirect_return_and_already_guarded_folder(self):
        with monitor._read(None, A):
            with journal(B).connect(write=True) as db:
                db.execute("INSERT INTO marks VALUES(1)")
                with self.assertRaises(monitor.JournalReentryError):
                    journal(A).has_messages()
            with monitor._read_folder(None, A):
                self.assertTrue(self.mutex.lock.locked())
            self.assertEqual(len(self.mutex.calls), 1)
        self.assertEqual(self.closed, [(False, 1)])
        self.assertTrue(self.j.has_messages())

    def test_rejected_nested_snapshot_rolls_back_once(self):
        with self.assertRaises(monitor.JournalReentryError):
            with self.j.connect(write=True) as db:
                db.execute("INSERT INTO marks VALUES(1)")
                with monitor._read(None, A):
                    self.fail("unexpected nested read")
        self.assertEqual(self.sql, ["BEGIN IMMEDIATE", "INSERT INTO marks VALUES(1)", "ROLLBACK"])
        self.assertEqual(self.closed, [(False, 0)])
        self.assertTrue(self.j.has_messages())

    def test_original_errors_and_cleanup(self):
        for stage in ("acquire", "open", "snapshot", "body"):
            failure = InterruptedError(stage)
            ctx = {
                "acquire": patch.object(self.mutex, "acquire", side_effect=failure),
                "open": patch.object(state.sqlite3, "connect", side_effect=failure),
                "snapshot": patch.object(monitor, "_read_folder", side_effect=failure),
                "body": nullcontext(),
            }[stage]
            with self.subTest(stage=stage), ctx, self.assertRaises(InterruptedError) as caught:
                with self.outer("read" if stage == "snapshot" else "write") as db:
                    db.execute("INSERT INTO marks VALUES(1)")
                    raise failure
            self.assertIs(caught.exception, failure)
            self.assertFalse(self.mutex.lock.locked())
            self.assertTrue(self.j.has_messages())
        self.assertEqual(self.sql.count("ROLLBACK"), 1)
        self.assertNotIn("COMMIT", self.sql)

    def test_busy_while_waiting_clears_only_current_entry(self):
        with monitor._journal_guard(B):
            with self.mutex.lock:
                with self.assertRaises(state.JournalBusy) as error:
                    with self.j.connect(write=True, timeout=0):
                        self.fail("busy write")
                self.assertEqual(error.exception.phase, "local_lock")
                self.assertEqual(self.opens, [])
                with self.assertRaises(monitor.JournalReentryError):
                    journal(B).has_messages()
            self.assertTrue(self.j.has_messages())
        self.assertTrue(journal(B).has_messages())

    def test_reentry_while_acquiring_cannot_enter_sql(self):
        original = self.mutex.acquire

        def acquiring(*args, **kwargs):
            with self.assertRaises(monitor.JournalReentryError):
                journal(A).has_messages()
            return original(*args, **kwargs)

        with patch.object(self.mutex, "acquire", side_effect=acquiring):
            self.assertTrue(self.j.has_messages())
        self.assertEqual(len(self.opens), 1)

    def waiting_thread(self, operation):
        results = []

        def worker():
            try:
                results.append(operation())
            except BaseException as error:
                results.append(error)

        thread = Thread(target=worker, daemon=True)
        thread.start()
        self.addCleanup(thread.join, 4)
        self.assertTrue(self.mutex.waiting.wait(2))
        self.assertFalse(results)
        return thread, results

    def test_writer_waits_for_snapshot_and_commits_once(self):
        def write():
            with journal(A).connect(write=True, timeout=2.5) as db:
                db.execute("INSERT INTO marks VALUES(1)")
            return "done"

        with monitor._read(None, A):
            worker, result = self.waiting_thread(write)
            self.assertEqual(self.opens, [])
            self.assertTrue(journal(B).has_messages())
        worker.join(4)
        self.assertFalse(worker.is_alive())
        self.assertEqual(result, ["done"])
        self.assertEqual(self.closed, [(False, 0), (False, 1)])
        self.assertEqual(self.sql[-3:], ["BEGIN IMMEDIATE", "INSERT INTO marks VALUES(1)", "COMMIT"])
        self.assertEqual(len(self.opens), 2)
        self.assertTrue(0 < self.opens[1] <= 2.5)

    def test_busy_inbox_after_other_thread_snapshot_obeys_cancel(self):
        cancelled = Event()
        released = Event()
        observed = Event()
        control = SimpleNamespace(signal=cancelled, cancel_workers=cancelled)

        def read():
            j = journal(A)
            cancelled.set()
            try:
                j.has_messages(control)
            except state.Halt as pause:
                observed.set()
                if not released.wait(3):
                    raise AssertionError("snapshot was not released")
                return pause.state, j.has_messages()
            raise AssertionError("expected cancellation")

        with monitor._read(None, A):
            worker, result = self.waiting_thread(read)
            self.assertTrue(observed.wait(2))
            self.assertFalse(self.opens)
            self.assertTrue(self.mutex.lock.locked())
            self.assertEqual(self.mutex.calls[-1], (True, 0.15))
        released.set()
        worker.join(4)
        self.assertFalse(worker.is_alive())
        self.assertEqual(result, [("paused", True)])
        self.assertEqual(self.opens, [0.15])

    def test_busy_error_in_transaction_body_is_never_replayed(self):
        failure = state.JournalBusy("local_lock")
        with self.assertRaises(state.JournalBusy) as caught:
            with self.j.connect(write=True) as db:
                db.execute("INSERT INTO marks VALUES(1)")
                raise failure
        self.assertIs(caught.exception, failure)
        self.assertEqual(self.sql, ["BEGIN IMMEDIATE", "INSERT INTO marks VALUES(1)", "ROLLBACK"])
        self.assertEqual(self.closed, [(False, 0)])
        self.assertTrue(self.j.has_messages())

    def test_reader_waits_until_rollback(self):
        def read():
            with monitor._read(None, A):
                return list(self.closed)

        error = ValueError("abort")
        with self.assertRaises(ValueError) as caught:
            with self.j.connect(write=True) as db:
                db.execute("INSERT INTO marks VALUES(1)")
                worker, result = self.waiting_thread(read)
                self.assertFalse(self.closed)
                raise error
        worker.join(4)
        self.assertFalse(worker.is_alive())
        self.assertIs(caught.exception, error)
        self.assertEqual(result, [[(False, 0)]])
        self.assertEqual(self.sql, ["BEGIN IMMEDIATE", "INSERT INTO marks VALUES(1)", "ROLLBACK"])
        self.assertTrue(self.j.has_messages())


if __name__ == "__main__":
    main()
