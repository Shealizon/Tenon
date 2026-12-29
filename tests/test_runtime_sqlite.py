"""Inject faults on either side of the journal's retry boundary."""

from pathlib import Path
import sqlite3
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, call, patch

from tenon_runtime.state import Journal, JournalBusy, JournalOpenError


def io_error(name=None, code=None):
    exc = sqlite3.OperationalError("disk I/O error")
    if name:
        exc.sqlite_errorname = name
        exc.sqlite_errorcode = code
    return exc


class BrokenBegin(sqlite3.Connection):
    def execute(self, sql, *args):
        if sql == "BEGIN IMMEDIATE":
            # Even a handle that acquired a lock must close before backoff.
            super().execute(sql)
            raise io_error("SQLITE_IOERR_LOCK", 3850)
        return super().execute(sql, *args)


class AmbiguousCommit(sqlite3.Connection):
    def __exit__(self, *args):
        super().__exit__(*args)
        raise io_error()


class JournalRetryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.journal = Journal.new(Path(tmp.name).resolve())
        self.journal.init(SimpleNamespace(goal="example"), "source", {})
        delay = patch("tenon_runtime.state.time.sleep")
        self.sleep = delay.start()
        self.addCleanup(delay.stop)

    def connection(self, factory=sqlite3.Connection):
        db = sqlite3.connect(self.journal.database, factory=factory)
        self.addCleanup(db.close)
        return db

    def test_connect_recovers_on_python_without_error_codes(self):
        with patch("sqlite3.connect", side_effect=[io_error(), self.connection()]) as connect:
            self.assertEqual(self.journal.info()["goal"], "example")
        self.assertEqual(connect.call_count, 2)
        self.sleep.assert_called_once_with(0.05)

    def test_failed_begin_releases_lock_before_retry_and_writes_once(self):
        first = self.connection(BrokenBegin)

        def check_closed(_):
            with self.assertRaises(sqlite3.ProgrammingError):
                first.execute("SELECT 1")

        self.sleep.side_effect = check_closed
        with patch("sqlite3.connect", side_effect=[first, self.connection()]):
            self.journal.event("test")
        self.sleep.assert_called_once()
        self.assertEqual([e["kind"] for e in self.journal.events()], ["prepared", "test"])

    def test_exhaustion_identifies_phase_and_preserves_diagnostics(self):
        for phase in ("connect", "begin"):
            self.sleep.reset_mock()
            faults = [io_error() if phase == "connect" else self.connection(BrokenBegin) for _ in range(3)]
            with (
                self.subTest(phase=phase),
                patch("sqlite3.connect", side_effect=faults),
                self.assertRaises(JournalOpenError) as raised,
            ):
                with self.journal.connect(write=True):
                    self.fail("transaction must not run")
            exc = raised.exception
            self.assertIsInstance(exc.__cause__, sqlite3.OperationalError)
            self.assertEqual((exc.phase, exc.attempts), (phase, 3))
            self.assertEqual(exc.sqlite_errorcode, 3850 if phase == "begin" else None)
            self.assertEqual(exc.sqlite_errorname, "SQLITE_IOERR_LOCK" if phase == "begin" else None)
            self.assertEqual(self.sleep.call_args_list, [call(0.05), call(0.2)])

    def test_connect_errors_and_permanent_errors_are_not_retried_as_writes(self):
        for error in (
            sqlite3.OperationalError("database or disk is full"),
            sqlite3.OperationalError("attempt to write a readonly database"),
            sqlite3.OperationalError("database is locked"),
            sqlite3.DatabaseError("database disk image is malformed"),
            io_error("SQLITE_IOERR_AUTH", 7178),
            io_error("SQLITE_IOERR_CORRUPTFS", 8458),
        ):
            with (
                self.subTest(error=error),
                patch("sqlite3.connect", side_effect=error) as connect,
                self.assertRaises(sqlite3.Error) as raised,
            ):
                self.journal.event("test")
            self.assertIs(raised.exception, error)
            connect.assert_called_once()
        self.sleep.assert_not_called()

    def test_body_is_rolled_back_without_retry(self):
        error = io_error()
        with self.assertRaises(sqlite3.OperationalError) as raised:
            with self.journal.connect(write=True) as db:
                db.execute("DELETE FROM events")
                raise error
        self.assertIs(raised.exception, error)
        self.sleep.assert_not_called()
        self.assertEqual(len(self.journal.events()), 1)

    def test_real_reader_or_writer_releases_lock_and_body_runs_once(self):
        for phase in ("begin", "commit"):
            with self.subTest(phase=phase):
                holder = self.connection()
                holder.execute("BEGIN IMMEDIATE" if phase == "begin" else "BEGIN")
                holder.execute("SELECT * FROM run").fetchall()
                writer = self.connection()
                writer.execute("PRAGMA busy_timeout=5")
                calls = []

                def release(_):
                    self.assertEqual(writer.in_transaction, phase == "commit")
                    self.assertEqual(len(calls), int(phase == "commit"))
                    holder.rollback()

                self.sleep.side_effect = release
                with patch("sqlite3.connect", return_value=writer) as connect:
                    with self.journal.connect(write=True) as db:
                        calls.append(phase)
                        db.execute("UPDATE run SET goal=goal||?", (phase,))
                connect.assert_called_once()
                self.assertEqual(calls, [phase])
                self.assertTrue(self.journal.info()["goal"].endswith(phase))
        self.assertEqual(self.journal.info()["goal"], "examplebegincommit")
        self.assertEqual(self.sleep.call_count, 2)

    def test_persistent_contention_rolls_back_and_pauses_before_next_dispatch(self):
        from tenon_runtime.runtime import Supervisor

        runner = Mock(db=self.journal)
        holder = self.connection()
        writer = self.connection()
        writer.execute("PRAGMA busy_timeout=5")
        runner._cycle.side_effect = lambda: self._blocked_turn(holder, writer)
        # Exercise actual state persistence even with a mocked worker loop.
        runner._finish_state = Supervisor._finish_state.__get__(runner)
        Supervisor.run(runner)
        runner._cycle.assert_called_once()
        self.assertEqual(self.journal.info()["state"], "paused")
        self.assertIn("数据库", self.journal.info()["detail"])
        self.assertNotIn("task_queued", [e["kind"] for e in self.journal.events()])
        self.assertEqual(self.sleep.call_count, 1)
        self.journal.event("task_queued")
        self.assertEqual([e["kind"] for e in self.journal.events()].count("task_queued"), 1)

    def _blocked_turn(self, holder, writer):
        holder.execute("BEGIN")
        holder.execute("SELECT * FROM run").fetchall()
        try:
            with patch("sqlite3.connect", return_value=writer):
                self.journal.event("task_queued")
        except JournalBusy as exc:
            self.assertEqual(exc.phase, "commit")
            raise
        finally:
            holder.rollback()

    def test_busy_after_commit_is_not_a_retryable_commit(self):
        class AlreadyCommitted(sqlite3.Connection):
            def commit(self):
                super().commit()
                raise sqlite3.OperationalError("database is locked")

        with (
            patch("sqlite3.connect", return_value=self.connection(AlreadyCommitted)),
            self.assertRaisesRegex(sqlite3.OperationalError, "database is locked"),
        ):
            self.journal.event("test")
        self.sleep.assert_not_called()
        self.assertEqual([e["kind"] for e in self.journal.events()], ["prepared", "test"])

    def test_ambiguous_commit_is_never_replayed(self):
        with (
            patch("sqlite3.connect", return_value=self.connection(AmbiguousCommit)) as connect,
            self.assertRaisesRegex(sqlite3.OperationalError, "disk I/O error"),
        ):
            self.journal.event("test")
        connect.assert_called_once()
        self.sleep.assert_not_called()
        self.assertEqual([e["kind"] for e in self.journal.events()], ["prepared", "test"])
