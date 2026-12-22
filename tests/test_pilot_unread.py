"""Reply indicators use only a temporary Pilot store, never a live project."""

from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from tests.local_workers import spawn

from tenon_runtime import pilot
from tenon_runtime.state import RunError


class UnreadTests(unittest.TestCase):
    def setUp(self):
        mock_worker = patch.object(pilot, "spawn", spawn)
        mock_worker.start()
        self.addCleanup(mock_worker.stop)
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()

    def ask(self, action, **fields):
        return pilot.dispatch(self.home, dict(action=action, **fields))

    def notices(self):
        return self.ask("preset_tasks", replies=True)["replies"]

    def answer(self, thread="", failed=False):
        with patch.object(
            pilot._Request,
            "_answer",
            return_value=("回答", None, "dummy"),
            side_effect=RunError("测试中断") if failed else None,
        ):
            thread = self.ask("send", message="测试", thread=thread)["thread"]["id"]
            for _ in range(200):
                data = self.ask("read", thread=thread)
                if data["status"] in ("idle", "error"):
                    self.assertEqual(data["status"], "error" if failed else "idle")
                    return thread, data["messages"][-1]["id"]
                time.sleep(0.01)
            self.fail("No reply")

    def test_independent_notifications_and_stale_receipts(self):
        first, a = self.answer()
        _, b = self.answer(first)
        second, c = self.answer()
        self.assertEqual(self.ask("preset_tasks"), {"tasks": []})
        self.assertCountEqual(
            self.notices(),
            [
                dict(thread=first, unread=2, latest=b, pending=False),
                dict(thread=second, unread=1, latest=c, pending=False),
            ],
        )
        self.ask("read", thread=first)
        self.ask("list")
        self.ask("seen", thread=first, messages=[a, c])
        self.ask("seen", thread=first, messages=[a])
        self.assertCountEqual(
            self.notices(),
            [
                dict(thread=first, unread=1, latest=b, pending=False),
                dict(thread=second, unread=1, latest=c, pending=False),
            ],
        )
        for values in (None, [True], [0], [b] * 51):
            with self.assertRaises(RunError):
                self.ask("seen", thread=first, messages=values)
        fork = self.ask("fork", thread=second, at=c)
        self.assertFalse(any(m.get("unread") for m in fork["messages"]))
        self.ask("update", thread=first, archived=True)
        self.assertEqual([item["thread"] for item in self.notices()], [second])
        self.ask("seen", thread=second, messages=[c])
        self.assertFalse(self.notices())
        self.ask("update", thread=first, archived=False)
        self.assertEqual([item["thread"] for item in self.notices()], [first])
        self.ask("seen", thread=first, messages=[b])
        self.assertFalse(self.notices())

    def test_previous_history_and_failed_turns_are_quiet(self):
        path = pilot._area(self.home) / "history.sqlite3"
        with sqlite3.connect(path) as db:
            db.executescript(
                pilot._SCHEMA
                + """
                ALTER TABLE threads ADD COLUMN preset TEXT;
                ALTER TABLE messages ADD COLUMN activity TEXT;
                INSERT INTO threads(id,run,title,updated) VALUES('old','','旧对话','');
                INSERT INTO messages(thread,time,role,text) VALUES('old','','pilot','旧回复');
                PRAGMA user_version=4;"""
            )
        db.close()
        self.assertFalse(self.notices())
        self.assertNotIn("unread", self.ask("read", thread="old")["messages"][0])
        self.answer("old", failed=True)
        self.assertFalse(self.notices())
