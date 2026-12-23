"""A real read-only index with a fake app-server. No contact with a user profile."""

from pathlib import Path
import sqlite3
import tempfile
import time
import unittest
from unittest.mock import patch

from tenon_runtime import codex_history as history
from tenon_runtime.codex import CodexError, originator
from tenon_runtime.state import RunError


class HistoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.home = self.root / "tenon"
        self.profile = self.root / ".codex"
        self.profile.mkdir()
        self.db = sqlite3.connect(self.profile / "state_5.sqlite")
        self.addCleanup(self.db.close)
        self.db.executescript("""
            CREATE TABLE threads(id TEXT PRIMARY KEY, cwd TEXT, originator TEXT, rollout_path TEXT,
                updated_at INT DEFAULT 1, archived INT DEFAULT 0, thread_section_id TEXT,
                source TEXT DEFAULT 'vscode', has_user_event INT DEFAULT 0, name TEXT, is_pinned INT DEFAULT 0,
                project_id TEXT, attached_thread_parent_id TEXT);
            CREATE TABLE thread_spawn_edges(parent_thread_id TEXT, child_thread_id TEXT);
        """)
        for mock in (
            patch.object(Path, "home", return_value=self.root),
            patch.object(history, "codex_path", return_value="fake"),
            patch.object(history, "Codex"),
        ):
            self.addCleanup(mock.stop)
            self.client = mock.start()
        self.calls = []
        self.client.return_value.__enter__.return_value._rpc.side_effect = self.rpc

    def rpc(self, method, params):
        if method == "threadSection/list":
            return {"data": [{"name": "Tenon", "id": "active"}]}
        if method == "threadSection/create":
            self.assertEqual(params["name"], "Tenon · 历史")
            return {"section": {"id": "old"}}
        key = params["threadId"]
        self.calls.append((method, key))
        if key == "error":
            raise CodexError("archive refused")
        if method == "thread/section/move":
            self.db.execute("UPDATE threads SET thread_section_id=? WHERE id=?", (params["sectionId"], key))
        else:
            self.assertIn(method, ("thread/archive", "thread/unarchive"))
            self.db.execute("UPDATE threads SET archived=? WHERE id=?", (method == "thread/archive", key))
        self.db.commit()
        return {}

    def add(self, key, cwd=None, *, exists=True, **fields):
        cwd = cwd or self.root / "tenon-expired"
        path = self.profile / "sessions" / f"rollout-{key}.jsonl"
        if exists:
            path.parent.mkdir(exist_ok=True)
            path.write_text("never read this")
        cols = dict(id=key, cwd=str(cwd), originator=originator(cwd), rollout_path=str(path))
        cols.update(fields)
        self.db.execute(
            f"INSERT INTO threads ({','.join(cols)}) VALUES ({','.join('?' for _ in cols)})",
            tuple(cols.values()),
        )
        self.db.commit()

    def run_session(self, i, state):
        run = self.home / "runs" / f"20261212-110000-{i:010x}"
        run.mkdir(parents=True)
        db = sqlite3.connect(run / "runtime.sqlite3")
        db.execute("CREATE TABLE run(id TEXT,state TEXT)")
        db.execute("INSERT INTO run VALUES (?,?)", (run.name, state))
        db.commit()
        db.close()
        return run / "sessions" / "owner"

    def test_preview_and_safe_restore(self):
        self.add("completed", self.run_session(1, "completed"))
        self.add("paused", self.run_session(2, "paused"))
        self.add("running", self.run_session(3, "running"))
        self.add("pilot", self.root / "pilot" / "id")
        self.add("paginated", exists=False)
        self.add("manual", originator="tenon_" + "a" * 20)
        self.add("named", name="Tenon")
        self.add("recent", updated_at=int(time.time()))
        self.add("project", project_id="one")
        self.add("section", thread_section_id="two")
        self.add("pinned", is_pinned=1)
        self.add("user", has_user_event=1)
        self.add("archived", archived=1)
        self.add("other", self.root / "work")
        self.add("attached", attached_thread_parent_id="parent")
        self.add("parent")
        self.add("spawn")
        self.db.execute("INSERT INTO thread_spawn_edges VALUES ('spawn','child')")
        self.db.commit()
        self.assertFalse(history.organize(self.home, apply=True)["planned"])
        plan = history.organize(self.home, personal=True)
        self.assertEqual(plan["planned"], {"archive": 1, "history": 1, "group": 2})
        self.client.assert_not_called()
        result = history.organize(self.home, personal=True, apply=True)
        self.assertEqual({k for _, k in self.calls}, {"completed", "paused", "pilot", "paginated"})
        self.assertFalse(history.organize(self.home, personal=True)["planned"])
        receipt = Path(result["path"]).read_text()
        self.assertNotIn(str(self.root), receipt)
        self.assertNotIn("never read this", receipt)
        self.db.execute("UPDATE threads SET thread_section_id='new' WHERE id='pilot'")
        self.db.commit()
        self.calls.clear()
        history.organize(self.home, personal=True, undo=result["batch"])
        self.assertEqual({k for _, k in self.calls}, {"completed", "paused", "paginated"})
        self.assertFalse(history.organize(self.home, personal=True, undo=result["batch"])["planned"])

    def test_batch_failures_and_profile_scope(self):
        self.add("error")
        self.add("ok")
        result = history.organize(self.home, personal=True, apply=True)
        self.assertEqual((result["failed"], result["archive"]), (1, 1))
        with self.assertRaises(RunError):
            history.organize(self.home, undo=result["batch"])
        with self.assertRaises(RunError):
            history.organize(self.home, personal=True, undo="../bad")
        self.calls.clear()
        history.organize(self.home, personal=True, undo=result["batch"])
        self.assertEqual(self.calls, [("thread/unarchive", "ok")])
        self.assertEqual(history.organize(self.home, personal=True, limit=1)["planned"], {"archive": 1})
