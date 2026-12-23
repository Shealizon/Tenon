"""Headless checkpoint recovery with a local Codex peer and real Lean checks."""

import json
import os
import shutil
import sys
import unittest
from unittest.mock import patch

if __package__:
    from . import test_budget, test_runtime as runtime
else:
    import test_budget
    import test_runtime as runtime


# Make the existing peer's thread store profile-scoped, like app-server.
PEER = runtime.PEER.replace(
    '        if name == "thread/start":',
    """
        import os
        profile = Path(os.environ["CODEX_HOME"])
        assert profile.parent == Path(__file__).parent / "home" / "codex"
        assert not ({"OPENAI_API_KEY", "CODEX_API_KEY"} & os.environ.keys())
        assert 'cli_auth_credentials_store="file"' in sys.argv
        history = profile / origin
        with (profile / "rpc").open("a") as f:
            print(name, file=f)
        if name != "thread/start" and not history.is_file():
            emit(id=m["id"], error={"code": -32600, "message": "thread not loaded: " + args["threadId"]})
            continue
        if name == "thread/start":""",
).replace('(cwd / "id")', "history")


@unittest.skipUnless(
    os.name != "nt" and shutil.which("lean") and shutil.which("lake"), "requires Lean and an executable peer"
)
class IsolatedResume(unittest.TestCase):
    cli = runtime.RuntimeTests.cli
    start = runtime.RuntimeTests.start

    def setUp(self):
        runtime.RuntimeTests.setUp(self)
        self.peer.write_text(f"#!{sys.executable}\n" + PEER)
        self.personal = self.folder / "personal"
        self.personal.mkdir()
        self.profile = self.home / "codex" / "default"
        env = patch.dict(
            os.environ, CODEX_HOME=str(self.personal), OPENAI_API_KEY="personal", CODEX_API_KEY="personal"
        )
        env.start()
        self.addCleanup(env.stop)

    def checkpoint(self):
        db = self.start("--max-turns", "1", "--max-agents", "1")
        self.assertEqual(self.cli("resume", "--wait", code=1)["state"], "blocked")
        self.assertEqual(self.cli("review")["counts"], {"rejected": 1, "assigned": 1})
        [history] = self.profile.glob("tenon_*")
        return db, history

    def finish(self, db):
        # A failed thread lookup must not spend the last model request.
        result = self.cli("resume", "--extra-turns", "1", "--wait")
        self.assertEqual(result["state"], "completed")
        self.assertEqual(result["config"]["charged_turns"], 2)
        self.assertEqual(self.cli("review")["counts"], {"rejected": 1, "accepted": 1})
        self.assertIn("rfl", (db.project / "main/Demo/Main.lean").read_text())
        return (self.profile / "rpc").read_text().splitlines()

    def test_resume_same_thread(self):
        self.profile = self.home / "codex" / ("a" * 32)
        self.profile.mkdir(parents=True, mode=0o700)
        auth = self.profile / "auth.json"
        auth.write_text('{"tokens":"TENON_ONLY"}')
        auth.chmod(0o600)
        state = dict(version=1, connections=[], defaults={}, codex_profile=self.profile.name)
        (self.home / "connections.json").write_text(json.dumps(state))
        db, history = self.checkpoint()
        before = history.read_text()
        self.assertEqual(self.finish(db), ["thread/start", "thread/read", "thread/resume"])
        self.assertEqual(history.read_text(), before)
        self.assertEqual(list(self.personal.iterdir()), [])

    def test_rebuild_missing_thread_from_checkpoint(self):
        db, history = self.checkpoint()
        # Simulate a pre-isolation checkpoint whose rollout exists only in the desktop profile.
        legacy = history.rename(self.personal / history.name)
        before = legacy.read_text()
        self.assertEqual(self.finish(db), ["thread/start", "thread/read", "thread/start"])
        self.assertNotEqual(history.read_text(), before)
        self.assertEqual(legacy.read_text(), before)
        [prompts] = (db.path / "sessions").rglob("inputs")
        initial, rebuilt = map(json.loads, prompts.read_text().splitlines())
        self.assertNotIn("exact Nat.succ", initial)
        self.assertIn('"assignment":', rebuilt)
        self.assertIn("exact Nat.succ", rebuilt)
        self.assertIn("Demo.addZero", rebuilt)


class ThreadLookupBudget(unittest.TestCase):
    setUp = test_budget.BudgetTests.setUp

    def test_only_unstarted_lookup_can_refund_once(self):
        for local, started, charge in ((True, False, 0), (True, True, 1), (False, False, 1)):
            with self.subTest(local=local, started=started):
                before = self.db.info()["config"].get("charged_turns", 0)
                self.db.begin_turn("manager", "plan")
                if started:
                    self.db.event("turn_started", "manager")
                for _ in range(2):
                    self.db.event("request_rejected", "manager", category="thread_missing", local=local)
                self.db.end_turn("manager", 1, False)
                self.assertEqual(self.db.info()["config"]["charged_turns"], before + charge)
