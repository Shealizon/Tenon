"""Pilot preset conversations use isolated project, chat and catalog databases."""

from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tests.local_workers import spawn

from tenon_runtime import pilot, presets
from tenon_runtime.codex import Codex
from tenon_runtime.state import Journal, RunError, encode


class PilotPresetTests(unittest.TestCase):
    def setUp(self):
        mock_worker = patch.object(pilot, "spawn", spawn)
        mock_worker.start()
        self.addCleanup(mock_worker.stop)
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.verify = self.mock(patch.object(presets, "_verify"))
        self.turn = self.mock(patch.object(Codex, "turn", autospec=True))
        self.mock(patch("tenon_runtime.startup.codex_path", return_value="/mock/codex"))
        self.mock(
            patch(
                "tenon_runtime.budget._query_quota", return_value=([dict(name="primary", remaining=80)], None)
            )
        )
        self.project = self.delivered()
        self.request = dict(run=self.project.id, mode="direct", name="简单预设", goals=["keep"])

    def mock(self, patcher):
        self.addCleanup(patcher.stop)
        return patcher.start()

    def delivered(self):
        """Small sealed receipt readable by both Pilot and the preset export gate."""
        db = Journal.new(self.home)
        db.init(SimpleNamespace(goal="keep"), "local", dict(plan="plan.json", max_agents=1))
        root = db.project / "main"
        state = root / ".tenon"
        (state / "snapshots").mkdir(parents=True)
        goal = dict(kind="claim", statement="恒真命题", children=[], proof="main#keep")
        (db.project / "plan.json").write_text(encode(dict(goals=dict(keep=goal))))
        (db.project / ".proof-project.json").write_text(
            encode(dict(plan="plan.json", goal="keep", workspaces=["main"], targets={}))
        )
        node = dict(
            id="keep",
            kind="lemma",
            lean_decl_name="Main.keep",
            lean_file="Main.lean",
            status="fully_verified",
            header_hash=None,
        )
        files = {
            "Main.lean": "theorem Main.keep : True := trivial\n",
            "lakefile.toml": 'name = "Main"\n',
            ".tenon/nodes.json": encode([node]),
        }
        for name, text in files.items():
            (root / name).write_text(text)
        manifest = encode({k: sha256(v.encode()).hexdigest() for k, v in files.items()})
        digest = sha256(manifest.encode()).hexdigest()
        (state / "snapshots" / digest).write_text(manifest)
        (state / "operations.jsonl").write_text(encode(dict(snapshot=digest)))
        (state / "verifications.jsonl").write_text(
            encode(dict(node_id="keep", run_id=db.id, verifier="lean_kernel", passed=True, has_sorry=False))
        )
        item = dict(
            goal="keep", status="proved", statement=goal["statement"], evidence=dict(proof=goal["proof"])
        )
        (db.path / "delivery.json").write_text(
            encode(dict(id=db.id, state="completed", accepted=True, counts=dict(proved=1), items=[item]))
        )
        db.state("completed")
        return db

    def ask(self, action, **fields):
        return pilot.dispatch(self.home, dict({"action": action, "run": self.project.id}, **fields))

    def start(self, **fields):
        return self.ask("organize", request=self.request, **fields)["thread"]["id"]

    def isolated(self, code, *args):
        cmd = [sys.executable, "-B", "-c", code, str(self.home), self.project.id, *args]
        return json.loads(subprocess.check_output(cmd, cwd=Path(__file__).resolve().parents[1], timeout=10))

    def finish(self, thread, stage="ready"):
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            view = self.ask("read", thread=thread)
            task = view["preset"]
            if task["stage"] in ("ready", "published", "expired", "failed") and view["status"] not in (
                "queued",
                "thinking",
                "streaming",
            ):
                self.assertEqual(task["stage"], stage, task)
                return view
            time.sleep(0.02)
        self.fail(f"Pilot did not finish {thread}")

    def test_parallel_startup_and_idempotent_migration(self):
        with ThreadPoolExecutor(max_workers=5) as pool:
            replies = list(pool.map(lambda _: self.ask("preset_tasks"), range(10)))
        self.assertEqual(replies, [{"tasks": []}] * 10)
        with pilot._store(self.home) as db:
            db.execute("PRAGMA user_version=2")
        self.assertEqual(self.ask("preset_tasks")["tasks"], [])

    def test_background_progress_isolated_history_and_reopen(self):
        entered, release = Event(), Event()

        def verify(*args, progress, **kwargs):
            progress("build", modules=1)
            entered.set()
            self.assertTrue(release.wait(5))

        self.verify.side_effect = verify
        other = self.ask("new")["thread"]["id"]
        try:
            thread = self.start(request_id="once")
            self.assertNotEqual(other, thread)
            self.assertTrue(entered.wait(3))
            running = self.ask("read", thread=thread)
            self.assertEqual(running["thread"]["kind"], "preset")
            self.assertEqual(running["preset"]["stage"], "build")
            (active,) = pilot.dispatch(self.home, dict(action="preset_tasks"))["tasks"]
            self.assertEqual(
                (active["thread"], active["run"], active["stage"]), (thread, self.project.id, "build")
            )
            self.assertEqual(self.start(request_id="once"), thread)
            with self.assertRaises(RunError):
                self.start(thread=thread)
            with self.assertRaises(RunError):
                self.ask("cancel", thread=thread)
            self.assertEqual(self.ask("read", thread=other)["messages"], [])
            self.assertFalse(presets.dispatch(self.home, dict(action="list"))["presets"])
        finally:
            release.set()
        completed = self.finish(thread)
        self.verify.assert_called_once()
        self.turn.assert_not_called()
        entries = {r["id"]: r for r in self.ask("list")["threads"]}
        self.assertEqual(entries[thread]["kind"], "preset")
        self.assertNotIn(other, entries)
        self.assertTrue(
            any(
                m["role"] == "curator" and m.get("card", {}).get("type") == "preset"
                for m in completed["messages"]
            )
        )
        # A second process has neither the background worker nor its Python state.
        code = (
            "import json,sys;from tenon_runtime import pilot;"
            "view=pilot.dispatch(sys.argv[1],dict(action='read',run=sys.argv[2],thread=sys.argv[3]));"
            "print(json.dumps(view))"
        )
        restored = self.isolated(code, thread)
        self.assertEqual(restored["preset"]["result"], completed["preset"]["result"])
        self.assertEqual(restored["messages"], completed["messages"])
        self.ask("seen", thread=thread, key="stale")
        self.assertEqual(self.ask("preset_tasks")["tasks"][0]["stage"], "ready")
        self.ask("seen", thread=thread, key=completed["preset"]["key"])
        self.assertEqual(self.ask("preset_tasks")["tasks"], [])

    def test_interrupted_process_is_reported_once_and_can_be_retried(self):
        # The short-lived process exits while the worker is still verifying.
        thread = self.isolated(
            """
import json, sys, threading
from tenon_runtime import startup, pilot, presets
from tests.local_workers import spawn
pilot.spawn = spawn
startup.codex_path = lambda *a, **kw: '/mock/codex'
entered = threading.Event()
def hold(*args, **kwargs):
    entered.set()
    threading.Event().wait(10)
presets._verify = hold
view = pilot.dispatch(sys.argv[1], dict(action="organize", run=sys.argv[2], request=json.loads(sys.argv[3])))
assert entered.wait(3)
print(json.dumps(view["thread"]["id"]))
""",
            encode(self.request),
        )
        (task,) = self.ask("preset_tasks")["tasks"]
        self.assertEqual(task["stage"], "failed")
        failed = self.finish(thread, "failed")
        self.assertIn("中断", failed["preset"]["error"])
        self.assertEqual(self.ask("read", thread=thread)["messages"], failed["messages"])
        self.verify.assert_not_called()
        self.assertEqual(self.start(thread=thread), thread)
        self.finish(thread)
        self.verify.assert_called_once()

    def test_unchanged_reuse_needs_no_draft_or_publish(self):
        thread = self.start()
        ready = self.finish(thread)["preset"]["result"]
        self.ask("publish", thread=thread, token=ready["token"])
        self.request.pop("name")
        self.request.update(id=ready["id"], base=1)
        thread = self.start()
        task = self.finish(thread, "published")["preset"]
        self.assertTrue(task["result"]["unchanged"])
        self.assertIsNone(task["result"]["token"])
        self.assertEqual(task["result"]["version"], 1)
        with presets._db(self.home) as db:
            self.assertEqual(db.execute("SELECT COUNT(*) FROM drafts").fetchone()[0], 0)
            self.assertEqual(db.execute("SELECT COUNT(*) FROM versions").fetchone()[0], 1)

    def test_duplicate_is_rejected_before_creating_thread(self):
        self.request["name"] = "Test"
        thread = self.start()
        ready = self.finish(thread)["preset"]["result"]
        self.ask("publish", thread=thread, token=ready["token"])
        self.request["name"] = " Ｔｅｓｔ "
        with patch.object(pilot, "_start", side_effect=AssertionError):
            with self.assertRaisesRegex(RunError, "名称已存在"):
                self.start()
        with pilot._store(self.home) as db:
            self.assertEqual(db.execute("SELECT COUNT(*) FROM threads").fetchone()[0], 1)

    def test_historical_result_after_failed_attempt_is_read_only(self):
        thread = self.start()
        first = self.finish(thread)["preset"]["result"]
        self.verify.side_effect = RunError("核验失败")
        self.start(thread=thread)
        view = self.finish(thread, "failed")
        prior = next(m["card"]["preview"] for m in view["messages"] if m.get("card", {}).get("preview"))
        self.assertEqual(prior["selected"], 1)
        self.assertEqual(prior["token"], first["token"])
        self.assertTrue(presets.dispatch(self.home, dict(action="contents", token=prior["token"]))["files"])
        with self.assertRaisesRegex(RunError, "最新整理结果"):
            self.ask("publish", thread=thread, token=prior["token"])

    def test_publish_is_bound_to_project_thread_and_current_draft(self):
        thread = self.start()
        token = self.finish(thread)["preset"]["result"]["token"]
        with self.assertRaises(RunError):
            presets.dispatch(self.home, dict(action="publish", token=token))
        other = self.delivered()
        with self.assertRaises(RunError):
            self.ask("publish", run=other.id, thread=thread, token=token)
        with self.assertRaises(RunError):
            self.ask("publish", thread=self.ask("new")["thread"]["id"], token=token)
        with self.assertRaises(RunError):
            self.ask("publish", thread=thread, token="0" * 64)
        self.assertEqual(self.start(thread=thread), thread)
        fresh = self.finish(thread)["preset"]["result"]["token"]
        self.assertNotEqual(token, fresh)
        with self.assertRaises(RunError):
            self.ask("publish", thread=thread, token=token)
        with self.assertRaises(RunError):
            presets.dispatch(self.home, dict(action="publish", token=token))
        self.assertFalse(presets.dispatch(self.home, dict(action="list"))["presets"])
        for _ in range(2):
            self.ask("publish", thread=thread, token=fresh)
        saved = self.finish(thread, "published")
        (pin,) = presets.dispatch(self.home, dict(action="list"))["presets"]
        self.assertEqual(saved["preset"]["result"]["id"], pin["id"])
        links = [m["card"] for m in saved["messages"] if m.get("card", {}).get("type") == "saved"]
        self.assertEqual([(r["id"], r["version"]) for r in links], [(pin["id"], 1)])
        self.assertEqual(pin["version"], 1)
        self.assertEqual(self.project.info()["state"], "completed")

    def test_publication_rechecks_source_after_background_verification(self):
        thread = self.start()
        token = self.finish(thread)["preset"]["result"]["token"]
        (self.project.project / "main/Main.lean").write_text("-- changed after preparation\n")
        with self.assertRaises(RunError):
            self.ask("publish", thread=thread, token=token)
        self.assertFalse(presets.dispatch(self.home, dict(action="list"))["presets"])

    def test_failure_and_expired_preview_never_publish(self):
        self.verify.side_effect = RunError("试导入失败")
        thread = self.start()
        failed = self.finish(thread, "failed")
        self.assertIn("试导入失败", failed["preset"]["error"])
        self.verify.side_effect = None
        self.assertEqual(self.start(thread=thread), thread)
        token = self.finish(thread)["preset"]["result"]["token"]
        with presets._db(self.home) as db:
            db.execute("UPDATE drafts SET expires=0 WHERE token=?", (token,))
        with self.assertRaises(RunError):
            self.ask("publish", thread=thread, token=token)
        self.finish(thread, "expired")
        self.assertFalse(presets.dispatch(self.home, dict(action="list"))["presets"])
        self.assertEqual(self.verify.call_count, 2)
        self.turn.assert_not_called()

    def test_followup_requires_explicit_confirmation_and_preserves_thread(self):
        thread = self.start()
        original = self.finish(thread)["preset"]["result"]
        instruction = "将分组命名为逻辑基础"
        proposal = dict(message="确认后重新整理", action=dict(kind="revise", instruction=instruction))
        changed = dict(name="简单预设", summary="逻辑工具", sections=[dict(title="逻辑基础", goals=["keep"])])
        self.turn.side_effect = [("pilot", proposal), ("curator", changed)]
        self.ask("send", thread=thread, message=instruction)
        discussion = self.finish(thread)
        message = discussion["messages"][-1]
        self.assertEqual(message["card"]["action"], "revise")
        self.assertEqual(discussion["preset"]["result"], original)
        self.assertNotIn(original["token"], self.turn.call_args.args[1])
        self.turn.assert_called_once()
        self.verify.assert_called_once()
        self.ask("settings", access="read")
        with self.assertRaises(RunError):
            self.ask("organize", thread=thread, at=message["id"])
        self.ask("settings", access="confirm")
        self.ask("organize", thread=thread, at=message["id"])
        revised = self.finish(thread)
        self.assertEqual(revised["preset"]["request"]["goals"], ["keep"])
        self.assertEqual(revised["preset"]["result"]["groups"], {"keep": "逻辑基础"})
        self.assertEqual(self.turn.call_count, 2)
        self.assertIn(instruction, self.turn.call_args.args[1])
        self.assertEqual(self.verify.call_count, 2)
        self.assertNotEqual(revised["preset"]["result"]["token"], original["token"])
        with self.assertRaises(RunError):
            self.ask("organize", thread=thread, at=message["id"])
        self.assertFalse(presets.dispatch(self.home, dict(action="list"))["presets"])

    def test_explicit_reselection_uses_unlocked_scope(self):
        thread = self.start()
        self.finish(thread)
        proposal = dict(message="确认重选", action=dict(kind="reselect", instruction="筛选基础命题"))
        changed = dict(name="简单预设", summary="核心", sections=[dict(title="基础", goals=["keep"])])
        self.turn.side_effect = [("pilot", proposal), ("curator", changed)]
        self.ask("send", thread=thread, message="筛选基础命题")
        msg = self.finish(thread)["messages"][-1]
        self.assertTrue(msg["card"]["params"]["reselect"])
        self.ask("organize", thread=thread, at=msg["id"])
        task = self.finish(thread)["preset"]
        self.assertEqual(task["request"]["mode"], "basic")
        self.assertNotIn("goals", task["request"])

    def test_revision_after_publication_keeps_original_version(self):
        thread = self.start()
        original = self.finish(thread)["preset"]["result"]
        self.ask("publish", thread=thread, token=original["token"])
        suggestion = dict(message="调整简介", action=dict(kind="revise", instruction="简介改为基础命题"))
        changed = dict(name="简单预设", summary="基础命题", sections=[dict(title="逻辑", goals=["keep"])])
        self.turn.side_effect = [("pilot", suggestion), ("curator", changed)]
        self.ask("send", thread=thread, message="调整简介")
        item = self.finish(thread, "published")["messages"][-1]
        self.ask("organize", thread=thread, at=item["id"])
        revised = self.finish(thread)["preset"]["result"]
        self.assertEqual((revised["id"], revised["version"]), (original["id"], 2))
        self.assertEqual(presets.dispatch(self.home, dict(action="list"))["presets"][0]["version"], 1)
        self.ask("publish", thread=thread, token=revised["token"])
        detail = dict(action="detail", id=original["id"])
        self.assertEqual(presets.dispatch(self.home, dict(detail, version=1))["summary"], original["summary"])
        self.assertEqual(presets.dispatch(self.home, detail)["summary"], changed["summary"])
