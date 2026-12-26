"""Exercise local commission versioning with no model, no inherited verdict."""

from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime import checkpoints, commission, recovery, revisions, scope
from tenon_runtime.monitor_data import snapshot
from tenon_runtime.proof import ProofProject
from tenon_runtime.state import Journal, RunError


class RevisionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        run = commission.create(
            self.home, dict(problem="Original", system_env="basic", budget={"max_turns": 75})
        )
        self.db = Journal.select(self.home, run["id"])
        self.assign("first", "second")
        self.args = dict(action="revise", version=1, state="paused", problem="New goals")

    def api(self, **data):
        return revisions.dispatch(self.home, dict(data, run=self.db.id))

    def assign(self, *keys):
        p = ProofProject.open(self.db.project)
        items = [dict(goal=k, statement="Claim " + k, start=0, end=0) for k in keys]
        scope.materialize(
            self.db,
            p,
            scope.assign(self.db, p, "owner", items=items, assumptions="given", instruction="prove"),
        )
        scope.materialize(self.db, p, scope.mandate(self.db))

    def test_regenerate_and_history(self):
        self.assertTrue(self.api()["can_edit"])
        self.api(**self.args)
        v = self.api(action="view", version=1)
        self.assertEqual(v["problem"], "Original")
        self.assertEqual([n["goal"] for n in v["nodes"]], ["first", "second"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertIsNone(scope.mandate(self.db))
        self.assertEqual(self.db.info()["config"]["max_turns"], 75)
        snap = snapshot(self.home, self.db.id, interactive=True)
        self.assertFalse(snap["can_edit"])
        self.assertEqual(snap["revision"], 2)
        self.assertIn("New goals", snap["statement"])
        self.assertEqual(list(snap["goals"]), [self.db.info()["goal"]])
        with self.assertRaises(RunError):
            self.api(**self.args)
        self.assign("second")
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.api(action="revise", version=2, state="paused", problem="Third")
        self.assertEqual(len(self.api()["history"]), 2)
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_append_selected_only(self):
        self.api(**self.args, keep=["second"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        with self.assertRaises(RunError):
            self.assign("second")
        self.assign("third")
        p = Plan.load(self.db.project / "plan.json")
        self.assertEqual(p.goals[p.root]["children"], ["second", "third"])
        self.assertNotIn("first", p.goals)
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_editable_states_and_stale_update(self):
        for state in ("paused", "blocked", "failed", "completed", "stopped", "running"):
            with self.db.connect(write=True) as conn:
                conn.execute("UPDATE run SET state=?", (state,))
            self.assertEqual(self.api()["can_edit"], state != "running")
        with self.assertRaises(RunError):
            self.api(**dict(self.args, state="running"))
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET state='paused'")
        with self.assertRaisesRegex(RunError, "更新"):
            self.api(**self.args, updated="stale")
        self.assertEqual(self.api()["version"], 1)

    def test_guarded_input_and_replanning(self):
        for bad in (
            "",
            " \n",
            "x" * 100001,
            "a\0",
            "[[claim:other/x]]",
            "[[claim:missing]]",
            "[[claim:first]]",
        ):
            with self.subTest(bad=bad[:16]), self.assertRaises(RunError):
                self.api(**dict(self.args, problem=bad))
        for extra in (
            dict(keep=["second", "second"]),
            dict(keep="first"),
            dict(reuse={"first": "direct"}),
            dict(single=1),
            dict(single=True, keep=["first"]),
            dict(reuse={"first": "always"}),
        ):
            with self.assertRaises(RunError):
                self.api(**self.args, **extra)
        same = dict(self.args, problem="Original")
        with self.assertRaisesRegex(RunError, "没有变化"):
            self.api(**same, keep=["first", "second"])
        with self.assertRaisesRegex(RunError, "重新规划"):
            self.api(**same, keep=["second"])
        self.assertEqual(self.api()["version"], 1)
        self.api(**same, keep=["second"], rebuild=True)
        self.assign()
        self.assertEqual([i["goal"] for i in self.api()["items"]], ["second"])
        text = "若 $x > 0$，check x² ≥ 0\n<code>ignored()</code>"
        self.api(**dict(self.args, version=2, problem=text))
        self.assertEqual(self.api()["problem"], text)
        self.assertEqual(self.api()["usage"], dict(requests=0, limit=75))

    def test_missing_old_receipt_and_colliding_archive(self):
        first = self.db.path / "revisions/v1"
        first.mkdir(parents=True)
        (first / "history.json").write_text("foreign", encoding="utf-8")
        result = self.api(**self.args)
        self.assertEqual(result["previous"]["archive"], "-" + result["previous"]["checkpoint"])
        self.assertEqual((first / "history.json").read_text(encoding="utf-8"), "foreign")
        self.assertEqual(self.api(action="view", version=1)["problem"], "Original")
        self.assertEqual(snapshot(self.home, self.db.id, interactive=True)["revision_requests_start"], 0)

    def test_restore_keeps_version_history_without_sessions(self):
        (self.db.path / "sessions").mkdir(exist_ok=True)
        (self.db.path / "sessions" / "old.txt").write_text("unused", encoding="utf-8")
        (self.db.path / "delivery.json").write_text(
            '{"accepted":false,"counts":{"pending":2}}', encoding="utf-8"
        )
        self.api(**self.args)
        self.assign("renamed")
        self.api(**dict(self.args, version=2, problem="Third"))
        self.assign("next")
        saved = checkpoints.checkpoint(self.db)
        restored = checkpoints.restore(self.home, self.db.id, saved["checkpoint"])
        db = Journal.select(self.home, restored["id"])
        for v, problem in enumerate(["Original", "New goals"], 1):
            history = revisions.dispatch(self.home, dict(run=db.id, action="view", version=v))
            self.assertEqual(history["problem"], problem)
            if v == 1:
                self.assertFalse(history["delivery"]["accepted"])
        self.assertFalse((db.path / "revisions/v1/sessions").exists())
        self.assertEqual(self.api()["version"], 3)
        self.assertTrue(recovery.inspect_run(db)["ok"])
        for path in (
            "revisions/v0/history.json",
            "revisions/v1/sessions/key",
            "revisions/v2-../delivery.json",
            "revisions/v1/../../../a",
            "revisions/v1/extra.json",
        ):
            self.assertIsNone(checkpoints._ARCHIVE.fullmatch(path))

    def test_interrupted_retained_append(self):
        self.api(**self.args, keep=["first"])
        project = ProofProject.open(self.db.project)
        data = scope.assign(
            self.db,
            project,
            "owner",
            items=[dict(goal="added", statement="New", start=0, end=0)],
            assumptions="none",
            instruction="prove",
        )
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        for _ in range(2):
            scope.materialize(self.db, project, data)
        self.assertEqual(Plan.load(project.plan).goals[project.goal]["children"], ["first", "added"])
        for kind in ("commission", "scope_materialized"):
            self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind=?", (kind,))), 1)

    def test_stale_client_cannot_write_after_revision(self):
        from tenon_runtime import Session

        with Session.open(self.db.id, home=self.home) as old:
            self.api(**self.args)
            with self.assertRaisesRegex(RunError, "版本已变更"):
                old.call("role.grant", name="local", grant="manager")
        self.assertEqual(self.api()["version"], 2)
        self.assertIsNone(scope.mandate(self.db))
        with Session.open(self.db.id, home=self.home) as new:
            new.call("role.grant", name="local", grant="manager")

    def test_process_exit_either_side_of_commit(self):
        script = """
import os,sys,json
from tenon_runtime import revisions
from tenon_runtime.proof import ProofProject
from pathlib import Path
def crash(*args,**kwargs):
    os._exit(42)
if sys.argv[3]=='before':
    ProofProject.next=crash
else:
    revisions._finish=crash
revisions.dispatch(Path(sys.argv[1]),json.loads(sys.argv[2]))
"""
        for side in ("before", "after"):
            result = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-c",
                    script,
                    str(self.home),
                    json.dumps(dict(self.args, run=self.db.id)),
                    side,
                ],
                timeout=20,
            )
            self.assertEqual(result.returncode, 42)
            self.assertTrue((self.db.path / "revision.pending").exists())
            snap = snapshot(self.home, self.db.id, interactive=True)
            self.assertFalse((self.db.path / "revision.pending").exists())
            self.assertEqual(snap["revision"], 1 if side == "before" else 2)
            self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertEqual(len(self.api()["history"]), 1)
        self.assertEqual(self.api(action="view", version=1)["problem"], "Original")

    def test_disk_full_and_denied_move_leave_old_state_intact(self):
        import errno

        old = self.api()
        delivery = self.db.path / "delivery.md"
        delivery.write_text("old", encoding="utf-8")
        real = revisions.write

        def fail(file, text):
            if file.name == "history.json":
                raise OSError(errno.ENOSPC, "full")
            real(file, text)

        with patch.object(revisions, "write", side_effect=fail), self.assertRaises(OSError):
            self.api(**self.args)
        self.assertEqual(self.api(), old)
        self.assertEqual(delivery.read_text(encoding="utf-8"), "old")
        original = Path.rename

        def denied(path, target):
            if path == delivery:
                raise PermissionError("denied")
            return original(path, target)

        with patch.object(Path, "rename", denied), self.assertRaises(PermissionError):
            self.api(**self.args)
        self.assertEqual(self.api(), old)
        self.assertFalse((self.db.path / "revision.pending").exists())
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_ambiguous_history_and_live_project_are_separate(self):
        from tenon_runtime.state import encode

        config = dict(self.db.info()["config"], prior_proofs={"a#old": "A.old", "b#old": "B.old"})
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(config),))
        self.assertFalse(self.api()["candidates"])
        with self.assertRaisesRegex(RunError, "唯一"):
            self.api(**self.args, reuse={"old": "required"})
        other = commission.create(self.home, dict(problem="Other", system_env="basic"))
        active = Journal.select(self.home, other["id"])
        with active.lock():
            active.start()
            before = active.info()
            self.api(**self.args)
            self.assertEqual(active.info(), before)

    def test_reused_id_cannot_inherit_an_old_citation(self):
        from tenon_runtime import references

        def ref(action, **kw):
            return references.dispatch(self.home, dict(action=action, run=self.db.id, **kw))

        doc = ref("upload", file={"name": "source.md", "content": "Original"})
        ref("cite", id=doc["id"], goal="first", line=1)
        self.api(**self.args)
        self.assign("first")
        self.assertFalse(ref("detail", id=doc["id"])["citations"])
        self.assertEqual(self.api(action="view", version=1)["citations"][0]["goal"], "first")

    def test_rollback_and_guards(self):
        info = self.db.info()
        with self.db.lock(), self.assertRaises(RunError):
            self.api(**self.args)
        with self.assertRaises(RunError):
            self.api(**self.args, keep=["missing"])
        with (
            patch.object(ProofProject, "next", side_effect=RuntimeError("interrupted")),
            self.assertRaises(RuntimeError),
        ):
            self.api(**self.args)
        self.assertEqual(self.db.info()["config"], info["config"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertEqual(len(self.api()["items"]), 2)
        self.assertFalse((self.db.path / "revisions/v1").exists())
        self.api(**self.args)
        with self.db.connect(write=True) as db:
            db.execute("UPDATE events SET data='{}' WHERE kind='prepared'")
        self.assertFalse(recovery.inspect_run(self.db)["ok"])
