"""Exercise local commission versioning with no model, no inherited verdict."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime import commission, recovery, revisions, scope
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
