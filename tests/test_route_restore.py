"""Only an explicit route may reattach an archived, unchanged interface."""

from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from tenon.plan import Plan
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.session import Session
from tenon_runtime.state import Journal, RunError


def child(key):
    return dict(
        id=key,
        statement=key,
        target=dict(
            workspace="main",
            file=f"Main/{key}.lean",
            decl=f"Main.{key}",
            header=f"import Init\ntheorem Main.{key} (n : Nat) : n = n := by",
        ),
    )


class RouteRestoreTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.p = p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=15,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        p.route("problem", "pair", [child("left"), child("right")], steps=[])
        p.route("left", "first", [child("old")], steps=[])

    def detach(self):
        self.p.route("left", "second", [], steps=[], reason="replace")
        self.p = ProofProject.open(self.db.project)
        return Session._internal(self.db, self.p, "manager:right")

    def test_read_only_interface_then_explicit_restore_subtree(self):
        self.p.route("old", "first", [child("leaf")], steps=[])
        old = self.p.targets["old"]
        with self.detach() as manager:
            info = manager.call("task.context", task="old", view="interfaces")
            self.assertEqual(list(info["interfaces"]), ["old"])
            self.assertEqual(info["interfaces"]["old"]["reuse"], "detached")
            self.assertEqual(info["interfaces"]["old"]["header"], old["header"])
            self.assertEqual(info["interfaces"]["old"]["dependencies"], ["leaf"])
            for tool in ("plan.show", "task.context", "proof.read"):
                with self.assertRaises(RunError):
                    manager.call(tool, task="old")
            with self.assertRaisesRegex(ProofError, "reuse"):
                manager.call("plan.route", task="right", via="replace", children=[child("old")], steps=[])
            self.assertNotIn("old", self.p.show()["goals"])
            route = manager.call("plan.route", task="right", via="reuse", children=["old"], steps=[])
            self.assertEqual(route["restored"], ["leaf", "old"])
            self.assertEqual(self.p.targets["old"], old)
            self.assertIn("import Main.old", self.p.targets["right"]["header"])
            update = manager.call("task.context", task="old", view="interfaces", since=info["version"])
            self.assertTrue(update["delta"])
            self.assertEqual(update["interfaces"]["old"]["reuse"], "premise")
            self.assertEqual(update["interfaces"]["leaf"]["reuse"], "premise")
            self.assertFalse(self.db.conditions())
            self.assertEqual(Plan.load(self.p.plan).states["old"], "waiting")

    def test_stale_manager_and_other_project_scope_cannot_read_or_use(self):
        with self.detach() as manager:
            with Session._cli(self.db) as owner:
                with self.assertRaises(RunError):
                    owner.call("task.context", task="old", view="interfaces")
            with Session._internal(self.db, self.p, "manager:old") as stale:
                with self.assertRaises(RunError):
                    stale.call("task.context", task="old", view="interfaces")
            self.p.goal = "right"
            for key in ("unknown", "old"):
                with self.assertRaises(RunError):
                    manager.call("task.context", task=key, view="interfaces")
                with self.assertRaises(RunError):
                    manager.call("plan.route", task="right", via="attach", children=[key], steps=[])
            with self.assertRaises(ProofError):
                self.p.route("right", "attach", ["old"], steps=[])

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_restore_reuses_verified_child_without_reviving_condition(self):
        p = self.p
        p.route("old", "first", [child("leaf")], steps=[])
        with Session._internal(self.db, p, "manager:old") as manager:
            (job,) = manager._assign_batch(
                [dict(goal="old", workspace="main", agent="prover:old", instruction="use leaf")]
            )
        self.db.job(job, "conditional", result=dict(premises=["leaf"]))
        p.submit("leaf", "rfl")
        with Session._internal(self.db, p, "manager:left") as manager:
            manager.call("plan.route", task="left", via="direct", children=[], steps=[], reason="replace")
        with Session._internal(self.db, p, "manager:right") as manager:
            manager.call("plan.route", task="right", via="reuse", children=["old"], steps=[])
        self.assertFalse(self.db.conditions())
        plan = Plan.load(p.plan)
        self.assertEqual(plan.states["leaf"], "done")
        self.assertEqual(plan.states["old"], "compose")
        with self.assertRaises(ProofError):
            p.submit("old", "rfl")
        p.submit("old", "exact Main.leaf n")
        self.assertEqual(Plan.load(p.plan).states["old"], "done")

    def test_reattach_cannot_form_cycle_or_override_declaration(self):
        self.p.route("old", "link", ["right"], steps=[])
        with self.detach() as manager:
            before = self.p.plan.read_bytes()
            with self.assertRaisesRegex(ProofError, "循环"):
                manager.call("plan.route", task="right", via="cycle", children=["old"], steps=[])
            replacement = child("other")
            replacement["target"] = child("old")["target"]
            with self.assertRaises(ProofError):
                manager.call("plan.route", task="right", via="duplicate", children=[replacement], steps=[])
            self.assertEqual(self.p.plan.read_bytes(), before)

    def test_blocked_interface_is_readable_but_not_restorable(self):
        Plan.load(self.p.plan).change("old", "block", "invalid").save()
        with self.detach() as manager:
            row = manager.call("task.context", task="old", view="interfaces")["interfaces"]["old"]
            self.assertEqual(row["reuse"], "unavailable")
            with self.assertRaisesRegex(ProofError, "受阻"):
                manager.call("plan.route", task="right", via="reuse", children=["old"], steps=[])
            self.assertNotIn("old", self.p.show()["goals"])
