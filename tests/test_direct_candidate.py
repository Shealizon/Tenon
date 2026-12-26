"""One proposed declaration and proof. Only Codex is simulated in the Lean tests."""

from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.codex import _matches
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import manager_request, new_input
from tenon_runtime.runtime import Supervisor, _direct_body
from tenon_runtime.scope import delivery, materialize
from tenon_runtime.state import Journal, RunError


requires_lean = unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")


class DirectCandidateTests(unittest.TestCase):
    def create(self, *items):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        db = Journal.new(Path(folder.name).resolve())
        source = new_input(
            db.path / "input",
            "For all n : Nat, n = n",
            None,
            None,
            "leanprover/lean4:v4.35.0",
            inventory=bool(items),
        )
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                management="layered",
                context_scope="branch",
                inventory=bool(items),
                owner="llm" if items else "human",
                max_agents=1,
                max_turns=4,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        runner = Supervisor(db)
        runner.project = project
        if items:
            with runner._session("owner") as owner:
                runner.scope = owner.call(
                    "scope.assign",
                    assumptions="given",
                    instruction="prove",
                    items=[dict(goal=k, statement="Claim " + k, start=0, end=0) for k in items],
                )
            materialize(db, project, runner.scope)
        self.db, self.runner = db, runner
        self.goal = items[0] if items else "problem"
        self.action = dict(
            kind="declare_proof",
            goal=self.goal,
            workspace="main",
            library="Main",
            decl="Main.identity",
            header="import Init\ntheorem Main.identity (n : Nat) : n = n := by",
            instruction="Use reflexivity",
            proof="rfl",
        )

    def test_one_unplanned_item_only_and_no_owner_tool(self):
        for keys in [("one",), ("one", "two")]:
            self.create(*keys)
            runner, goal = self.runner, self.goal
            with runner._session("manager:" + goal) as manager, runner._session("owner") as owner:
                ctx = manager.call("task.context", task=goal)
                contexts = {goal: ctx}
                _, schema = manager_request(
                    runner.project.next(early=True), contexts, [], [], [], None, "", mandate=runner.scope
                )
                self.assertEqual(_matches(dict(message="try", action=self.action), schema), len(keys) == 1)
                with self.assertRaises(RunError):
                    runner._act(self.action, "try", contexts, owner)
                if len(keys) == 1:
                    self.db.event("issue_opened", goal=goal, source=goal, detail="check statement")
                with self.assertRaises(RunError):
                    runner._act(self.action, "try", contexts, manager)
                self.assertFalse(runner.project.targets or self.db.pending())

    def test_rejects_invalid_or_unsafe_body_before_fixing_header(self):
        self.create()
        with self.runner._session("manager:problem") as manager:
            contexts = {"problem": manager.call("task.context", task="problem")}
            for change in (
                dict(proof=""),
                dict(proof="sorry"),
                dict(proof="axiom x : False"),
                dict(instruction=""),
                dict(header="def Main.identity : Nat := by"),
            ):
                with self.subTest(change=change), self.assertRaises((ProofError, RunError)):
                    self.runner._act(dict(self.action, **change), "try", contexts, manager)
                self.assertFalse(self.runner.project.targets or self.db.pending())

    def test_unbound_leaf_allowed_but_no_conflict_or_redeclaration(self):
        self.create()
        runner, action = self.runner, self.action
        with runner._session("manager:problem") as manager:
            ctx = manager.call("task.context", task="problem")
            contexts = {"problem": ctx}
            for kind in ("leaf", "group", "definition"):
                task = dict(ctx["task"], kind=kind, action="prove")
                _, schema = manager_request(
                    runner.project.next(early=True), {"problem": dict(ctx, task=task)}, [], [], [], None, ""
                )
                self.assertEqual(_matches(dict(message="try", action=action), schema), kind == "leaf")
            source = runner.project.root / "main" / "Existing.lean"
            source.write_text(action["header"] + "\n  rfl\n")
            with self.assertRaisesRegex(RunError, "冲突"):
                runner._act(action, "try", contexts, manager)
            self.assertFalse(runner.project.targets or self.db.pending())
            source.unlink()
            runner.project.declare(
                "problem",
                dict(workspace="main", file="Main/Fixed.lean", decl=action["decl"], header=action["header"]),
            )
            with self.assertRaises(RunError):
                runner._act(action, "try", contexts, manager)
            self.assertEqual(runner.project.targets["problem"]["file"], "Main/Fixed.lean")
            self.assertFalse(self.db.pending())

    def execute(self, *replies):
        with (
            self.db.lock(),
            patch(
                "tenon_runtime.codex.Codex.turn", side_effect=[("thread", reply) for reply in replies]
            ) as model,
        ):
            self.db.start()
            self.runner.run()
        self.assertEqual(model.call_count, len(replies))
        self.assertTrue(delivery(self.db)["accepted"], self.db.info())
        return [e["data"] for e in self.db.events() if e["kind"] == "tool_call"]

    @requires_lean
    def test_single_manager_turn_still_uses_prover_and_independent_acceptance(self):
        self.create()
        calls = self.execute(dict(message="try", action=self.action))
        self.assertEqual(
            [
                (c["role"], c["tool"])
                for c in calls
                if c["tool"] in {"proof.declare", "task.assign", "proof.edit", "proof.submit", "verify.run"}
            ],
            [
                ("manager", "proof.declare"),
                ("manager", "task.assign"),
                ("prover", "proof.edit"),
                ("prover", "proof.submit"),
                ("verifier", "verify.run"),
            ],
        )
        (event,) = [e["data"] for e in self.db.events() if e["kind"] == "direct_candidate"]
        self.assertEqual(
            (event["actor"], event["submitter"], event["revision"]), ("manager:problem", "prover:problem", 1)
        )
        self.assertEqual(delivery(self.db)["items"][0]["evidence"]["decl"], "Main.identity")

    @requires_lean
    def test_direct_candidate_removes_only_outer_by_and_still_verifies(self):
        self.create()
        proof = "by\n  have h : n = n := by\n    rfl\n  exact h"
        calls = self.execute(dict(message="try", action=dict(self.action, proof=proof)))
        self.assertEqual(
            [c["tool"] for c in calls if c["tool"] in ("proof.submit", "verify.run")],
            ["proof.submit", "verify.run"],
        )
        (draft,) = self.db.rows("SELECT proof FROM drafts WHERE task='problem'")
        self.assertEqual(draft["proof"], "have h : n = n := by\n  rfl\nexact h")

    def test_ambiguous_or_inline_by_is_not_rewritten(self):
        for proof in (
            "by",
            "by rfl",
            "by\n  ",
            "by\nrfl",
            "by -- note\n  rfl",
            "by\n  /- note -/ rfl",
            'by\n  trace "by"\n  rfl',
            "by\n  rfl\nend Main",
            "exact (by rfl)",
        ):
            with self.subTest(proof=proof):
                self.assertEqual(_direct_body(proof), proof)

    @requires_lean
    def test_bad_candidate_fails_lean_and_retries_the_fixed_statement(self):
        self.create("answer")
        calls = self.execute(
            dict(message="try", action=dict(self.action, proof="exact True.intro")),
            dict(message="retry", proof="rfl"),
            dict(message="done"),
        )
        self.assertEqual([c["outcome"] for c in calls if c["tool"] == "proof.submit"], ["failed", "success"])
        self.assertEqual(
            [j["state"] for j in self.db.rows("SELECT state FROM jobs ORDER BY id")], ["rejected", "accepted"]
        )
        self.assertEqual(delivery(self.db)["items"][0]["header"], self.action["header"])
