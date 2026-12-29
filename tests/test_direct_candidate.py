"""One proposed declaration and proof. Only Codex is simulated in the Lean tests."""

import json
from pathlib import Path
import shutil
import time
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import budget
from tenon_runtime.codex import _matches
from tenon_runtime.declarations import block_file, original_layout
from tenon_runtime.recovery import can_recheck
from tenon_runtime.proof import DependencyError, ProofError, ProofProject
from tenon_runtime.protocol import manager_request, new_input
from tenon_runtime.runtime import Agents, Supervisor, _direct_body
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

    def _saved_candidate(self, tactic):
        self.create("item")
        project, db = self.runner.project, self.db
        target = {k: self.action[k] for k in ("workspace", "decl", "header")}
        target["file"] = block_file("Main", target["decl"])
        project.declare("item", target)
        proof = f"have h : n = n := rfl\n  exact {tactic}"
        request = f"\x60\x60\x60lean\n{target['header']}\n  {proof}\n\x60\x60\x60"
        with db.connect(write=True) as conn:
            conn.execute(
                "UPDATE run SET config=json_set(config,'$.request',?,'$.max_turns',1,'$.charged_turns',1)",
                (request,),
            )
        (job,) = db.assign([dict(goal="item", agent="prover:item", workspace="main", instruction="try")])
        base = project.base("item")
        with self.runner._session(job["agent"], job) as session:
            session._save_draft("item", proof, 0, base=base)
        db.job(
            job,
            "rejected",
            f"error: {target['file']}:3:4: Function expected at",
            dict(proof=proof, revision=1, base=base, message="try"),
        )
        db.frontier(project.next())
        db.state("blocked", "本轮已用完 1 次模型调用。")
        return target, proof, request

    def test_source_indentation_only_when_the_entire_declaration_matches(self):
        target, proof, source = self._saved_candidate("h")
        self.assertEqual(original_layout(source, target, proof), "  " + proof)
        for changed in (
            source * 2,
            source.replace("n = n", "n = 0", 1),
            source.replace("  exact", "    exact"),
            source.replace("exact", "apply"),
        ):
            self.assertEqual(original_layout(changed, target, proof), proof)

    def test_recheck_requires_exact_current_proof_and_base(self):
        self._saved_candidate("h")
        db = self.db
        progress = db.info()["progress"]
        with db.connect(write=True) as conn:
            self.assertTrue(can_recheck(conn, db.path, progress))
            for change in (
                "UPDATE drafts SET revision=revision+1",
                "UPDATE drafts SET proof='rfl'",
                "UPDATE drafts SET author='prover:other'",
                "UPDATE jobs SET batch=1",
                "UPDATE jobs SET state='applying'",
                "UPDATE drafts SET base='stale'",
                "UPDATE jobs SET result=json_set(result,'$.base','stale')",
                "UPDATE jobs SET result=json_set(result,'$.modules','bad')",
                "UPDATE run SET config=json_set(config,'$.max_turns',2)",
            ):
                with self.subTest(change=change):
                    conn.execute("SAVEPOINT before_change")
                    conn.execute(change)
                    self.assertFalse(can_recheck(conn, db.path, progress))
                    conn.execute("ROLLBACK TO before_change")

    def test_reserve_trigger_survives_launch_without_refreshing_or_charging(self):
        from tenon_runtime.recovery import budget_candidates

        self._saved_candidate("h")
        db = self.db
        config = db.info()["config"]
        config.update(max_turns=2, min_remaining_percent=15)
        with db.connect(write=True) as conn:
            budget.snapshot(conn, config)
            config["meter"].update(
                windows=[dict(name="primary", remaining=10, minutes=300)], checked=time.time()
            )
            conn.execute("UPDATE run SET config=?", (json.dumps(config),))
            self.assertTrue(can_recheck(conn, db.path, db.info()["progress"]))
        with db.lock():
            db.start(recheck=True)
            with db.connect() as conn:
                self.assertFalse(budget.snapshot(conn)["hit"])
                self.assertIn("item", budget_candidates(conn, db.path, db.info()["progress"]))

    def test_dependency_failure_during_recheck_does_not_request_delivery(self):
        self._saved_candidate("h")
        with (
            self.db.lock(),
            patch.object(ProofProject, "restore_packages", side_effect=DependencyError("offline")),
            patch.object(Supervisor, "_deliver") as deliver,
            patch.object(Agents, "turn", side_effect=AssertionError) as model,
        ):
            self.db.start(recheck=True)
            Supervisor(self.db, launched=True).run()
        self.assertEqual(self.db.info()["state"], "paused")
        deliver.assert_not_called()
        model.assert_not_called()

    @requires_lean
    def test_local_recheck_is_strict_and_uses_no_turns(self):
        for tactic, state in (("h", "completed"), ("False.elim h", "paused")):
            with self.subTest(tactic=tactic):
                self._saved_candidate(tactic)
                db = self.db
                with db.connect() as conn:
                    before = budget.snapshot(conn)
                with db.lock(), patch.object(Agents, "turn", side_effect=AssertionError) as model:
                    db.start(recheck=True)
                    Supervisor(db, launched=True).run()
                model.assert_not_called()
                self.assertEqual(db.info()["state"], state, db.info()["detail"])
                with db.connect() as conn:
                    after = budget.snapshot(conn)
                    self.assertFalse(can_recheck(conn, db.path, db.info()["progress"]))
                for field in ("turns", "max_turns", "tokens", "responses", "api_cents"):
                    self.assertEqual(before[field], after[field])
                events = db.events()
                self.assertFalse(any(e["kind"] == "model_request" for e in events))
                self.assertEqual(any(e["kind"] == "verified" for e in events), state == "completed")
                self.assertEqual(delivery(db)["accepted"], state == "completed")

    @requires_lean
    def test_prepared_reuse_review_requires_actual_contract_and_only_one_receipt(self):
        for mode, expected in (("direct", "paused"), ("prefer", "completed")):
            with self.subTest(mode=mode):
                self.create("item")
                project, db = self.runner.project, self.db
                target = {k: self.action[k] for k in ("workspace", "decl", "header")}
                project.declare("item", dict(target, file=block_file("Main", target["decl"])))
                db.frontier(project.submit("item", "rfl"))
                db.state("paused")
                progress = db.info()["progress"]
                self.assertEqual(progress["state"], "done")
                contract = json.dumps(
                    dict(
                        single=False,
                        sources=[
                            dict(
                                mode=mode,
                                goal="source",
                                decl="Main.source",
                                proof="main#source",
                                header_hash="old",
                            )
                        ],
                    )
                )
                with db.connect(write=True) as conn:
                    self.assertFalse(can_recheck(conn, db.path, progress))
                    # A revised commission can change only its own terms.
                    conn.execute(
                        "UPDATE run SET config=json_set(config,'$.revision_contract',json(?))", (contract,)
                    )
                    conn.execute(
                        "UPDATE events SET data=json_set(data,'$.scope.revision_contract',json(?)) WHERE kind='commission'",
                        (contract,),
                    )
                    conn.execute(
                        "UPDATE events SET data=json_set(data,'$.reuse_review',json('true')) WHERE kind='prepared'"
                    )
                    self.assertTrue(can_recheck(conn, db.path, progress))
                    self.assertFalse(budget.snapshot(conn)["hit"])
                with db.lock(), patch.object(Agents, "turn", side_effect=AssertionError) as model:
                    db.start(recheck=True)
                    Supervisor(db, launched=True).run()
                model.assert_not_called()
                self.assertEqual(db.info()["state"], expected, db.info()["detail"])
                self.assertEqual(delivery(db)["accepted"], expected == "completed")
                if expected == "completed":
                    with db.connect() as conn:
                        self.assertFalse(can_recheck(conn, db.path, progress))
                else:
                    self.assertIn("未直接调用", db.info()["detail"])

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
    def test_direct_candidate_preserves_the_exact_tactic_layout_at_first_submission(self):
        self.create()
        proof = "have h : n = n := by\n    rfl\n  exact h"
        self.runner.config["request"] = f"```lean\n{self.action['header']}\n  {proof}\n```"
        calls = self.execute(dict(message="try", action=dict(self.action, proof=proof)))
        self.assertEqual([c["outcome"] for c in calls if c["tool"] == "proof.submit"], ["success"])
        (draft,) = self.db.rows("SELECT proof FROM drafts WHERE task='problem'")
        self.assertEqual(draft["proof"], "  " + proof)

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
