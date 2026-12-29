"""A failed optional declaration must not close the dependency tree."""

import json
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime.conditional import PremiseTimeout
from tenon_runtime.proof import ProofError
from tenon_runtime.scope import layered_frontier, management_log

if __package__:
    from . import test_mode_policy as policy
else:
    import test_mode_policy as policy


TIMEOUT = "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"


class CompositionDeferTests(unittest.TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def frontier(self):
        report = self.sup._next()
        return [
            t["id"]
            for t in layered_frontier(
                self.db, self.sup.project, report, self.db.pending(), self.db.conditions(), set()
            )
        ]

    def propose(self, *actions):
        (job,) = self.db.assign([self.assignment])
        responses = [dict(message="test", proof=action) for action in actions]
        with patch.object(self.sup.agents, "turn", side_effect=responses):
            self.sup._propose(job)
        (result,) = self.db.pending()
        return result

    def test_real_child_commit_wakes_parent_for_formal_composition(self):
        self.sup.policy = policy.Policy("auto", 4, "economy")
        self.sup.config["mode"] = "economy"
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=?", (json.dumps(self.sup.config),))
        steps = []

        def client(name, slot, proof, model):
            def reply(prompt, schema, **options):
                goal = name.split(":")[1]
                steps.append(name)
                if not proof:
                    return name, dict(
                        message="dispatch",
                        action=dict(kind="dispatch", jobs=[dict(goal=goal, instruction="use inputs")]),
                    )
                return name, dict(message="candidate", proof="rfl" if goal == "child" else "exact Main.seed")

            return SimpleNamespace(turn=reply)

        with (
            self.db.lock(),
            patch.object(self.sup.agents, "_client", client),
            patch(
                "tenon_runtime.proof.ProofProject.check_conditional", side_effect=PremiseTimeout(TIMEOUT)
            ) as check,
        ):
            self.db.start()
            self.sup.run()
        self.assertEqual(self.db.info()["state"], "completed", self.db.info()["detail"])
        self.assertEqual(check.call_count, 1)
        self.assertEqual(
            [s for s in steps if s.startswith("prover:")],
            ["prover:problem", "prover:child", "prover:problem"],
        )

    def test_failed_overlay_releases_children_and_keeps_unverified_draft_across_resume(self):
        self.assertEqual(self.frontier(), ["problem"])
        job = self.propose(dict(kind="proof.try_submit", proof="exact Main.seed"))
        with patch.object(self.sup.project, "check_conditional", side_effect=PremiseTimeout(TIMEOUT)):
            self.sup._conditional(job, ["child"])
        self.assertFalse(self.db.conditions() or self.db.pending() or management_log(self.db)[1])
        (saved,) = self.db.rows("SELECT revision,proof FROM drafts")
        self.assertEqual(saved, dict(revision=1, proof="exact Main.seed"))
        self.assertEqual(self.frontier(), ["child"])
        self.sup = self.reopen()
        self.assertEqual(self.frontier(), ["child"])
        self.assertFalse(
            self.db.rows("SELECT id FROM events WHERE kind IN ('accepted','conditional','rejected')")
        )
        self.assertEqual(management_log(self.db)[0]["problem"]["status"], "waiting")
        self.sup.project.targets["child"]["header"] += " "
        self.assertEqual(self.frontier(), ["problem"])

    def test_doctor_defers_only_a_conditional_parent_and_never_discards_a_job(self):
        self.assertFalse(self.sup._defer_composition("child", "not a parent"))
        self.assertTrue(self.sup._defer_composition("problem", "wait for actual imports"))
        self.assertEqual(self.frontier(), ["child"])
        self.assertFalse(self.sup._awaiting_imports(dict(id="problem", action="compose")))
        job = self.propose("exact Main.seed")
        self.assertFalse(self.sup._defer_composition("problem", "late suggestion"))
        self.assertIn("problem", self.frontier())
        self.assertEqual(self.db.pending()[0]["id"], job["id"])

    def test_multiple_deferred_levels_leave_only_the_leaf_ready(self):
        self.assertTrue(self.sup._defer_composition("problem", "wait"))
        leaf = dict(
            workspace="main",
            file="Main/Leaf.lean",
            decl="Main.leaf",
            header="import Init\ntheorem Main.leaf : (0 : Nat) = 0 := by",
        )
        self.sup.project.route(
            "child",
            "use leaf",
            [dict(id="leaf", kind="leaf", statement="leaf", target=leaf)],
            steps=[],
            reason="refine",
        )
        self.assertEqual(self.frontier(), ["child"])
        self.assertTrue(self.sup._defer_composition("child", "wait"))
        self.assertEqual(self.frontier(), ["leaf"])
        self.sup = self.reopen()
        for _ in range(3):
            self.assertEqual(self.frontier(), ["leaf"])
        self.assertFalse(self.db.pending() or self.db.conditions())

    def test_scoped_statement_handoff_is_not_a_proof_or_an_amendment(self):
        from tenon_runtime.scope import manager_context

        self.frontier()
        before = self.sup.project.plan.read_bytes()
        for message in ("check the statement", "check  the statement"):
            job = self.propose(dict(kind="task.propose", message=message, category="statement"))
            self.assertEqual(job["result"]["outcome"], "statement")
            self.sup._conditional(job, ["child"])
            self.assertFalse(self.db.conditions() or self.db.pending())
            manager = manager_context(self.db, self.sup.project, "problem")
            (issue,) = manager["issues"]
            self.assertEqual(issue["category"], "statement")
            self.assertIn("用户确认", issue["guidance"])
            self.assertFalse(manager_context(self.db, self.sup.project, "child")["issues"])
            self.sup = self.reopen()
        self.assertEqual(self.sup.project.plan.read_bytes(), before)
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='proposal'")), 1)

    def test_user_text_and_body_errors_cannot_manufacture_a_deferred_job(self):
        job = self.propose(dict(kind="task.propose", message=TIMEOUT))
        self.sup._conditional(job, ["child"])
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='composition_deferred'"))
        self.assertTrue(management_log(self.db)[1])

    def test_ordinary_rejection_still_retries_prover(self):
        job = self.propose("exact Main.seed")
        with patch.object(self.sup.project, "check_conditional", side_effect=ProofError(TIMEOUT)):
            self.sup._conditional(job, ["child"])
        (retry,) = self.db.pending()
        self.assertEqual(retry["state"], "assigned")
        self.assertEqual(retry["goal"], "problem")
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='composition_deferred'"))

    def test_preflight_timeout_waits_for_real_imports_without_replanning_or_a_model_turn(self):
        (job,) = self.db.assign([self.assignment])
        error = dict(line=2, column=24, severity="error", message=TIMEOUT)
        with (
            patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=[error])),
            patch.object(self.sup.agents, "turn", side_effect=AssertionError("unexpected model call")),
        ):
            self.sup._propose(dict(job, imports_repaired=True))
        (pending,) = self.db.pending()
        self.assertEqual(pending["result"]["outcome"], "premise_timeout")
        self.assertEqual(pending["result"]["incident"]["error"], TIMEOUT)
        self.sup._conditional(pending, ["child"])
        self.assertFalse(self.db.conditions())
        self.assertEqual(self.frontier(), ["child"])
        self.sup = self.reopen()
        self.assertEqual(self.frontier(), ["child"])

    def test_handoff_with_real_header_diagnostic_waits_for_imports(self):
        error = dict(line=2, severity="error", message=TIMEOUT)
        with patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=[error])):
            job = self.propose(
                dict(kind="proof.edit", proof="exact Main.seed", check=True),
                dict(kind="task.propose", message="Cannot elaborate the overlay"),
            )
        self.assertEqual(job["result"]["outcome"], "premise_timeout")
        self.sup._conditional(job, ["child"])
        self.assertEqual(self.frontier(), ["child"])

    def test_repeated_header_timeout_keeps_draft_out_of_evidence(self):
        error = dict(line=2, severity="error", message=TIMEOUT)
        with patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=[error])):
            job = self.propose(
                dict(kind="proof.edit", proof="exact Main.seed", check=True), dict(kind="lean.check")
            )
        self.sup._conditional(job, ["child"])
        self.assertEqual(self.frontier(), ["child"])
        self.assertFalse(self.db.conditions())
        self.assertEqual(
            json.loads(self.db.rows("SELECT result FROM jobs")[0]["result"])["outcome"], "premise_timeout"
        )

    def test_repeated_header_error_goes_to_manager(self):
        error = dict(line=2, severity="error", message="Unknown constant in the premise")
        with patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=[error])):
            job = self.propose(
                dict(kind="proof.edit", proof="exact Main.seed", check=True), dict(kind="lean.check")
            )
        self.assertEqual(job["result"]["outcome"], "interface")
        self.sup._conditional(job, ["child"])
        self.assertTrue(management_log(self.db)[1])

    def test_flash_partial_edits_follow_the_checked_version_and_real_premise_gate(self):
        prefix = "-- " + "long draft " * 200 + "\n"

        def edit(revision, before):
            return dict(
                kind="proof.edit", revision=revision, changes=[dict(old=before, new="exact Main.seed")]
            )

        with patch("tenon_runtime.runtime.flash.selected", return_value=True):
            job = self.propose(
                dict(kind="proof.edit", proof=prefix + "rfl", check=False),
                edit(0, "rfl"),
                edit(1, "absent"),
                edit(1, "rfl"),
                dict(kind="proof.submit"),
            )
        (saved,) = self.db.rows("SELECT revision, proof FROM drafts WHERE task='problem'")
        self.assertEqual(saved["revision"], 2)
        self.assertEqual(saved["proof"], prefix + "exact Main.seed")
        self.assertEqual(job["result"]["proof"], saved["proof"])
        self.assertFalse(self.db.conditions())
        self.sup._conditional(job, ["child"])
        self.assertTrue(self.db.conditions())

    def test_flash_asks_manager_about_unused_premise_without_accepting_or_cutting_it(self):
        job = self.propose("rfl")
        with patch("tenon_runtime.runtime.flash.selected", return_value=True):
            self.sup._conditional(job, ["child"])
        self.assertFalse(self.db.pending())
        self.assertFalse(self.db.conditions())
        self.assertEqual(self.sup.project.premises("problem"), ["child"])
        (issue,) = management_log(self.db)[1]
        self.assertIn("证明未实际使用 child。请复核依赖是否必要", issue["detail"])
        self.assertEqual(self.db.rows("SELECT state FROM jobs")[0]["state"], "rejected")

    def test_unused_premise_does_not_change_other_models_retry_policy(self):
        job = self.propose("rfl")
        self.sup._conditional(job, ["child"])
        self.assertEqual(self.db.pending()[0]["state"], "assigned")
        self.assertFalse(management_log(self.db)[1])

    def test_tactic_failure_before_keyword_timeout_does_not_retire_the_proof(self):
        errors = [
            dict(line=5, column=3, severity="error", message="rewrite failed"),
            dict(line=2, column=1, severity="error", message=TIMEOUT),
        ]
        with patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=errors)):
            job = self.propose(
                dict(kind="proof.edit", proof="rw [Main.seed]", check=True),
                dict(kind="task.propose", message="rewrite failed"),
            )
        self.assertEqual(job["result"]["outcome"], "handoff")
        self.sup._conditional(job, ["child"])
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='composition_deferred'"))
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='composition_deferred'"))

    def test_body_timeout_goes_to_manager(self):
        error = dict(line=20, severity="error", message=TIMEOUT + "\n\n⊢ True")
        with patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=False, diagnostics=[error])):
            job = self.propose(
                dict(kind="proof.edit", proof="exact Main.seed", check=True),
                dict(kind="task.propose", message=TIMEOUT),
            )
        self.assertEqual(job["result"]["outcome"], "handoff")
        self.sup._conditional(job, ["child"])
        self.assertTrue(management_log(self.db)[1])
