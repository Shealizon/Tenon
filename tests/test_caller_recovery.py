"""Offline recovery of joint proofs interrupted by a failed downstream call."""

import unittest
from unittest.mock import patch

from tenon_runtime.proof import CallerError
from tenon_runtime.proof_batch import ProofBatch
from tenon_runtime.runtime import Halt
from tenon_runtime.scope import latest

if __package__:
    from . import test_mode_policy as policy
else:
    import test_mode_policy as policy


class CallerRecoveryTests(unittest.TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        jobs = self.db.assign([dict(self.assignment, goal="child", agent="prover:child"), self.assignment])
        batch = ProofBatch(self.sup, jobs)
        for job, proof in zip(jobs, ("rfl", "exact Main.seed")):
            key = job["goal"]
            with self.sup._session(job["agent"], job) as session:
                session._save_draft(key, proof, 0, base=self.sup.project.base(key))
                batch.drafts[key] = dict(session._saved(key), stale=False)
        batch._deliver("test", jobs)
        self.original = self.db.pending()
        self.fail_caller()
        self.failed = latest(self.db, "checkpoint_verified")
        self.assertEqual(self.failed["error_type"], "CallerError")
        self.assertEqual([j["state"] for j in self.db.pending()], ["assigned", "assigned"])
        self.sup = self.reopen()

    def fail_caller(self):
        failure = CallerError(["problem"], "downstream failed")
        with patch.object(self.sup.project, "staged_conditions", side_effect=failure) as verify:
            with self.assertRaises(Halt) as blocked:
                self.sup._integrate_batch(self.db.pending())
            self.assertEqual(blocked.exception.state, "blocked")
            verify.assert_called_once()
            self.assertEqual([j["goal"] for j in verify.call_args.args[1]], ["child", "problem"])

    def assert_not_recovered(self):
        before = self.db.pending()
        self.sup._recover_callers()
        self.assertEqual(self.db.pending(), before)
        self.assertFalse(latest(self.db, "caller_recovered"))

    def test_intact_pair_is_redelivered_once_and_must_pass_a_new_gate(self):
        self.sup._recover_callers()
        self.sup._recover_callers()
        restored = self.db.pending()
        self.assertEqual([j["state"] for j in restored], ["delivered", "delivered"])
        for old, job in zip(self.original, restored):
            self.assertEqual(job["id"], old["id"])
            self.assertEqual(job["result"], dict(old["result"], joint_attempt=1))
        events = [e for e in self.db.events() if e["kind"] == "caller_recovered"]
        self.assertEqual(len(events), 1)
        self.assertEqual(latest(self.db, "caller_recovered")["checkpoint"], self.failed["call_id"])
        self.fail_caller()
        self.assertNotEqual(latest(self.db, "checkpoint_verified")["call_id"], self.failed["call_id"])
        self.assertFalse(
            {"accepted", "conditional", "awaiting_review"} & {e["kind"] for e in self.db.events()}
        )

    def test_changed_declaration_invalidates_both_candidates(self):
        self.sup.project.targets["problem"]["header"] += " "
        self.assertNotEqual(self.sup.project.base("problem"), self.original[1]["result"]["base"])
        self.assert_not_recovered()

    def test_changed_pending_premises_invalidate_both_candidates(self):
        self.assertTrue(self.original[1]["result"]["premises"])
        with patch.object(self.sup.project, "premises", return_value=[]):
            self.assert_not_recovered()

    def test_replacement_assignment_cannot_inherit_an_earlier_checkpoint(self):
        parent = self.db.pending()[1]
        self.db.job(parent, "rejected")
        (replacement,) = self.db.assign([self.assignment])
        self.db.job(replacement, "assigned", result=parent["result"])
        self.assert_not_recovered()

    def test_new_revision_even_with_identical_text_prevents_partial_recovery(self):
        job = self.db.pending()[1]
        candidate = job["result"]
        with self.sup._session(job["agent"], job) as session:
            session._save_draft("problem", candidate["proof"], candidate["revision"], base=candidate["base"])
        self.assert_not_recovered()

    def test_matching_replacement_draft_and_candidate_are_newer_than_the_checkpoint(self):
        job = self.db.pending()[1]
        old = job["result"]
        with self.sup._session(job["agent"], job) as session:
            session._save_draft("problem", "rfl", old["revision"], base=old["base"])
            draft = session._saved("problem")
        self.db.job(job, "assigned", result=dict(old, proof=draft["proof"], revision=draft["revision"]))
        self.assert_not_recovered()

    def test_changed_text_even_with_identical_revision_prevents_partial_recovery(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE drafts SET proof='rfl' WHERE task='problem'")
        self.assert_not_recovered()

    def test_missing_draft_prevents_partial_recovery(self):
        with self.db.connect(write=True) as db:
            db.execute("DELETE FROM drafts WHERE task='problem'")
        self.assert_not_recovered()

    def test_missing_drafts_table_is_skipped(self):
        with self.db.connect(write=True) as db:
            db.execute("DROP TABLE drafts")
        self.assert_not_recovered()

    def test_checkpoint_must_match_the_complete_ordered_group(self):
        for goals in (["child"], ["child", "child"], ["problem", "child"]):
            with self.subTest(goals=goals):
                self.db.event(
                    "checkpoint_verified",
                    "system:verifier",
                    reason="joint",
                    outcome="failed",
                    error_type="CallerError",
                    goals=goals,
                    call_id=self.failed["call_id"],
                )
                self.assert_not_recovered()

    def test_incomplete_candidate_is_skipped(self):
        job = self.db.pending()[1]
        for missing in ("proof", "revision", "base", "premises", "joint_attempt"):
            with self.subTest(missing=missing):
                result = dict(job["result"])
                del result[missing]
                self.db.job(job, "assigned", result=result)
                self.assert_not_recovered()

    def test_later_verifier_failure_supersedes_the_caller_failure(self):
        self.db.event(
            "checkpoint_verified",
            "system:verifier",
            reason="joint",
            outcome="failed",
            error_type="ProofError",
            goals=self.failed["goals"],
            call_id=self.failed["call_id"],
        )
        self.assert_not_recovered()


class MovedCandidateTests(unittest.TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        self.move = {"child": dict(self.sup.project.targets["child"], file="old/Block1234567890abcdef.lean")}
        (job,) = self.db.assign([dict(self.assignment, goal="child", agent="prover:child")])
        self.oldbase = self.sup.project.base("child", original=self.move["child"])
        with self.sup._session(job["agent"], job) as session:
            session._save_draft("child", "rfl", 0, base=self.oldbase)
        self.db.job(
            job,
            "rejected",
            "tenon verify failed (1)\nerror: unknown module `old.Block1234567890abcdef`",
            dict(proof="rfl", revision=1, base=self.oldbase, core={"file": "never-reuse"}),
        )

    def test_moved_body_reaches_writer_once_with_fresh_inputs(self):
        self.sup._reoffer_moved(self.move)
        self.sup._reoffer_moved(self.move)
        (job,) = self.db.pending()
        self.assertEqual(job["state"], "delivered")
        self.assertEqual(job["result"]["base"], self.sup.project.base("child"))
        self.assertNotIn("core", job["result"])
        self.assertIsNone(job["result"]["revision"])
        self.assertEqual(job["result"]["proof"], "rfl")
        self.assertNotIn("proof", self.sup.project.load_plan().goals["child"])

    def _failed_import(self, *, source=None):
        from tenon_runtime.declarations import block_file, dynamic_target

        project = self.sup.project
        target = dict(self.child, file=block_file("Main", self.child["decl"]))
        target["header"] = "import Mathlib\n" + target["header"]
        project.targets["child"] = dynamic_target(target)
        project._save()
        detail = (
            f"tenon verify failed (1)\nerror: {source or target['file']}:1:0: unknown module prefix 'Mathlib'"
        )
        base = project.base("child")
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE drafts SET base=? WHERE task='child'", (base,))
            conn.execute("UPDATE jobs SET detail=?,result=json_set(result,'$.base',?)", (detail, base))
        (job,) = self.db.assign([dict(self.assignment, goal="child", agent="prover:child")])
        self.db.job(job, "rejected", "import failure", dict(outcome="handoff", proof=""))

    def test_import_failure_before_manager_block_replays_only_the_saved_body_once(self):
        self._failed_import()
        self.assert_replayed_once()

    def test_windows_import_failure_replays_only_the_saved_body_once(self):
        from tenon_runtime.declarations import block_file

        path = block_file("Main", self.child["decl"])
        self._failed_import(source=".\\" + path.replace("/", "\\"))
        self.assert_replayed_once()

    def assert_replayed_once(self):
        self.sup._restore_branches()
        self.sup._restore_branches()
        (job,) = self.db.pending()
        self.assertEqual(job["state"], "delivered")
        self.assertEqual(job["result"]["proof"], "rfl")
        self.assertEqual(job["result"]["base"], self.sup.project.base("child"))
        self.assertNotIn("core", job["result"])
        self.assertNotIn("proof", self.sup.project.load_plan().goals["child"])

    def test_error_in_another_module_cannot_trigger_candidate_replay(self):
        self._failed_import(source="Main/other.lean")
        self.sup._restore_branches()
        self.assertFalse(self.db.pending())

    def test_absolute_windows_suffix_cannot_trigger_candidate_replay(self):
        from tenon_runtime.declarations import block_file

        path = block_file("Main", self.child["decl"])
        self._failed_import(source="C:\\other\\" + path.replace("/", "\\"))
        self.sup._restore_branches()
        self.assertFalse(self.db.pending())

    def test_edited_draft_is_not_reproposed_after_import_repair(self):
        self._failed_import()
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE drafts SET revision=revision+1 WHERE task='child'")
        self.sup._restore_branches()
        self.assertFalse(self.db.pending())

    def test_decl_edit_or_overwritten_candidate_skips_recovery(self):
        self.sup._reoffer_moved({"child": dict(self.move["child"], header="changed")})
        self.assertFalse(self.db.pending())
        with self.db.connect(write=True) as db:
            db.execute("UPDATE drafts SET revision=revision+1 WHERE task='child'")
        self.sup._reoffer_moved(self.move)
        self.assertFalse(self.db.pending())

    def test_conditional_recovery_requires_exact_generated_module(self):
        from tenon_runtime.conditional import prepare
        from tenon_runtime.proof import preview_imports

        p = self.sup.project
        target = dict(p.targets["problem"], file="old/Block0000000000000000.lean")
        base = p.base("problem", original=target)
        body = "exact Main.seed"
        module = (
            prepare(
                target,
                [p.targets["child"]],
                body,
                **preview_imports(p.targets | {"problem": target}, p.load_plan().goals, "problem"),
            )
            .part["file"]
            .removesuffix(".lean")
            .replace("/", ".")
        )
        (job,) = self.db.assign([self.assignment])
        with self.sup._session(job["agent"], job) as session:
            session._save_draft("problem", body, 0, base=base)
        for path, expected in [("old.TenonCore" + "0" * 24, []), (module, ["problem"])]:
            self.db.job(
                job,
                "rejected",
                f"tenon lake failed (1)\nerror: unknown module `{path}`",
                dict(proof=body, base=base, premises=["child"]),
            )
            self.sup._reoffer_moved({"problem": target})
            self.assertEqual([j["goal"] for j in self.db.pending()], expected)
