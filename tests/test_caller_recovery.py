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
