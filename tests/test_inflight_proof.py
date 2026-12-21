"""A blocked caller stops new turns, but cannot lose an already delivered proof."""

from contextlib import contextmanager
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.runtime import BranchClosed

if __package__:
    from . import test_mode_policy as policy
else:
    import test_mode_policy as policy


class InflightTests(unittest.TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def assign(self):
        (job,) = self.db.assign([dict(self.assignment, goal="child", agent="prover:child")])
        return job

    def block(self):
        version = self.sup._diagnosis_version("problem", Plan.load(self.sup.project.plan))
        with (
            self.sup._session("manager:problem") as manager,
            patch.object(self.sup, "_diagnose", return_value=("stop", "waiting", version, "incident")),
            patch.object(self.sup, "_notify_doctor"),
        ):
            self.assertTrue(self.sup._rescue(manager, "problem", {}, "failure"))
        self.assertIn("child", self.sup.agents.pruned)

    def deliver(self, job, proof="rfl", check=False):
        with self.sup._session(job["agent"], job) as session:
            draft = session.call("proof.edit", revision=0, proof=proof, check=check)
            if check:
                self.assertTrue(draft["check"]["ok"], draft["check"])
        self.db.job(
            job,
            "delivered",
            "candidate",
            dict(
                message="candidate",
                proof=proof,
                revision=draft["revision"],
                base=draft["base"],
                parts=[],
                premises=[],
            ),
        )

    def test_hidden_candidate_published_once_and_reopens_doctor_watch(self):
        job = self.assign()
        self.block()
        self.deliver(job)
        self.sup = self.reopen()
        self.assertFalse(self.sup._next()["ready"])
        self.assertTrue(self.sup._integrate_ready(self.db.pending()))
        self.assertEqual(self.db.rows("SELECT state FROM jobs")[0]["state"], "accepted")
        self.assertEqual(Plan.load(self.sup.project.plan).states["child"], "done")
        self.sup._retry_changed({})
        self.assertEqual(self.sup._next()["ready"][0]["id"], "problem")
        self.assertFalse(self.sup.agents.pruned)
        self.reopen()._retry_changed({})
        events = [e["kind"] for e in self.db.events()]
        self.assertEqual(events.count("integrated"), 1)
        self.assertEqual(events.count("doctor_reopened"), 1)
        self.assertNotIn("model_request", events)

    def test_hidden_candidate_still_must_pass_the_lean_gate(self):
        job = self.assign()
        self.block()
        self.deliver(job, "exact True.intro")
        self.assertTrue(self.sup._integrate_ready(self.db.pending()))
        self.sup._retry_changed({})
        self.assertEqual(
            self.db.rows("SELECT state FROM jobs WHERE id=?", (job["id"],))[0]["state"], "rejected"
        )
        self.assertEqual(self.sup._next()["state"], "blocked")
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind IN ('accepted','doctor_reopened')"))

    def test_no_publication_after_version_change_or_revoked_watch(self):
        job = self.assign()
        self.deliver(job)
        self.block()
        report = self.sup._next()
        (job,) = self.db.pending()
        self.assertTrue(self.sup._watched_candidate(job))
        with patch.dict(self.sup._watches, clear=True):
            self.assertFalse(self.sup._watched_candidate(job))
        with patch.dict(self.sup._watches["problem"]["watch"], block="changed"):
            self.assertFalse(self.sup._watched_candidate(job))
        with patch.dict(self.sup.project.targets["child"], header="theorem Main.seed : True := by"):
            self.assertFalse(self.sup._watched_candidate(job))
        with self.sup._session(job["agent"], job) as session:
            session.call("proof.edit", revision=1, proof="exact rfl")
        self.assertFalse(self.sup._watched_candidate(job))
        self.sup._submit(job, report)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='integration_started'"))

    def test_reassignment_reuses_only_matching_checked_draft(self):
        job = self.assign()
        self.deliver(job, check=True)
        self.db.job(job, "superseded", "重新读取计划后此项不在可领取范围")
        new = self.assign()
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "turn", side_effect=AssertionError("unexpected model turn")):
            self.sup._propose(new)
        (restored,) = self.db.pending()
        self.assertEqual(restored["state"], "delivered")
        self.assertEqual(restored["result"]["revision"], 1)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='accepted'"))
        self.db.job(new, "superseded", "重新读取计划后此项不在可领取范围")
        with (
            patch.object(self.sup.project, "base", return_value="changed"),
            patch.object(self.sup.agents, "turn", side_effect=RuntimeError("must recheck")),
        ):
            with self.assertRaisesRegex(RuntimeError, "must recheck"):
                self.sup._propose(self.assign())

    def test_native_patch_must_pass_lean_and_normal_publication(self):
        from tenon_runtime.codex import _matches

        job = self.assign()
        with self.sup._session(job["agent"], job) as session:
            draft = session.call("proof.edit", revision=0, proof="-- " + "a" * 2100 + "\nexact invalid")

        def reply(name, goal, request, **kwargs):
            patch = dict(
                kind="proof.edit", revision=draft["revision"], changes=[dict(old="exact invalid", new="rfl")]
            )
            answer = dict(message="edit", proof=patch, progress=None)
            self.assertTrue(_matches(answer, request[1]))
            return answer

        with patch.object(self.sup.agents, "turn", side_effect=reply) as send:
            self.sup._propose(job)
        send.assert_called_once()
        (candidate,) = self.db.pending()
        self.assertEqual(candidate["state"], "delivered")
        self.assertEqual(candidate["result"]["revision"], 2)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='accepted'"))
        self.assertTrue(self.sup._integrate_ready([candidate]))
        self.assertEqual(Plan.load(self.sup.project.plan).states["child"], "done")

    def test_queued_turn_closed_before_billing_and_assignment_retired(self):
        job = self.assign()

        @contextmanager
        def waiting(*args, **kwargs):
            self.block()
            yield 1, None, None

        with patch.object(self.sup.agents, "_slot", waiting), self.assertRaises(BranchClosed):
            self.sup.agents.turn(job["agent"], "child", ("", {}), proving=True)
        with self.assertRaises(BranchClosed):
            self.sup.agents.turn(
                "prover:sibling", "sibling", ("", {}), proving=True, members=["sibling", "child"]
            )
        with patch.object(self.sup.agents, "turn", side_effect=AssertionError("unreachable task")):
            self.assertEqual(self.sup._advance()["state"], "blocked")
        self.assertEqual(self.db.rows("SELECT state FROM jobs")[0]["state"], "superseded")
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='model_request'"))

    def test_shared_premise_survives_a_single_block(self):
        items = dict(
            problem=dict(children=["one", "two"]),
            one=dict(blocked="stop", children=["child"]),
            two=dict(children=["child"]),
            child={},
            detached={},
        )
        plan = SimpleNamespace(order=["child", "one", "two", "problem", "detached"], items=items, goals=items)
        self.assertEqual(self.sup._pruned(plan), {"one", "detached"})
