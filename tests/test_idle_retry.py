"""Recovery must earn another turn and must run before the idle exit."""

import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime.idle_retry import _locations, next_retry
from tenon_runtime.scope import management_log
from tenon_runtime.stagnation import assess
from tenon_runtime.state import BudgetExhausted, Halt

from . import test_mode_policy as policy


class IdleRetryTests(TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        mute = patch.object(type(self.sup), "_notify_doctor")
        mute.start()
        self.addCleanup(mute.stop)
        self.key = "child"

    def park(self):
        with self.sup._session("manager:" + self.key) as session:
            session.call("task.block", task=self.key, reason="waiting")

    def review(self, action="replan"):
        self.park()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision=action, message="review")):
            self.assertEqual(self.sup._review_idle(), action == "replan")

    def invalid(self, reason="invalid declaration", action="route", resource=None):
        self.db.event(
            "invalid_action",
            "manager:" + self.key,
            role="manager",
            action=action,
            goal=self.key,
            resource=resource or self.key,
            reason=reason,
        )

    def refused(self):
        self.review()
        self.invalid()
        self.park()

    def reject(self, outcome, **extra):
        (job,) = self.db.assign(
            [dict(agent="prover:" + self.key, goal=self.key, workspace="main", instruction="attempt")]
        )
        self.db.job(job, "rejected", "handoff", outcome=outcome, **extra)
        self.park()

    def offer(self):
        p = self.sup.project
        return next_retry(self.db, p, p.load_plan(), (), ())

    def test_work_continues_before_partial_audit_in_legacy_mode(self):
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_remove(config, '$.strategy')")
        self.sup = self.reopen()
        self.refused()
        self.sup = self.reopen()
        report = self.sup._next()
        self.assertFalse(report["ready"])
        with (
            patch.object(self.sup, "_advance", side_effect=[report, Halt("paused", "observe")]) as advance,
            patch.object(self.sup, "_partial", side_effect=AssertionError("premature audit")),
            patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate review")),
            self.assertRaisesRegex(Halt, "observe"),
        ):
            self.sup._work()
        self.assertEqual(advance.call_count, 2)
        self.assertIn("child", [t["id"] for t in self.reopen()._next()["ready"]])
        issue = next(i for i in management_log(self.db)[1] if i["goal"] == "child")
        self.assertEqual(issue["recovery"]["category"], "proposal")
        self.assertIn("invalid declaration", issue["detail"])

    def test_rephrasing_restart_and_new_receipt_do_not_refresh_credit(self):
        self.refused()
        self.assertTrue(self.sup._continue_idle())
        self.invalid("other text")
        self.park()
        self.sup = self.reopen()
        self.assertFalse(self.sup._continue_idle())

    def test_no_retry_on_simple_reblock_lookup_error_or_wrong_scope(self):
        self.review()
        self.invalid(action="source.read")
        self.invalid(resource="elsewhere")
        self.park()
        self.assertFalse(self.sup._continue_idle())

    def test_fresh_handoff_then_distinct_checked_proof_can_each_advance(self):
        self.review()
        self.reject("handoff")
        self.assertTrue(self.sup._continue_idle())
        self.reject("failed", checked_candidate="a" * 64)
        self.assertTrue(self.sup._continue_idle())
        self.reject("failed", checked_candidate="a" * 64)
        self.assertFalse(self.sup._continue_idle())

    def test_prolonged_clock_or_unavailable_counts_do_not_grant_retry(self):
        self.refused()
        for stats in (dict(prolonged=True), dict(prolonged=False, unavailable=True)):
            with patch("tenon_runtime.stagnation.assess", return_value=stats):
                self.assertFalse(self.sup._continue_idle())
        self.assertTrue(self.offer())

    def test_manual_ancestor_stays_closed(self):
        self.refused()
        self.sup.project.block("problem", "manual")
        self.assertFalse(self.offer())

    def test_copy_and_commission_boundaries_invalidate_old_diagnosis(self):
        self.review()
        self.db.event("commission", "owner")
        self.invalid()
        self.park()
        self.assertFalse(self.offer())

    def test_copy_origin_between_diagnosis_and_failure_is_respected(self):
        self.review()
        with self.db.connect(write=True) as db:
            db.execute("""UPDATE run SET config=json_set(config,'$.progress_origin',
                        json_object('revision',1,'event',(SELECT max(id) FROM events)))""")
        self.invalid()
        self.park()
        self.assertFalse(self.offer())

    def test_does_not_override_stop_or_watch(self):
        self.review("stop")
        self.invalid()
        self.assertFalse(self.offer())

    def test_watch_pending_intent_and_frozen_scopes_take_precedence(self):
        self.refused()
        for flag in ("_watches", "given"):
            with patch.object(self.sup, flag, {"child": True}):
                self.assertFalse(self.sup._continue_idle())
        with patch.object(self.sup, "_superseded", return_value=True):
            self.assertFalse(self.sup._continue_idle())
        with patch.object(self.sup.db, "decisions", return_value=[dict(state="pending")]):
            self.assertFalse(self.sup._continue_idle())
        self.assertTrue(self.offer())

    def test_hard_budget_preserves_hold_and_unspent_credit(self):
        self.refused()
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_set(config,'$.max_turns',1,'$.charged_turns',1)")
        with self.assertRaises(BudgetExhausted):
            self.sup._continue_idle()
        self.assertTrue(self.offer())

    def leaf(self, result):
        self.key = "aux"
        target = dict(
            workspace="main",
            file="Main/Aux.lean",
            decl="Main.aux",
            header="import Init\ntheorem Main.aux : " + result + " := by",
        )
        self.sup.project.route(
            "child",
            "via aux",
            [
                dict(
                    id=self.key,
                    kind="leaf",
                    statement="synthetic",
                    source="paper.tex 第2–3、5–6行",
                    target=target,
                )
            ],
            steps=[],
            reason="split",
        )

    def test_trivial_auxiliary_adds_no_time_but_new_proposal_failure_can_be_corrected(self):
        self.leaf("True")
        self.db.state("running")
        self.sup.config["attempts"] = 1
        (job,) = self.db.assign([dict(agent="prover:aux", goal="aux", workspace="main", instruction="try")])
        self.db.event("model_result", job["agent"], duration_ms=500, success=True)
        self.sup._reject(dict(job, result=dict(proof="candidate")), "error: Main.lean:2:3: type mismatch")
        rejected = next(e for e in self.db.events() if e["kind"] == "rejected")
        self.assertEqual(rejected["data"]["progress_exclusion"], "constant_truth")
        self.assertEqual(assess(self.db)["attempts"], 0)
        self.review()
        self.assertFalse(self.offer())
        self.invalid()
        self.park()
        self.assertEqual(self.offer()[2]["category"], "proposal")
        self.assertTrue(self.sup._continue_idle())
        self.invalid()
        self.park()
        self.assertFalse(self.offer())
        self.assertEqual(assess(self.db)["attempts"], 0)

    def test_only_authorized_scoped_source_is_in_the_first_wire_turn_after_restart(self):
        self.leaf("(0 : Nat) = 0")
        self.sup.paper.write_text("private\nfirst\nsecond\nprivate\nthird\nfourth\n")
        self.refused()
        self.assertTrue(self.sup._continue_idle())
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "turn", side_effect=Halt("paused", "inspect")) as call:
            with self.assertRaisesRegex(Halt, "inspect"):
                self.sup._direct(self.sup._next(), [dict(id="aux", action="prove")], "aux")
        payload = json.loads(call.call_args.args[2][0].splitlines()[-1])
        context = payload["contexts"]["aux"]
        self.assertEqual(context["retry_failure"], "proposal")
        self.assertEqual([i for s in context["source_evidence"] for i, _ in s["excerpt"]], [2, 3, 5, 6])
        self.assertNotIn("private", str(context["source_evidence"]))
        self.assertNotIn("fourth", str(management_log(self.db)[1]))

    def test_citations_never_follow_paths_and_have_bounded_ranges(self):
        for invalid in ("../paper.tex 第1–9行", "paper.tex:9-3", "paper.tex 第0-5", None):
            self.assertFalse(list(_locations(invalid)))
        self.assertEqual(list(_locations("paper.tex:1-900")), [(1, 180)])

    def test_legacy_failure_is_discounted_only_when_the_dispatch_input_matches(self):
        self.leaf("True")
        project = self.sup.project
        base = project.base("aux")
        self.db.state("running")
        for i, stamp in enumerate((base, "b" * 64)):
            (job,) = self.db.assign(
                [dict(agent="prover:aux", goal="aux", workspace="main", instruction="try")]
            )
            with self.db.connect(write=True) as conn:
                conn.execute(
                    "UPDATE events SET time='2020-01-01T00:00:00+00:00' WHERE kind IN ('assigned','state')"
                )
            self.db.event("model_result", job["agent"], duration_ms=500, success=True)
            self.db.job(job, "rejected", "error", result={"base": stamp}, checked_candidate=str(i))
        self.park()
        original = project.plan.read_bytes()
        self.assertNotEqual(project.base("aux"), base)
        self.assertEqual(assess(self.db)["attempts"], 2)
        self.assertEqual(assess(self.db, project)["attempts"], 1)
        self.assertEqual(project.plan.read_bytes(), original)
        self.assertEqual(assess(self.db)["attempts"], 2)
