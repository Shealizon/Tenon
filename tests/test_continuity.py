"""Isolated journals only. No network, account, existing run or live model."""

import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime.idle_retry import attach_context
from tenon_runtime.protocol import doctor_request
from tenon_runtime.scope import layered_frontier, management_log
from tenon_runtime.stagnation import acceptance_fields, review
from tenon_runtime.state import RunError
from . import test_idle_retry as retry
from . import test_mode_policy as policy
from . import test_stagnation as clock
from . import test_waiting_callers as waiting


class Continuity(TestCase):
    setUp = retry.IdleRetryTests.setUp
    reopen = retry.IdleRetryTests.reopen
    park = retry.IdleRetryTests.park
    leaf = retry.IdleRetryTests.leaf
    review = retry.IdleRetryTests.review
    invalid = retry.IdleRetryTests.invalid
    wait = waiting.WaitingCallers.wait
    block = waiting.WaitingCallers.block
    callers = waiting.WaitingCallers.callers

    def decline(self):
        cursor = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
        own = [i for i in management_log(self.db)[1] if i["goal"] == self.key]
        self.block()
        self.sup._ack_issues("manager:child", own, "blocked", cursor)
        self.wait()

    def correction(self):
        self.review()
        self.invalid()
        self.decline()
        self.assertIn("problem", self.callers())
        self.assertTrue(self.sup._continue_idle())
        self.decline()
        self.sup = self.reopen()

    def test_corrective_retry_preserves_callers_across_restart(self):
        self.correction()
        self.assertIn("problem", self.callers())
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="replan", message="audit")
        ) as ask:
            self.assertTrue(self.sup._continue_idle())
            self.assertEqual(ask.call_count, 1)
            goal, evidence = ask.call_args.args
            self.assertEqual(goal, "problem")
            self.assertEqual(evidence["interfaces"]["child"], self.child["header"])
        self.sup = self.reopen()
        ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], [], self.sup.fixed)
        self.assertEqual([(t["id"], t["revising"]) for t in ready], [("problem", True)])
        self.wait()
        self.assertFalse(self.callers())
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertFalse(self.sup._continue_idle())

    def test_wrong_ticket_cannot_escalate(self):
        self.correction()
        with self.db.connect(write=True) as conn:
            conn.execute("""UPDATE events SET data=json_set(data,'$.recovery.receipt',-1)
                         WHERE kind='issue_opened' AND json_extract(data,'$.recovery') IS NOT NULL""")
        self.assertFalse(self.callers())

    def test_copy_cannot_reactivate_a_previous_handoff(self):
        self.correction()
        self.db.event("commission", "owner")
        self.assertFalse(self.callers())

    def test_wait_does_not_hide_failed_job_but_a_new_mandate_does(self):
        p = self.sup.project
        base = p.base(self.key)
        for n in range(2):
            if n:
                self.db.event("commission", "owner")
            (job,) = self.db.assign(
                [dict(agent="prover:child", goal=self.key, workspace="main", instruction="x")]
            )
            self.db.job(job, "rejected", "failure", result=dict(base=base, outcome="handoff"))
        self.park()
        self.assertNotEqual(p.base(self.key), base)
        self.assertEqual(p.attempted_base(self.key), base)
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="stop", message="hold")
        ) as ask:
            self.sup._diagnose(self.key, "x", forced=True, blocked=True)
        self.assertEqual([r["id"] for r in ask.call_args.args[1]["previous"]], [job["id"]])

    def test_dependency_change_cannot_be_erased_by_parent_wait(self):
        p = self.sup.project
        before = p.base("problem")
        self.park()
        with self.sup._session("manager:problem") as session:
            session.call("task.block", task="problem", reason="pending")
        self.assertNotEqual(p.attempted_base("problem"), before)

    def test_legacy_layered_can_review_failures_before_a_hold(self):
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_remove(config, '$.strategy')")
        self.sup = self.reopen()
        base = self.sup.project.base(self.key)
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="replan", message="check")
        ) as ask:
            for i in range(2):
                (job,) = self.db.assign(
                    [dict(agent="prover:child", goal="child", workspace="main", instruction="x")]
                )
                self.db.job(job, "rejected", "failure", result=dict(base=base, outcome="handoff"))
                result = self.sup._diagnose("child", "error")
                self.assertEqual(bool(result), i == 1)
            ask.assert_called_once()

    def test_grandparent_citation_is_attributed_and_read_only(self):
        self.leaf("(0 : Nat) = 0")
        p = self.sup.project
        data = json.loads(p.plan.read_text())
        data["goals"]["aux"]["source"] = "indirect"
        data["goals"]["child"]["source"] = "../paper.tex:1-1"
        data["goals"]["problem"]["source"] = "paper.tex:2-3"
        p.plan.write_text(json.dumps(data))
        self.sup.paper.write_text("private\nfirst\nsecond\nprivate\n")
        ctx = dict(task=dict(id="aux"), manager=dict(issues=[dict(source="aux", reopened=True)]))
        with self.sup._session("manager:aux") as session:
            attach_context(session, ctx, self.sup.paper, p)
        self.assertEqual(ctx["lineage"]["callers"][0]["goal"], "child")
        self.assertEqual(ctx["source_evidence"][0]["cited_by"], "problem")
        self.assertEqual(ctx["source_evidence"][0]["excerpt"], [[2, "first"], [3, "second"]])
        self.assertEqual(data, json.loads(p.plan.read_text()))

    def noted_block(self, obstacle="math"):
        self.sup._feedback("manager:child", "child", dict(progress=dict(policy.NOTE, obstacle=obstacle)))
        self.park()

    def test_new_material_audit_is_metered_once_and_never_opens_a_refutation(self):
        self.review()
        self.noted_block()
        response = dict(decision="consider_refutation", message="check the interface")
        with patch.object(self.sup.agents, "diagnose", return_value=response) as ask:
            self.assertTrue(self.sup._continue_idle())
            self.assertEqual(ask.call_count, 1)
            evidence = ask.call_args.args[1]
            self.assertIn("audit_interface", evidence["allowed"])
            self.assertNotIn("review_source", evidence["allowed"])
            self.assertIn("consider_refutation", doctor_request("child", evidence)[0])
        self.assertNotIn("child-refutation", self.sup.project.targets)
        self.noted_block()
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("repeat")):
            self.assertFalse(self.sup._continue_idle())

    def test_resource_failure_does_not_trigger_research(self):
        self.review()
        self.noted_block("resource")
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("unexpected")):
            self.assertFalse(self.sup._continue_idle())

    def test_independent_stop_remains_final(self):
        self.review()
        self.noted_block()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="stop", message="no evidence")
        ):
            self.assertFalse(self.sup._continue_idle())
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertFalse(self.sup._continue_idle())

    def test_superseded_review_cannot_register(self):
        proposal = self.proposal()
        self.sup.scope = dict(request="test")
        answer = dict(message="try", action=proposal)

        def changed(*_):
            self.sup.project.block("child", "operator")
            return dict(decision="consistent", message="ok")

        with (
            patch.object(self.sup.agents, "turn", side_effect=[answer]),
            patch.object(self.sup.agents, "diagnose", side_effect=changed) as diagnose,
        ):
            self.sup._direct(self.sup._next(), [dict(id="child", action="prove")], "child")
        diagnose.assert_called_once()
        self.assertNotIn("left", self.sup.project.targets)
        self.assertEqual(self.sup.project.load_plan().items["child"]["blocked"], "operator")

    def test_manager_can_still_decline_after_one_contradictory_report(self):
        self.review()
        answer = dict(
            message="wait", progress=policy.NOTE, action=dict(kind="task.block", task="child", reason="x")
        )
        with (
            patch.object(self.sup.agents, "turn", side_effect=[answer, answer]) as turn,
            patch.object(self.sup, "_rescue", return_value=None),
        ):
            self.sup._direct(self.sup._next(), [dict(id="child", action="prove")], "child")
        self.assertEqual(turn.call_count, 2)
        self.assertEqual(self.sup.project.load_plan().states["child"], "blocked")

    def proposal(self):
        return dict(
            goal="child",
            kind="route",
            library="Main",
            workspace="main",
            reuse=[],
            steps=[],
            via="use both",
            children=[
                dict(
                    id=k,
                    kind="claim",
                    decl="Main." + k,
                    statement=f"synthetic {k}",
                    header=f"import Init\ntheorem Main.{k} (h : True) : ({n} : Nat) = {n} := by",
                )
                for n, k in enumerate(("left", "right"), 1)
            ],
        )

    def test_batch_review_is_cached_and_never_partially_registered(self):
        proposal = self.proposal()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="revise", message="gap")
        ) as ask:
            for _ in range(2):
                with self.assertRaisesRegex(RunError, "gap"):
                    self.sup._review_route("child", proposal)
            self.assertEqual(ask.call_count, 1)
            goal, request = ask.call_args.args
            self.assertIn("接口", doctor_request(goal, request)[0])
            self.assertEqual(len(request["proposal"]["children"]), 2)
            self.assertEqual(request["proposal"]["header"], self.child["header"])
        self.assertFalse({"left", "right"}.intersection(self.sup.project.load_plan().goals))
        proposal["children"][0]["statement"] = "revised"
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="consistent", message="ok")
        ):
            self.assertTrue(self.sup._review_route("child", proposal))

    def test_consistent_batch_passes_through_existing_registration(self):
        self.sup.scope = dict(request="test")
        proposal = dict(self.proposal(), decl="", header="", instruction="test", reason="extend")
        for c in proposal["children"]:
            c.update(source="", hint="test", scheduling=None)
        with (
            patch.object(self.sup.agents, "turn", side_effect=[dict(message="try", action=proposal)]),
            patch.object(
                self.sup.agents, "diagnose", return_value=dict(decision="consistent", message="ok")
            ) as ask,
        ):
            self.sup._direct(self.sup._next(), [dict(id="child", action="prove")], "child")
        ask.assert_called_once()
        plan = self.sup.project.load_plan()
        self.assertEqual(list(plan.premises("child")), ["left", "right"])
        self.assertNotEqual(plan.states["child"], "done")

    def test_no_review_for_reuse_or_definitions_alone(self):
        proposal = self.proposal()
        for c in proposal["children"]:
            c["kind"] = "definition"
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("unnecessary")):
            self.assertIsNone(self.sup._review_route("child", proposal))
            self.assertIsNone(self.sup._review_route("child", dict(proposal, children=[])))

    def test_local_receipt_does_not_reset_time_until_verified_composition(self):
        self.assertEqual(acceptance_fields(self.sup.project, "child"), dict(progress_scope="local"))
        self.assertEqual(acceptance_fields(self.sup.project, "problem"), {})
        c = clock.ProgressClock()
        c.setUp()
        for i in range(3):
            c.trial(i, i * 1200)
        c.at(3601, "accepted", goal="leaf", progress_scope="local")
        self.assertTrue(review(c.rows)["prolonged"])
        c.at(3602, "accepted", goal="caller", progress_scope="composition")
        self.assertEqual(review(c.rows)["work_ms"], 0)

    def test_phase_counters_do_not_grant_stall_credit(self):
        c = clock.ProgressClock()
        c.setUp()
        c.at(2000, "model_result", "doctor:x", success=True, duration_ms=2000000)
        c.at(3000, "model_result", "manager:y", success=True, duration_ms=2000000)
        c.at(4000, "model_result", "prover:y", success=True, duration_ms=2000000)
        c.at(4000, "tool_call", "system", tool="verify.run", execute_ms=2000000)
        c.at(4000, "accepted", goal="aux", progress_scope="local")
        stats = review(c.rows)
        self.assertEqual(stats["local_goals"], 1)
        self.assertEqual(stats["planning_ms"], 3000000)
        self.assertEqual(stats["prover_ms"], 2000000)
        self.assertEqual(stats["checking_ms"], 2000000)
        self.assertEqual(stats["work_ms"], 0)
        self.assertFalse(stats["prolonged"])
