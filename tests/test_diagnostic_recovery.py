"""Doctor can recommend a single bounded recovery, never a verification result."""

import json
import unittest
from unittest.mock import patch

from tenon_runtime import feedback
from tenon_runtime.declarations import caller_source
from tenon_runtime.lean import LeanInputsChanged, LeanTools
from tenon_runtime.proof import CallerError
from tenon_runtime.runtime import Halt, SessionDeferred
from tenon_runtime.scope import management_log
from tenon_runtime.state import BudgetExhausted

if __package__:
    from . import test_mode_policy as policy
else:
    import test_mode_policy as policy


class DiagnosticRecoveryTests(unittest.TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def test_legacy_idle_review_requires_new_related_evidence(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_remove(config, '$.strategy')")
        sup = self.reopen()
        sup.project.block("child", "interface")
        self.db.event(
            "tool_call",
            "manager:child",
            actor_type="llm",
            role="manager",
            task="child",
            tool="task.block",
            reason="interface",
            outcome="success",
        )
        with patch.object(
            sup.agents, "diagnose", return_value=dict(decision="replan", message="check")
        ) as call:
            self.db.event("interface_repaired", "system:verifier", goal="problem")
            self.assertFalse(sup._review_idle())
            call.assert_not_called()
            self.db.event("interface_repaired", "system:verifier", goal="child")
            self.assertTrue(sup._review_idle())
            self.assertFalse(sup._review_idle())
            call.assert_called_once()
            self.assertNotIn("blocked", sup.project.load_plan().items["child"])

    def test_history_requires_live_ledger_and_actual_reference(self):
        p = self.sup.project
        p.submit("child", "rfl")
        # Model a revised commission. The verified Lean workspace is retained
        # but the old theorem no longer appears in the plan or targets.
        plan = p.load_plan().data
        del plan["goals"]["child"]
        plan["goals"]["problem"] = dict(statement="parent")
        p.plan.write_text(json.dumps(plan))
        del p.targets["child"]
        dst = p.targets["problem"]
        dst["header"] = dst["header"].replace("import Main.Seed", "import Init")
        p._save()
        args = dict(goal="problem", modules=[], reuse=["Main.seed"])
        self.assertIn("import Main.Seed", p.extended(**args)["header"])
        path = p.root / "main" / self.child["file"]
        source = path.read_text()
        path.write_text(source + "\n-- stale")
        with self.assertRaisesRegex(RuntimeError, "只能复用"):
            p.extended(**args)
        path.write_text(source)
        with self.assertRaisesRegex(RuntimeError, "未实际使用"):
            p.submit(proof="rfl", **args)
        p.submit(proof="exact Main.seed", **args)
        self.assertEqual(p.load_plan().states["problem"], "done")

    def test_idle_review_reopens_only_documented_manager_blocks_once(self):
        p = self.sup.project
        p.block("child", "math")
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="replan", message="change route")
        ) as call:
            self.assertFalse(self.sup._review_idle())
            call.assert_not_called()

            def record():
                self.db.event(
                    "tool_call",
                    "manager:child",
                    actor_type="llm",
                    role="manager",
                    task="child",
                    tool="task.block",
                    reason="math",
                    outcome="success",
                )

            record()
            self.assertTrue(self.sup._review_idle())
            self.assertNotIn("blocked", p.load_plan().items["child"])
            self.assertEqual(set(call.call_args.args[1]["allowed"]), {"stop", "replan"})
            p.block("child", "math")
            record()
            self.assertFalse(self.sup._review_idle())
            call.assert_called_once()

    def test_small_bound_partial_is_rechecked_and_manual_recheck_is_isolated(self):
        p = self.sup.project
        p.submit("child", "rfl")
        p.block("problem", "waiting")
        self.db.event(
            "commission",
            scope=dict(
                root="problem",
                document=None,
                validation=p.load_plan().validation,
                items=[dict(goal="problem", statement="parent")],
            ),
        )
        sup = self.reopen()
        with self.assertRaises(Halt):
            sup._partial()
        sup = self.reopen()
        # A one-caller audit stays below the inventory threshold. Reopening it
        # must actually verify again. Large eligible audits are covered in test_idle_recheck.
        with patch.object(sup.project, "accept", wraps=sup.project.accept) as verify:
            with self.assertRaisesRegex(Halt, "已重验"):
                sup._partial()
            verify.assert_called_once()
        self.assertFalse(sup._skip_delivery)
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='partial_unchanged'"))
        self.db.start(recheck=True)
        sup = self.reopen()
        with (
            patch.object(sup, "_work", side_effect=AssertionError("unexpected dispatch")),
            patch.object(sup, "_deliver", side_effect=AssertionError("unexpected delivery")),
        ):
            sup.run()
        self.assertEqual(self.db.info()["state"], "paused", self.db.info()["detail"])
        records = self.db.rows("SELECT data FROM events WHERE kind='partial_verified' ORDER BY id")
        self.assertEqual([json.loads(r["data"])["manual"] for r in records], [False, False, True])
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='model_request'"))
        sup = self.reopen()
        path = sup.project._workspace("main") / self.child["file"]
        saved = path.read_bytes()
        path.write_text("import Init\n")
        with self.assertRaises((ValueError, RuntimeError)):
            sup._partial()
        path.write_bytes(saved)
        # A failed audit supersedes the old receipt even after undoing the edit.
        with patch.object(sup.project, "accept", side_effect=AssertionError("retry")):
            with self.assertRaisesRegex(AssertionError, "retry"):
                sup._partial()

    def stall(self, count=2):
        for _ in range(count):
            (job,) = self.db.assign([self.assignment])
            self.db.job(job, "rejected", "repeat", dict(proof="unverified", outcome="failed"))
        self.db.event("issue_opened", goal="problem", source="problem", detail="repeat")

    def step(self):
        report = self.sup._next()
        ready = [t for t in report["ready"] if t["id"] == "problem"]
        self.sup._direct(report, ready, "problem")

    def test_caller_can_wait_for_a_child_without_freezing_the_route(self):
        s = self.sup
        with s._session("manager:child") as child:
            child.call("task.block", task="child", reason="child gap")
        self.assertTrue(management_log(self.db)[1])
        reply = dict(message="wait", action=dict(kind="task.block", task="problem", reason="child gap"))
        with (
            patch.object(s.agents, "turn", return_value=reply),
            patch.object(s.agents, "diagnose", side_effect=AssertionError("cascade")),
        ):
            s._direct(s._next(), [dict(id="problem", action="revise")], "problem")
        self.assertFalse(management_log(self.db)[1])
        self.assertNotIn("blocked", s.project.load_plan().items["problem"])
        self.assertEqual(s.project.load_plan().items["child"]["blocked"], "child gap")
        s.project.resume_many(["child"])
        self.assertIn("child", [t["id"] for t in s._next()["ready"]])

    def test_new_strategy_supersedes_a_stop_during_the_manager_turn(self):
        def update(*args, **kwargs):
            self.db.event(
                "brief", "user", operation="priority", goal="child", approved_by="local", pilot="select-child"
            )
            return dict(message="old", action=dict(kind="task.block", task="problem", reason="old"))

        with (
            patch.object(self.sup.agents, "turn", side_effect=update),
            patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("obsolete stop")),
        ):
            self.step()
        self.assertNotIn("blocked", self.sup.project.load_plan().items["problem"])
        self.sup._planning_requests({})
        self.assertEqual(self.sup._priority["goal"], "child")

    def test_defer_after_repeated_failures_releases_children_without_evidence(self):
        self.stall()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="defer", message="wait for child")
        ) as call:
            self.step()
        self.assertEqual(len(call.call_args.args[1]["previous"]), 2)
        self.assertFalse(self.db.pending() or self.db.conditions() or management_log(self.db)[1])
        self.assertEqual([t["id"] for t in self.reopen()._next()["ready"]], ["child"])

    def test_issue_records_only_matching_error_position_and_action(self):
        (job,) = self.db.assign([self.assignment])
        base = self.sup.project.base("problem")
        check = dict(
            task="problem",
            revision=1,
            base=base,
            ok=False,
            diagnostics=[
                dict(severity="warning", line=1, column=2),
                dict(severity="error", line=3, column=9),
                dict(severity="error", line=2, column=4),
            ],
        )
        with self.sup._session(job["agent"], job) as session:
            session._save_draft("problem", "skip", 0, base=base)
            session._save_draft("problem", "skip", 1, base=base, diagnostics=check)
            self.assertEqual(self.sup._issue_context(session, "problem")["first_error"], [2, 4])
            with patch.object(self.sup.project, "base", return_value="new"):
                self.assertNotIn("first_error", self.sup._issue_context(session, "problem"))
        self.db.job(job, "rejected", "failed", dict(proof="skip"))
        self.stall(1)
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="defer", message="wait")):
            self.step()
        events = {e["kind"]: e["data"] for e in self.db.events()}
        self.assertNotIn("issue_resolved", events)
        action = events["issue_handled"]
        self.assertEqual(action["action"], "defer")
        self.assertEqual(action["incident"]["interface"], events["doctor_requested"]["interface"])
        self.assertEqual(action["incident"]["imports"], ["Main.Seed"])
        self.assertEqual(action["incident"]["first_error"], [2, 4])

    def test_retry_original_prover_once_and_stop_across_restart(self):
        self.stall()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="retry_prover", message="inspect source")
        ):
            self.step()
        (job,) = self.db.pending()
        self.assertEqual(job["agent"], self.assignment["agent"])
        self.assertIn("inspect source", job["instruction"])
        self.assertFalse(self.db.conditions())
        self.db.job(job, "rejected", "repeat", dict(proof="unverified"))
        self.db.event("issue_opened", goal="problem", source="problem", detail="repeat")
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("second diagnosis")):
            self.step()
        self.assertEqual(self.sup._next()["state"], "blocked")

    def test_invalid_decision_cannot_accept_anything(self):
        self.stall()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="accepted", message="verified")
        ):
            self.step()
        self.assertEqual(self.sup._next()["state"], "blocked")
        self.assertFalse(self.db.conditions() or self.db.pending())
        with feedback._store(self.db.home) as records:
            item = feedback._get(records, 1, self.db.id)
        self.assertEqual((item["source"], item["goal"], item["status"]), ("doctor", "problem", "unread"))

    def test_replan_goes_to_manager_and_respects_halt(self):
        self.stall()
        with (
            patch.object(
                self.sup.agents, "diagnose", return_value=dict(decision="replan", message="check interface")
            ) as doctor,
            patch.object(
                self.sup.agents,
                "turn",
                return_value=dict(message="no valid route", action=dict(kind="blocked")),
            ) as manager,
        ):
            self.step()
        self.assertEqual(doctor.call_count, 1)
        self.assertIn(
            "check interface", json.loads(manager.call_args.args[2][0].splitlines()[-1])["feedback"]
        )
        self.assertEqual(self.sup._next()["state"], "blocked")

    def test_budget_is_not_an_invalid_manager_action(self):
        self.stall(1)
        with (
            patch.object(self.sup.agents, "diagnose", side_effect=BudgetExhausted("cap")),
            patch.object(
                self.sup.agents, "turn", return_value=dict(message="stalled", action=dict(kind="blocked"))
            ),
        ):
            with self.assertRaises(BudgetExhausted):
                self.step()
        self.assertFalse(
            self.db.rows("SELECT 1 FROM events WHERE kind IN ('invalid_action','doctor_decision')")
        )
        self.assertFalse(self.sup._next()["blocked"])

    def test_stale_diagnosis_does_not_apply(self):
        self.stall()

        def change(*_):
            self.sup.project.block("child", "manual")
            return dict(decision="retry_prover", message="try again")

        with patch.object(self.sup.agents, "diagnose", side_effect=change):
            self.step()
        self.assertFalse(self.db.pending())
        self.assertTrue(self.db.rows("SELECT 1 FROM events WHERE kind='doctor_stale'"))
        self.assertFalse((self.db.home / "feedback").exists())

    def test_owner_interruption_reuses_unapplied_decision(self):
        self.stall()
        with (
            patch.object(
                self.sup.agents,
                "diagnose",
                return_value=dict(decision="retry_prover", message="review the diagnostic"),
            ),
            patch.object(self.sup.db, "has_messages", return_value=True),
        ):
            self.step()
        self.assertFalse(self.db.pending())
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.step()
        (job,) = self.db.pending()
        self.assertIn("review the diagnostic", job["instruction"])

    def test_fixed_claim_one_last_candidate_across_restart(self):
        self.stall()
        self.sup.fixed = {"problem"}
        self.sup.failures["problem"] = 2
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="retry_prover", message="inspect")
        ) as doctor:
            self.assertTrue(self.sup._rescue_fixed(self.sup._next()))
        self.assertEqual(set(doctor.call_args.args[1]["allowed"]), {"retry_prover", "stop"})
        (job,) = self.db.pending()
        job["result"] = dict(proof="exact bad")
        self.sup = self.reopen()
        self.sup.fixed = self.sup.individual = {"problem"}
        self.sup._reject(job, "still failing")
        self.assertFalse(self.db.pending())
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertTrue(self.sup._rescue_fixed(self.sup._next()))
        self.assertEqual(self.sup._next()["state"], "blocked")

    def test_new_conditional_claim_does_not_pay_for_an_extra_probe(self):
        (job,) = self.db.assign([self.assignment])
        project = self.sup.project
        project.targets["child"]["header"] = "import Std\n" + project.targets["child"]["header"]
        result = dict(message="compose", proof=dict(kind="proof.try_submit", proof="exact Main.seed"))
        with (
            patch.object(self.sup, "_preflight", side_effect=AssertionError("unnecessary probe")),
            patch.object(self.sup.agents, "turn", return_value=result) as model,
        ):
            self.sup._propose(job)
        model.assert_called_once()
        self.assertEqual(self.db.pending()[0]["result"]["proof"], "exact Main.seed")

    def test_repaired_header_drops_stale_handoff_but_keeps_candidate(self):
        (old,) = self.db.assign([self.assignment])
        self.db.job(
            old,
            "rejected",
            "17:733 expected token",
            dict(base="old-header", outcome="handoff", proof="exact Main.seed", progress=policy.NOTE),
        )
        (job,) = self.db.assign([self.assignment])
        probe = dict(ok=False, diagnostics=[dict(line=1, severity="error", message="unsolved goals")])
        with (
            patch.object(LeanTools, "check", return_value=probe) as check,
            patch.object(
                self.sup.agents, "turn", return_value=dict(message="retry", proof="exact Main.seed")
            ) as model,
        ):
            self.sup._propose(job)
        check.assert_called_once()
        model.assert_called_once()
        payload = json.loads(model.call_args.args[2][0].splitlines()[-1])
        self.assertFalse(payload["diagnostics"])
        self.assertNotIn("prior_progress", payload["context"])
        self.assertEqual(payload["previous"], "exact Main.seed")

    def test_preflight_records_premise_location_without_mutating_draft(self):
        (job,) = self.db.assign([self.assignment])
        project = self.sup.project
        job["imports_repaired"] = True
        project.targets["child"]["header"] = "import Std\n" + project.targets["child"]["header"]
        text = project.provisional("problem", ["child"], "skip")
        line, row = next((i, row) for i, row in enumerate(text.splitlines(), 1) if "«Main.seed»" in row)
        error = dict(line=line, column=row.index("Nat") + 1, severity="error", message="expected token")
        with (
            patch.object(LeanTools, "check", return_value=dict(ok=False, diagnostics=[error])),
            patch.object(self.sup.agents, "turn", side_effect=AssertionError("bad premise reached prover")),
        ):
            self.sup._propose(job)
        (job,) = self.db.pending()
        issue = job["result"]["incident"]
        self.assertEqual(issue["location"]["decl"], "Main.seed")
        self.assertIn("Nat", issue["location"]["excerpt"])
        self.assertEqual(issue["first_error"], [line, error["column"]])
        self.assertNotIn("Main.Seed", issue["imports"])
        with self.sup._session(job["agent"], job) as session:
            self.db.job(job, "rejected", job["result"]["message"])
            self.assertEqual(self.sup._issue_context(session, "problem"), issue)
            self.assertFalse(session._saved("problem")["proof"])
            with patch.dict(project.targets["child"], header=self.child["header"]):
                self.assertNotIn("location", self.sup._issue_context(session, "problem"))
            with patch.object(project, "base", return_value="changed"):
                self.assertNotIn("location", self.sup._issue_context(session, "problem"))

    def test_flash_rechecks_the_real_header_before_retrying_an_instance_failure(self):
        p = self.sup.project
        p.release_reservations({"child": p.targets["child"]})
        p.declare(
            "child",
            dict(
                self.child, header=("import Init\ntheorem Main.seed {X : Type} (P : X → Prop) : P ≤ P := by")
            ),
        )
        assignment = dict(self.assignment, goal="child", agent="prover:child")
        (old,) = self.db.assign([assignment])
        base = p.base("child")
        self.db.job(
            old,
            "rejected",
            "error: Main/Seed.lean:2:55: failed to synthesize instance of type class",
            dict(proof="intro x hx; exact hx", outcome="failed", base=base),
        )
        (new,) = self.db.assign([assignment])
        with (
            patch("tenon_runtime.runtime.flash.selected", return_value=True),
            patch.object(self.sup.agents, "turn", side_effect=AssertionError("header error reached prover")),
        ):
            self.sup._propose(new)
        (pending,) = self.db.pending()
        self.assertEqual(pending["result"]["outcome"], "interface")
        self.assertIn("LE", pending["result"]["incident"]["error"])
        self.assertEqual(p.base("child"), base)
        self.assertFalse(self.db.conditions())

    def test_open_goal_probe_cache_is_for_dispatch_only(self):
        (job,) = self.db.assign([self.assignment])
        probe = dict(ok=False, diagnostics=[dict(line=1, severity="error", message="unsolved goals")])
        with (
            self.sup._session(job["agent"], job) as session,
            patch.object(LeanTools, "check", return_value=probe) as check,
        ):
            draft = session.call("proof.read")
            for _ in range(2):
                self.assertIsNone(self.sup._preflight(session, draft))
            check.assert_called_once()
            self.assertNotIn("proof", self.sup.project.show()["goals"]["problem"])
            self.assertEqual(self.db.pending()[0]["state"], "assigned")

    def test_preflight_reopens_once_without_a_model_turn_for_the_retry(self):
        (job,) = self.db.assign([self.assignment])
        job["imports_repaired"] = True
        probe = dict(ok=False, diagnostics=[dict(line=1, severity="error", message="unsolved goals")])
        with (
            patch.object(LeanTools, "check", side_effect=[LeanInputsChanged("stale"), probe]) as check,
            patch.object(
                self.sup.agents, "turn", return_value=dict(message="ok", proof="exact Main.seed")
            ) as model,
        ):
            self.sup._propose(job)
        self.assertEqual(check.call_count, 2)
        model.assert_called_once()
        (record,) = [
            e["data"]
            for e in self.db.events()
            if e["kind"] == "tool_call" and e["data"].get("origin") == "interface_preflight"
        ]
        self.assertEqual((record["lookup_retries"], record["preflight"]), (1, "open"))
        self.assertEqual(self.db.pending()[0]["state"], "delivered")
        self.assertFalse(self.db.conditions())

    def test_preflight_consecutive_input_conflicts_defer_only_this_assignment(self):
        (job,) = self.db.assign([self.assignment])
        job["imports_repaired"] = True
        with (
            patch.object(LeanTools, "check", side_effect=LeanInputsChanged("stale")) as check,
            patch.object(self.sup.agents, "turn", side_effect=AssertionError("stale model turn")),
            self.assertRaises(SessionDeferred),
        ):
            self.sup._propose(job)
        self.assertEqual(check.call_count, 2)
        (record,) = [e["data"] for e in self.db.events() if e["kind"] == "task_deferred"]
        self.assertEqual(record["category"], "lean_inputs")
        self.assertEqual(self.db.pending()[0]["state"], "assigned")
        self.assertFalse(self.sup.failures or self.sup._preflighted or self.db.conditions())

    def test_negative_interface_failure_skips_model_and_is_not_a_refutation(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config, '$.strategy', 'hierarchical')")
        self.sup = self.reopen()
        self.sup.project.refute("child", "check the opposite")
        goal = "child-refutation"
        (job,) = self.db.assign([dict(self.assignment, goal=goal, agent="prover:" + goal)])
        probe = dict(ok=False, diagnostics=[dict(line=1, severity="error", message="Unknown identifier")])
        with (
            patch.object(LeanTools, "check", return_value=probe),
            patch.object(self.sup.agents, "turn", side_effect=AssertionError("broken header reached Prover")),
        ):
            self.sup._propose(job)
        (job,) = self.db.pending()
        self.assertEqual(job["result"]["outcome"], "interface")
        self.sup._reject(job, job["result"]["message"])
        with (
            patch.object(
                self.sup.agents, "diagnose", return_value=dict(decision="stop", message="检查声明")
            ) as doctor,
            patch.object(self.sup, "_notify_doctor") as report,
        ):
            self.assertTrue(self.sup._rescue_fixed(self.sup._next()))
        self.assertEqual(doctor.call_args.args[1]["allowed"], ["stop"])
        self.assertEqual(doctor.call_args.args[1]["refutes"], "child")
        report.assert_called_once_with(goal)
        self.assertFalse(self.sup.project.refutations())
        self.assertFalse(self.sup._rescue_fixed(self.sup._next()))

    def test_negation_helpers_go_to_manager_despite_old_direct_failures(self):
        p = self.sup.project
        p.refute("child", "check negation")
        key = "child-refutation"
        for _ in range(3):
            (job,) = self.db.assign([dict(self.assignment, goal=key, agent="prover:" + key)])
            self.db.job(job, "rejected", "old direct proof", dict(base=p.base(key), outcome="handoff"))
        p.route(
            key,
            "first route",
            [
                dict(
                    id="helper",
                    statement="aux",
                    target=dict(
                        workspace="main",
                        file="Main/Aux.lean",
                        decl="Main.aux",
                        header="import Init\ntheorem Main.aux : True := by",
                    ),
                )
            ],
            steps=[],
        )
        with self.sup._session("manager:helper") as session:
            session.call("task.block", task="helper", reason="bad helper interface")
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("stale history")):
            self.assertIsNone(self.sup._diagnose(key, "error on a different route"))
        action = dict(
            kind="route",
            goal=key,
            via="replace the helper",
            steps=["direct"],
            workspace="main",
            library="Main",
            decl="",
            header="",
            reuse=[],
            children=[],
            reason="helper interface",
            instruction="prove the unchanged negation",
        )
        with (
            patch.object(self.sup, "_rescue", side_effect=AssertionError("wrong scope")),
            patch.object(self.sup.agents, "turn", return_value=dict(message="replace", action=action)),
        ):
            self.sup._direct(self.sup._next(), [dict(id=key, action="revise")], key)
        self.assertFalse(p.load_plan().goals[key].get("children"))
        self.assertNotIn("blocked", p.load_plan().goals[key])
        self.assertFalse(p.refutations())

    def test_doctor_may_request_new_proof_tree_for_an_unchanged_negation(self):
        p = self.sup.project
        p.refute("child", "check")
        goal = "child-refutation"
        original = dict(p.targets[goal])
        with (
            self.sup._session("manager:" + goal) as manager,
            patch.object(
                self.sup.agents, "diagnose", return_value=dict(decision="replan", message="split")
            ) as doctor,
        ):
            self.assertTrue(self.sup._rescue(manager, goal, {}, "inconclusive", forced=True))
        self.assertIn("replan", doctor.call_args.args[1]["allowed"])
        self.assertEqual(management_log(self.db)[1][0]["goal"], goal)
        self.assertEqual(p.targets[goal], original)
        self.assertFalse(p.refutations())

    def caller_failure(self):
        check = caller_source(self.sup.project.targets["problem"])
        return CallerError(
            ["problem"],
            "<stdin>:8:12: error: (deterministic) timeout at `isDefEq`, "
            "maximum number of heartbeats (1000000) has been reached",
            check,
        )

    def test_caller_review_retries_the_same_input_once_and_survives_reopen(self):
        error = self.caller_failure()
        with (
            patch.object(
                self.sup.agents, "diagnose", return_value=dict(decision="retry_caller", message="独立重验")
            ) as doctor,
            patch.object(self.sup, "_work", side_effect=lambda: self.sup._caller_blocked(error)) as work,
        ):
            with self.assertRaises(Halt):
                self.sup._cycle()
            self.assertEqual(work.call_count, 2)
            doctor.assert_called_once()
            self.assertEqual(doctor.call_args.args[1]["allowed"], ["retry_caller", "stop"])
        sup = self.reopen()
        self.assertEqual(sup.project.extended_callers, {"problem": error.source})
        self.assertFalse(sup._review_caller(error))
        with patch.object(sup.project, "_run") as invoke:
            sup.project._verify("main", {"problem": error.source, "child": error.source})
            self.assertIn("--extended-caller=problem", invoke.call_args.args)
            self.assertNotIn("--extended-caller=child", invoke.call_args.args)
            sup.project._verify("main", {"problem": error.source + " "})
            self.assertNotIn("--extended-caller=problem", invoke.call_args.args)
        self.assertFalse(self.db.conditions() or self.db.pending())

    def test_no_retry_of_custom_stale_or_non_timeout_caller(self):
        error = self.caller_failure()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("not eligible")):
            for failure in (
                CallerError(error.goals, "type mismatch", error.source),
                CallerError(error.goals, str(error), error.source + " "),
                CallerError(error.goals, str(error).replace("1000000", "4000000"), error.source),
            ):
                self.assertFalse(self.sup._review_caller(failure))
            self.sup.project.targets["problem"]["check"] = error.source + "#check True\n"
            self.assertFalse(self.sup._review_caller(self.caller_failure()))

    def test_caller_diagnosis_cannot_invoke_prover_or_override_real_error(self):
        error = self.caller_failure()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="retry_prover", message="change theorem")
        ) as doctor:
            self.assertFalse(self.sup._review_caller(error))
            self.assertFalse(self.sup._review_caller(error))
            doctor.assert_called_once()
        self.assertFalse(self.db.pending() or self.sup.project.extended_callers)
