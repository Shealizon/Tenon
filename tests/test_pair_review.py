"""Unresolved sibling checks remain frozen while the consumer reviews its own work."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr
import io
import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import blocked, refutation_notice
from tenon_runtime.scope import management_log, layered_frontier
from . import test_mode_policy as policy
from . import test_waiting_callers as callers


class PairReview(TestCase):
    reopen = policy.SchedulingJournalTests.reopen
    wait = callers.WaitingCallers.wait
    check = "child-refutation"

    def setUp(self):
        callers.WaitingCallers.setUp(self)

    def pair(self, *, legacy=True, wait=True):
        with self.sup._session("manager:child") as session:
            session._model_call("task.refute", task="child", reason="private-objection")
        if legacy:
            self.rewrite("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                         "json_remove(data,'$.refutation_digest')")
        self.hold()
        if wait:
            self.wait()

    def hold(self, reason="private-check"):
        with self.sup._session("manager:" + self.check) as session:
            session._model_call("task.block", task=self.check, reason=reason)

    def rewrite(self, where, expression):
        with self.db.connect(write=True) as db:
            changed = db.execute("UPDATE events SET data=" + expression + " WHERE " + where)
            self.assertGreater(changed.rowcount, 0)

    def choices(self, *active):
        p = self.sup.project.load_plan()
        return list(self.sup._pair_scopes(p, set(active), set(), blocked._boundary(self.db), lambda _: None))

    def test_legacy_structure_only_once_preserves_conditional_and_both_leaves(self):
        self.pair()
        p = self.sup.project
        self.assertIsNone(refutation_notice.for_review(self.db, p, p.load_plan(), self.check, 1))
        self.assertEqual(blocked._blocks(self.db, p, p.load_plan(), set(), checks=True), {})
        self.db.event("doctor_applied", "doctor:" + self.check, goal=self.check, decision="stop",
                      fingerprint=blocked.review_fingerprint(p, p.load_plan(), self.check))
        job, = self.db.assign([self.assignment])
        self.db.job(job, "conditional", result=dict(premises=["child"]))
        before = p.load_plan().data
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")) as ask:
            self.assertTrue(self.sup._continue_idle())
            ask.assert_called_once()
            key, evidence = ask.call_args.args
            self.assertEqual(key, "problem")
            self.assertEqual(evidence["allowed"], ["stop", "replan"])
            self.assertNotIn("private-", str(evidence))
            self.assertNotIn("objection", evidence)
        self.sup = self.reopen()
        self.assertEqual(self.sup.project.load_plan().data, before)
        self.assertEqual(len(self.db.conditions()), 1)
        issues = management_log(self.db)[1]
        self.assertNotIn("private-", str(issues))
        self.assertEqual([(i["goal"], i["source"]) for i in issues], [("problem", "child")])
        ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], self.db.conditions(), set())
        self.assertEqual([(t["id"], t["revising"]) for t in ready], [("problem", True)])
        self.wait()
        self.assertFalse(self.choices())
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("repeat")):
            self.assertFalse(self.sup._continue_idle())

    def test_new_signed_check_has_priority(self):
        self.pair(legacy=False)
        p = self.sup.project
        self.assertTrue(refutation_notice.for_review(self.db, p, p.load_plan(), self.check, 1))
        self.assertFalse(self.choices())
        self.db.event("doctor_applied", "doctor:" + self.check, goal=self.check, decision="stop",
                      fingerprint=blocked.review_fingerprint(p, p.load_plan(), self.check))
        self.assertEqual(len(self.choices()), 1)

    def test_stop_and_repeated_explanation_do_not_refresh(self):
        self.pair()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")) as ask:
            self.assertFalse(self.sup._continue_idle())
            ask.assert_called_once()
            self.assertFalse(self.sup._continue_idle())
        self.sup.project.resume(self.check)
        self.hold("another explanation")
        self.wait()
        self.sup = self.reopen()
        self.assertFalse(self.choices())

    def test_requires_current_authenticated_consumer_and_receipts(self):
        self.pair(wait=False)
        self.assertFalse(self.choices())
        self.wait()
        self.assertTrue(self.choices())
        for where, change in [
            ("kind='issue_handled'", "json_set(data,'$.actor_type','human')"),
            ("kind='issue_opened'", "json_set(data,'$.call_id','123')"),
            ("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
             "json_set(data,'$.refutation_digest','invalid')"),
            ("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
             "json_set(data,'$.run_id','elsewhere')"),
            ("kind='tool_call' AND json_extract(data,'$.tool')='task.block'",
             "json_set(data,'$.origin','direct')"),
        ]:
            with self.subTest(change=change):
                data = self.db.rows("SELECT id,data FROM events WHERE " + where)
                self.rewrite(where, change)
                self.assertFalse(self.choices())
                with self.db.connect(write=True) as db:
                    for row in data:
                        db.execute("UPDATE events SET data=? WHERE id=?", (row["data"], row["id"]))
        self.assertTrue(self.choices())
        self.db.event("commission", "owner")
        self.assertFalse(self.choices())

    def test_fixed_watched_pending_and_inflight(self):
        self.pair()
        for key in ("child", self.check, "problem"):
            for field, value in [("fixed", {key}), ("given", {key: 1}), ("_watches", {key: {}})]:
                with patch.object(self.sup, field, value):
                    self.assertFalse(self.choices())
            self.assertFalse(self.choices(key))
        self.db.assign([self.assignment])
        self.assertFalse(self.choices())

    def independent(self):
        def leaf(name):
            return dict(id=name, kind="leaf", statement=name, target=dict(
                workspace="main", file=f"Main/{name}.lean", decl=f"Main.{name}",
                header=f"import Init\ntheorem Main.{name} : (1 : Nat) = 1 := by",
            ))
        self.sup.project.split("problem", "both", [leaf("peer")], extend=True)
        self.sup.project.split("child", "sub", [leaf("inner")])
        self.check = "inner-refutation"
        with self.sup._session("manager:inner") as session:
            session._model_call("task.refute", task="inner", reason="private-objection")
        self.rewrite("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                     "json_remove(data,'$.refutation_digest')")
        self.hold()
        reply = dict(message="wait", action=dict(kind="task.block", task="child", reason="pending"))
        with patch.object(self.sup.agents, "turn", return_value=reply):
            self.sup._direct(self.sup._next(), [dict(id="child", action="revise", revising=True)], "child")

    def dispatch(self):
        with ThreadPoolExecutor(max_workers=2) as pool:
            reviews = {}
            self.sup._start_reviews(pool, reviews, set(), {"peer": object()}, None, 4)
            self.assertEqual(list(reviews), ["child"])
            entry = reviews["child"]
            entry[0].result(timeout=5)
            return entry

    def test_real_spare_slot_respects_writer_and_persists_once(self):
        self.independent()
        self.assertFalse(self.choices("problem"))
        self.assertTrue(self.choices("peer"))
        with patch.object(self.sup.agents, "_turn", return_value=dict(decision="replan", message="inspect")):
            entry = self.dispatch()
        self.assertFalse(management_log(self.db)[1])
        self.sup._finish_review(entry, {"peer"})
        self.assertEqual(management_log(self.db)[1][0]["goal"], "child")
        kinds = [e["kind"] for e in self.db.events() if e["data"].get("spare_review")]
        self.assertEqual(kinds, ["model_request", "doctor_applied"])
        self.sup = self.reopen()
        self.assertFalse(self.choices())

    def test_expired_result_cannot_race_ancestor(self):
        self.independent()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            entry = self.dispatch()
        self.sup._finish_review(entry, {"problem"})
        self.assertFalse(management_log(self.db)[1])

    def test_changed_user_intent_expires_review_even_when_answered(self):
        self.independent()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            entry = self.dispatch()
        self.db.send("update")
        self.db.reply(self.db.messages(), "seen")
        self.sup._finish_review(entry, set())
        self.assertFalse(management_log(self.db)[1])

    def test_initial_single_candidate_stays_on_idle_path_and_trace_is_private(self):
        self.pair()
        before = len(self.db.events())
        out = io.StringIO()
        with redirect_stderr(out), ThreadPoolExecutor(max_workers=2) as pool:
            reviews = {}
            for _ in range(2):
                self.sup._start_reviews(pool, reviews, set(), {}, None, 4)
        self.assertFalse(reviews)
        self.assertEqual(len(self.db.events()), before)
        scans = [json.loads(line.split(" ", 1)[1]) for line in out.getvalue().splitlines()]
        self.assertEqual([s["pairs"] for s in scans if s["event"] == "scan"], [1])
        self.assertNotIn("private-", out.getvalue())
        self.assertNotIn(self.check, out.getvalue())

    def test_two_independent_evaluations_overlap_in_scheduler(self):
        from threading import Barrier

        self.independent()
        with self.sup._session("manager:peer") as session:
            session._model_call("task.block", task="peer", reason="unrelated")
        self.wait()
        self.db.state("running")
        both = Barrier(2)

        def answer(*args, **kwargs):
            both.wait(timeout=5)
            return dict(decision="stop", message="wait")

        with patch.object(self.sup.agents, "_turn", side_effect=answer):
            self.sup._advance()
        applied = [e["data"]["goal"] for e in self.db.events()
                   if e["kind"] == "doctor_applied" and e["data"].get("spare_review")]
        self.assertCountEqual(applied, ["peer", "child"])

    def test_cannot_override_new_hold_or_change_of_commission(self):
        self.independent()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            entry = self.dispatch()
        self.db.event("commission", "owner")
        self.sup._finish_review(entry, set())
        self.assertFalse(management_log(self.db)[1])

    def test_ancestor_hold_during_review_and_after_restart(self):
        self.independent()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            entry = self.dispatch()
        self.sup.project.block("problem", "operator")
        self.sup._finish_review(entry, set())
        self.assertFalse(management_log(self.db)[1])
        self.sup = self.reopen()
        self.assertFalse(self.choices())

    def test_rebuild_after_interruption_reuses_decision_without_second_call(self):
        self.pair()
        scope, = self.choices()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.assertTrue(self.sup._paired_advice(scope, spare=False))
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertTrue(self.sup._continue_idle())
        self.assertEqual(len(management_log(self.db)[1]), 1)

    def test_unfinished_sibling_in_same_scope_keeps_ordinary_priority(self):
        from .test_spare_review import SpareReview

        SpareReview.siblings(self)
        self.pair()
        self.assertFalse(self.choices())
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("premature")):
            self.assertFalse(self.sup._continue_idle())

    def test_bad_notice_does_not_fall_back_to_legacy(self):
        self.pair(legacy=False)
        self.rewrite("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                     "json_set(data,'$.refutation_digest',null)")
        self.assertFalse(self.choices())

    def test_conflicting_parent_job_wins_even_after_advice(self):
        self.pair()
        scope, = self.choices()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            decision = self.sup._paired_advice(scope, spare=False)
        self.db.assign([self.assignment])
        self.assertFalse(self.sup._finish_pair(scope, decision, 0, (), spare=False))
        self.assertFalse(management_log(self.db)[1])
