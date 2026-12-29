"""Synthetic layered runs. A failed reviewed retry may inform its direct caller once."""

import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import blocked
from tenon_runtime.scope import layered_frontier, management_log
from tenon_runtime.state import encode

from . import test_mode_policy as policy


class WaitingCallers(TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def test_scoped_manager_checks_actual_interface_even_on_continuation(self):
        from tenon_runtime.protocol import manager_request

        task = dict(id="root", action="split", statement="synthetic")
        contexts = {"root": dict(task=task, manager=dict(level=0))}
        for continuation in (True, False):
            prompt, _ = manager_request(
                dict(state="open"), contexts, [], [], [], None, "", continuation=continuation
            )
            self.assertIn("核验只覆盖实际声明", prompt)
            self.assertIn("禁止用恒真结论占位", prompt)

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        mute = patch.object(type(self.sup), "_notify_doctor")
        mute.start()
        self.addCleanup(mute.stop)

    def block(self):
        with self.sup._session("manager:child") as session:
            session._model_call("task.block", task="child", reason="failed handoff")

    def wait(self):
        reply = dict(message="wait", action=dict(kind="task.block", task="problem", reason="await child"))
        with patch.object(self.sup.agents, "turn", return_value=reply):
            self.sup._direct(
                self.sup._next(), [dict(id="problem", action="revise", revising=True)], "problem"
            )

    def retried(self):
        self.block()
        self.wait()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")
        ) as ask:
            self.assertTrue(self.sup._review_idle())
            self.assertEqual(ask.call_args.args[0], "child")
        # A Manager consumes the scheduler's self-directed retry issue on
        # returning the child. Mirror the normal acknowledgment after its tool.
        cursor = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
        self_issue = [i for i in management_log(self.db)[1] if i["goal"] == "child"]
        self.block()
        self.sup._ack_issues("manager:child", self_issue, "blocked", cursor)
        self.wait()
        self.assertFalse(self.sup._next()["ready"])

    def callers(self, fixed=(), frozen=()):
        p = self.sup.project
        found = {}
        list(blocked.reviewable(self.db, p, p.load_plan(), fixed, callers=found, frozen=frozen))
        return found

    def test_one_review_survives_restart_without_unblocking_or_discarding_conditional(self):
        self.retried()
        (job,) = self.db.assign([self.assignment])
        self.db.job(job, "conditional", result=dict(premises=["child"]))
        before = self.sup.project.load_plan().data
        self.sup = self.reopen()
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="replan", message="check interface")
        ) as ask:
            self.assertTrue(self.sup._review_idle())
            ask.assert_called_once()
            key, evidence = ask.call_args.args
            self.assertEqual(key, "problem")
            self.assertEqual(evidence["allowed"], ["stop", "replan"])
            self.assertEqual(
                evidence["blocked_dependencies"], [dict(source="child", detail="failed handoff")]
            )
        self.sup = self.reopen()
        self.assertEqual(self.sup.project.load_plan().data, before)
        held = self.db.conditions()
        self.assertEqual([j["goal"] for j in held], ["problem"])
        ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], held, self.sup.fixed)
        self.assertEqual([(t["id"], t["revising"]) for t in ready], [("problem", True)])
        self.wait()
        self.assertFalse(management_log(self.db)[1])
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("replayed")) as ask:
            self.assertFalse(self.sup._review_idle())
            ask.assert_not_called()
        self.assertEqual(self.sup.project.load_plan().data, before)
        self.assertEqual(len(self.db.conditions()), 1)

    def test_no_wake_for_first_wait_or_unreviewed_hold(self):
        self.block()
        self.wait()
        self.assertFalse(self.callers())
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")
        ) as ask:
            self.assertFalse(self.sup._review_idle())
            self.assertEqual(ask.call_count, 1)
            self.assertEqual(ask.call_args.args[0], "child")
        self.assertFalse(self.callers())

    def test_stop_is_final_even_if_wait_replayed(self):
        self.retried()
        self.assertEqual(list(self.callers()), ["problem"])
        with patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")
        ) as ask:
            self.assertFalse(self.sup._review_idle())
            self.assertFalse(self.sup._review_idle())
            ask.assert_called_once()
        self.assertFalse(management_log(self.db)[1])
        self.assertTrue(self.sup.project.load_plan().items["child"]["blocked"])

    def test_legacy_run_allows_current_receipts(self):
        with self.db.connect(write=True) as c:
            c.execute("UPDATE run SET config=json_remove(config,'$.strategy')")
        self.sup = self.reopen()
        self.retried()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="check")):
            self.assertTrue(self.sup._review_idle())
        self.assertEqual(management_log(self.db)[1][0]["source"], "child")

    def test_only_an_authenticated_chain_can_reach_the_caller(self):
        self.retried()
        for kind, delta in [
            ("branch_reopened", dict(cause="replan")),
            ("doctor_applied", dict(decision="stop")),
            ("doctor_applied", dict(idle=False)),
            ("tool_call", dict(run_id="other")),
            ("tool_call", dict(channel="other")),
            ("tool_call", dict(origin="direct")),
            ("issue_opened", dict(call_id="0" * 24)),
            ("issue_handled", dict(actor_type="human")),
            ("issue_handled", dict(action="route")),
            ("issue_handled", dict(task_id="replan:other")),
            ("issue_handled", dict(detail="different")),
        ]:
            with self.subTest(kind=kind, delta=delta):
                tool = " AND json_extract(data,'$.tool')='task.block'" if kind == "tool_call" else ""
                row = self.db.rows(
                    "SELECT id,data FROM events WHERE kind=?" + tool + " ORDER BY id DESC LIMIT 1", (kind,)
                )[0]

                def write(data):
                    with self.db.connect(write=True) as c:
                        c.execute("UPDATE events SET data=? WHERE id=?", (data, row["id"]))

                write(encode(json.loads(row["data"]) | delta))
                try:
                    self.assertFalse(self.callers())
                finally:
                    write(row["data"])
        self.assertTrue(self.callers())

    def test_fixed_frozen_pending_and_manual_barriers(self):
        self.retried()
        for key in ["problem", "child"]:
            self.assertFalse(self.callers(fixed=[key]))
            self.assertFalse(self.callers(frozen=[key]))
        (job,) = self.db.assign([self.assignment])
        self.assertFalse(self.callers())
        self.db.job(job, "rejected")
        self.assertTrue(self.callers())
        self.sup.project.block("problem", "manual")
        self.assertFalse(self.callers())

    def test_new_mandate_and_copy_do_not_reuse_old_evidence(self):
        self.retried()
        event = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
        with self.db.connect(write=True) as c:
            c.execute(
                "UPDATE run SET config=json_set(config,'$.progress_origin',json_object('revision',1,'event',?))",
                (event,),
            )
        self.assertFalse(self.callers())
        with self.db.connect(write=True) as c:
            c.execute("UPDATE run SET config=json_remove(config,'$.progress_origin')")
        self.assertTrue(self.callers())
        self.db.event("commission", "owner", revision=2)
        self.assertFalse(self.callers())

    def test_resolution_during_review_discards_advice(self):
        self.retried()

        def close(*_):
            self.db.event(
                "issue_resolved", "system:verifier", goal="problem", source="child", action="verified"
            )
            return dict(decision="replan", message="stale")

        with patch.object(self.sup.agents, "diagnose", side_effect=close):
            self.assertTrue(self.sup._review_idle())
        self.assertFalse(self.callers())
        self.assertFalse(management_log(self.db)[1])
        self.assertFalse(
            self.db.rows("SELECT 1 FROM events WHERE kind='doctor_applied' AND agent='doctor:problem'")
        )

    def test_post_wait_route_change_invalidates_receipt(self):
        self.retried()
        self.assertTrue(self.callers())
        self.db.event("route", "manager:problem", goal="problem")
        self.assertFalse(self.callers())

    def test_watched_caller_cannot_be_replanned(self):
        self.retried()
        self.assertTrue(self.callers())
        self.db.event("reference_wait", "system:scheduler", goal="problem", watch=dict(queries=["pending"]))
        self.assertFalse(self.callers())

    def test_pause_names_holds_without_claiming_a_stall(self):
        self.sup.project.block("child", "operator")
        state, detail = self.sup._idle_state("partial")
        self.assertEqual(state, "paused")
        self.assertIn("1 项不满足自主复查条件", detail)
        recorded = self.db.events()[-1]["data"]
        self.assertEqual(recorded["protected_holds"], 1)
        self.assertEqual(recorded["operational_holds"], 0)
        self.assertFalse(recorded["eligible"])

    def test_pending_decision_or_inbox_never_opens_caller_issue(self):
        self.retried()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("pending")):
            with patch.object(self.sup.db, "decisions", return_value=[dict(state="pending")]):
                self.assertFalse(self.sup._review_idle())
            with patch.object(self.sup.db, "has_messages", return_value=True):
                self.assertFalse(self.sup._review_idle())
        self.assertFalse(management_log(self.db)[1])

    def test_replayed_identical_wait_is_not_a_new_report(self):
        self.retried()
        wait = next(
            e
            for e in reversed(self.db.events())
            if e["kind"] == "issue_handled" and e["agent"] == "manager:problem"
        )
        self.db.event("issue_handled", "manager:problem", **wait["data"])
        self.assertFalse(self.callers())
