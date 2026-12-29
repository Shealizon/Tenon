"""The last idle decision must account for a result that cannot arrive."""

from contextlib import redirect_stderr
import io
import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import idle_retry
from tenon_runtime.runtime import IdleHalt
from tenon_runtime.scope import layered_frontier, management_log

from . import test_pair_review as pairs
from . import test_waiting_callers as callers


class WaitProducers(TestCase):
    setUp = pairs.PairReview.setUp
    reopen = pairs.PairReview.reopen
    check = pairs.PairReview.check
    pair = pairs.PairReview.pair
    hold = pairs.PairReview.hold
    wait = pairs.PairReview.wait
    rewrite = pairs.PairReview.rewrite
    independent = pairs.PairReview.independent
    block = callers.WaitingCallers.block

    def stop(self, *, pair=True):
        if pair:
            self.pair()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")):
            self.assertFalse(self.sup._continue_idle())
        self.assertFalse(management_log(self.db)[1])

    def issues(self):
        return management_log(self.db)[1]

    def test_checkpoint_stop_offers_manager_once_and_preserves_proofs(self):
        self.pair()
        job, = self.db.assign([self.assignment])
        self.db.job(job, "conditional", result=dict(premises=["child"]))
        self.stop(pair=False)
        self.sup = self.reopen()
        before = self.sup.project.load_plan().data
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertTrue(self.sup._return_idle_wait())
            self.sup = self.reopen()
            self.assertFalse(self.sup._return_idle_wait())
            self.assertEqual(self.sup.project.load_plan().data, before)
            self.assertEqual([j["goal"] for j in self.db.conditions()], ["problem"])
            self.assertNotIn("private-", str(self.issues()))
            ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], self.db.conditions(), set())
            self.assertEqual([(r["id"], r["revising"]) for r in ready], [("problem", True)])
            self.wait()
            self.assertFalse(self.issues())
            self.sup = self.reopen()
            self.assertFalse(self.sup._continue_idle())
            self.assertFalse(self.sup._return_idle_wait())
            self.assertEqual(self.sup.project.load_plan().data, before)

    def test_ordinary_retried_wait_is_covered_without_a_negative(self):
        callers.WaitingCallers.retried(self)
        self.stop(pair=False)
        self.assertTrue(self.sup._return_idle_wait())
        self.assertEqual([(i["goal"], i["source"]) for i in self.issues()], [("problem", "child")])
        self.wait()
        self.assertFalse(self.sup._return_idle_wait())

    def test_old_decision_cannot_back_a_second_explanation(self):
        self.stop()
        self.sup.project.resume(self.check)
        self.hold("other")
        self.wait()
        self.assertFalse(self.sup._return_idle_wait())

    def test_requires_the_current_mandate_and_untampered_decision(self):
        self.stop()
        for kind, field in [
            ("doctor_applied", "actor"), ("doctor_applied", "dependency_review"),
            ("doctor_applied", "caller_review"), ("doctor_decision", "actor_type"),
            ("doctor_decision", "task_id"), ("doctor_decision", "version"),
            ("doctor_decision", "decision"), ("doctor_decision", "fingerprint"),
        ]:
            with self.subTest(kind=kind, field=field):
                with self.db.connect(write=True) as db:
                    row = db.execute("SELECT id,data FROM events WHERE kind=?", (kind,)).fetchone()
                    db.execute("UPDATE events SET data=json_remove(data,?) WHERE id=?", ("$." + field, row["id"]))
                self.assertFalse(self.sup._return_idle_wait())
                with self.db.connect(write=True) as db:
                    db.execute("UPDATE events SET data=? WHERE id=?", (row["data"], row["id"]))
        self.db.event("commission", "owner")
        self.assertFalse(self.sup._return_idle_wait())
        self.assertFalse(self.issues())

    def test_invalid_digest_cannot_be_reclassified_as_a_wait(self):
        self.stop()
        self.rewrite("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                     "json_set(data,'$.refutation_digest','invalid')")
        self.assertFalse(self.sup._return_idle_wait())

    def test_invalid_doctor_reply_cannot_create_a_manager_job(self):
        self.pair()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="unknown")):
            self.assertFalse(self.sup._continue_idle())
        self.assertFalse(self.sup._return_idle_wait())

    def test_busy_queue_held_resource_and_running_job_win(self):
        self.stop()
        for field, value in [("_check_wait", {5: "child"}), ("route_wait", {"problem"}),
                             ("_priority", {"goal": "problem"})]:
            with patch.object(self.sup, field, value):
                self.assertFalse(self.sup._return_idle_wait())
        self.db.assign([self.assignment])
        self.assertFalse(self.sup._return_idle_wait())
        self.assertFalse(self.issues())

    def test_ready_sibling_retains_priority(self):
        self.independent()
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="stop", message="waiting")):
            entry = pairs.PairReview.dispatch(self)
            self.sup._finish_review(entry, {"peer"})
        self.assertFalse(self.sup._return_idle_wait())
        self.assertFalse(self.issues())

    def test_external_watch_fixed_and_manual_holds(self):
        self.stop()
        for key in ("child", "problem", self.check):
            for field, items in [("_watches", {key: dict(watch=dict(queries=["paper"]))}),
                                 ("fixed", {key}), ("given", {key: True})]:
                with patch.object(self.sup, field, items):
                    self.assertFalse(self.sup._return_idle_wait())
        self.sup.project.block("problem", "manual")
        self.assertFalse(self.sup._return_idle_wait())

    def test_structured_resource_wait_does_not_call_manager(self):
        self.stop()
        self.db.event("progress_report", "manager:" + self.check, goal=self.check,
                      obstacle="resource", recommendation="wait")
        self.assertFalse(self.sup._return_idle_wait())
        self.assertFalse(self.issues())

    def test_user_input_including_answered_message_invalidates_the_stop(self):
        self.stop()
        self.db.send("change")
        self.assertFalse(self.sup._return_idle_wait())
        self.db.reply(self.db.messages(), "seen")
        self.assertFalse(self.sup._return_idle_wait())

    def test_concurrent_event_before_publish_loses_no_update(self):
        self.stop()
        original = idle_retry.current_stop

        def new_issue(*args):
            result = original(*args)
            self.db.event("issue_opened", "manager:child", goal="problem", source="child", detail="new")
            return result

        with patch.object(idle_retry, "current_stop", side_effect=new_issue):
            self.assertFalse(self.sup._return_idle_wait())
        self.assertEqual([i["detail"] for i in self.issues()], ["new"])

    def test_prolonged_and_unavailable_are_not_overridden(self):
        self.stop()
        for status in [dict(prolonged=True), dict(prolonged=False, unavailable=True)]:
            with patch("tenon_runtime.stagnation.assess", return_value=status):
                self.assertFalse(self.sup._return_idle_wait())

    def test_real_scheduler_gives_disposition_before_idle_delivery(self):
        self.pair()
        self.db.state("running")
        out = io.StringIO()
        reply = dict(message="external input", action=dict(kind="task.block", task="problem", reason="need input"))
        with redirect_stderr(out), patch.object(
            self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")
        ) as ask, patch.object(self.sup.agents, "turn", return_value=reply) as manager:
            with self.assertRaises(IdleHalt):
                self.sup._work()
            ask.assert_called_once()
            manager.assert_called_once()
        records = [json.loads(line[7:]) for line in out.getvalue().splitlines() if line.startswith("review ")]
        returned = [r for r in records if r["event"] == "wait" and r["result"] == "returned"]
        self.assertEqual(len(returned), 1)
        self.assertNotIn("private-", str(records))
        self.assertFalse(self.issues())
        self.assertFalse(any(e["kind"] == "review" for e in self.db.events()))
        self.assertEqual([e["data"].get("manager_reason") for e in self.db.events()
                          if e["kind"] == "issue_handled" and e["data"].get("reopened")], ["need input"])

    def test_multiple_premises_are_handed_back_as_one_manager_task(self):
        self.sup.project.split("problem", "two", [dict(
            id="peer", kind="leaf", statement="peer", target=dict(
                workspace="main", file="Main/peer.lean", decl="Main.peer",
                header="import Init\ntheorem Main.peer : (2 : Nat) = 2 := by",
            ),
        )], extend=True)
        self.pair(wait=False)
        with self.sup._session("manager:peer") as session:
            session._model_call("task.refute", task="peer", reason="private-peer")
        self.rewrite("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                     "json_remove(data,'$.refutation_digest')")
        self.check = "peer-refutation"
        self.hold()
        self.wait()
        self.stop(pair=False)
        self.assertTrue(self.sup._return_idle_wait())
        self.assertCountEqual([i["source"] for i in self.issues()], ["peer", "child"])
        tasks = layered_frontier(self.db, self.sup.project, self.sup._next(), [], [], set())
        self.assertEqual([t["id"] for t in tasks], ["problem"])
        self.wait()
        self.assertFalse(self.sup._return_idle_wait())

    def test_out_of_budget_does_not_consume_manager_disposition(self):
        from tenon_runtime.runtime import BudgetExhausted

        self.stop()
        with patch("tenon_runtime.budget.snapshot", return_value=dict(reason="empty")):
            with self.assertRaises(BudgetExhausted):
                self.sup._return_idle_wait()
        self.assertFalse(self.issues())
        self.assertTrue(self.sup._return_idle_wait())

    def test_interruption_during_publication_rolls_back(self):
        from tenon_runtime.state import record

        self.stop()

        def interrupt(*args, **kwargs):
            record(*args, **kwargs)
            raise OSError("interrupted")

        with patch("tenon_runtime.runtime.record", side_effect=interrupt):
            with self.assertRaises(OSError):
                self.sup._return_idle_wait()
        self.assertFalse(self.issues())
        self.sup = self.reopen()
        self.assertTrue(self.sup._return_idle_wait())
        self.wait()
        self.assertFalse(self.sup._return_idle_wait())

    def test_pending_decision_and_closed_mandate_remain_protected(self):
        self.stop()
        with self.db.connect(write=True) as db:
            db.execute("INSERT INTO decisions(time,question) VALUES ('now','external input')")
        self.assertFalse(self.sup._return_idle_wait())
        self.assertFalse(self.issues())

    def test_spent_interface_not_refreshed_by_repeated_receipts(self):
        self.stop()
        self.assertTrue(self.sup._return_idle_wait())
        self.wait()
        # Simulate replay of the original child handoff, without changing the
        # authoritative scheduler issue that consumed this interface.
        with self.db.connect(write=True) as db:
            db.execute("""INSERT INTO events(time,kind,agent,data)
                          SELECT time,kind,agent,data FROM events
                          WHERE (kind IN ('issue_handled','issue_opened') AND json_extract(data,'$.reopened') IS NULL)
                             OR (kind='tool_call' AND json_extract(data,'$.tool')='task.block')
                          ORDER BY id""")
        with redirect_stderr(io.StringIO()) as trace:
            self.assertFalse(self.sup._return_idle_wait())
        self.assertIn("already_returned", trace.getvalue())
        self.assertFalse(self.issues())
