"""Isolated layered plans. No account, external run, model or proof search."""

from concurrent.futures import ThreadPoolExecutor
from threading import Barrier
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime.budget import AwaitResponse
from tenon_runtime.idle_retry import review_scope
from tenon_runtime.scheduling import Policy
from tenon_runtime.stagnation import assess
from . import test_idle_retry as retry
from . import test_mode_policy as policy


class SpareReview(TestCase):
    reopen = retry.IdleRetryTests.reopen
    review = retry.IdleRetryTests.review
    leaf = retry.IdleRetryTests.leaf
    park = retry.IdleRetryTests.park

    def setUp(self):
        retry.IdleRetryTests.setUp(self)
        self.pool = ThreadPoolExecutor(max_workers=4)
        self.addCleanup(self.pool.shutdown)
        self.reviews = {}
        self.seen = set()

    def siblings(self):
        self.sup.project.split("problem", "both", [
            dict(id="peer", kind="leaf", statement="peer", target=dict(
                workspace="main", file="Main/Peer.lean", decl="Main.peer",
                header="import Init\ntheorem Main.peer : (1 : Nat) = 1 := by",
            ))
        ], extend=True)

    def hold(self, key, obstacle="math"):
        self.key = key
        self.sup._feedback("manager:" + key, key, dict(progress=dict(policy.NOTE, obstacle=obstacle)))
        self.park()

    def start(self, *keys):
        self.sup._start_reviews(self.pool, self.reviews, self.seen, {k: object() for k in keys}, None, 4)

    def finish(self, key, *active):
        entry = self.reviews.pop(key)
        entry[0].result(timeout=5)
        self.sup._finish_review(entry, set(active))

    def applied(self):
        return [e["data"]["goal"] for e in self.db.events() if e["kind"] == "doctor_applied"]

    def test_overlapping_reviews_serial_application_and_restart(self):
        self.siblings()
        self.hold("child")
        self.hold("peer")
        both = Barrier(2)

        def answer(key, evidence, *, spare):
            self.assertTrue(spare)
            both.wait(timeout=5)
            return dict(decision="replan", message="inspect")

        with patch.object(self.sup.agents, "diagnose", side_effect=answer):
            self.start()
            self.assertEqual(set(self.reviews), {"child", "peer"})
            for entry in self.reviews.values():
                entry[0].result(timeout=7)
            self.assertFalse(self.applied())
            self.finish("peer")
            self.finish("child", "peer")
        self.assertEqual(self.applied(), ["peer", "child"])
        self.assertTrue(all(not g.get("blocked") for g in self.reopen().project.load_plan().goals.values()))

    def test_independent_worker_does_not_block_and_legacy_stays_legacy(self):
        self.siblings()
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_remove(config,'$.strategy','$.context_scope')")
        self.sup = self.reopen()
        self.hold("child")
        self.db.assign([dict(agent="prover:peer", goal="peer", workspace="main", instruction="try")])
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")):
            self.start("peer")
            self.finish("child", "peer")
            self.start("peer")
        self.assertFalse(self.reviews)
        self.assertEqual(self.applied(), ["child"])
        self.assertEqual(self.db.pending()[0]["goal"], "peer")
        self.assertNotIn("strategy", self.db.info()["config"])

    def test_inflight_parent_and_new_user_intent_cannot_be_overridden(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.start("problem")
            self.assertFalse(self.reviews)
            self.start("peer")
            with patch.object(self.sup.db, "has_messages", return_value=True):
                self.finish("child")
        self.assertFalse(self.applied())

    def test_changed_caller_invalidates_advice_even_without_a_new_child_header(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.start("peer")
            self.reviews["child"][0].result(timeout=5)
            self.sup.project.block("problem", "manual")
            self.finish("child")
        self.assertFalse(self.applied())
        self.assertEqual(self.sup.project.load_plan().items["problem"]["blocked"], "manual")

    def test_pending_parent_at_commit_keeps_the_hold(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.start("peer")
            self.reviews["child"][0].result(timeout=5)
            self.db.assign([self.assignment])
            self.finish("child")
        self.assertFalse(self.applied())

    def test_shared_unfinished_premise_is_an_overlap(self):
        self.siblings()
        self.leaf("(2 : Nat) = 2")
        self.sup.project.route("peer", "shared", ["aux"], steps=[], reason="reuse")
        self.hold("child")
        p = self.sup.project.load_plan()
        guard = review_scope(self.sup.project, p, "child", 2, 1)
        self.assertTrue(guard.conflicts(p, ["peer"]))
        self.assertTrue(guard.conflicts(p, ["problem"]))
        self.assertTrue(guard.conflicts(p, ["aux"]))

    def test_last_turn_is_never_taken_by_spare_review(self):
        with self.db.connect(write=True) as c:
            c.execute("UPDATE run SET config=json_set(config,'$.max_turns',1)")
        with self.assertRaises(AwaitResponse):
            self.db.begin_turn("doctor:child", "diagnose", role="doctor", spare=True)
        self.assertEqual(self.db.info()["config"].get("charged_turns", 0), 0)
        self.assertFalse(any(e["kind"] == "model_request" for e in self.db.events()))

    def test_low_capacity_serial_economy_and_resource_wait_do_not_speculate(self):
        self.siblings()
        self.hold("child")
        # Older journals can contain typed resource reports outside today's model schema.
        self.db.event("progress_report", "manager:peer", goal="peer", obstacle="resource")
        self.key = "peer"
        self.park()
        for strategy, mode in [("solo", "fast"), ("direct", "fast"), ("auto", "economy")]:
            with patch.object(self.sup, "policy", Policy(strategy, 4, mode)):
                self.start("peer")
                self.assertFalse(self.reviews)
        with patch.object(self.sup.agents, "limit", 1):
            self.start("peer")
        self.start("child")
        self.assertFalse(self.reviews)

    def test_uninformative_auxiliary_still_gets_one_interface_review_not_progress(self):
        self.leaf("True")
        self.review()
        self.hold("aux", "engineering")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="audit_interface", message="inspect")):
            self.assertTrue(self.sup._continue_idle())
        self.assertEqual(self.applied(), ["aux", "aux"])
        self.hold("aux", "engineering")
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertFalse(self.sup._continue_idle())
        self.assertEqual(assess(self.db)["work_ms"], 0)

    def test_scheduler_launches_two_real_slots_and_drains_before_return(self):
        self.siblings()
        self.hold("child")
        self.hold("peer")
        from .test_waiting_callers import WaitingCallers
        WaitingCallers.wait(self)
        self.db.state("running")
        both = Barrier(2)

        def turn(*args, **kwargs):
            both.wait(timeout=5)
            return dict(decision="stop", message="wait")

        with patch.object(self.sup.agents, "_turn", side_effect=turn):
            self.sup._advance()
        self.assertCountEqual(self.applied(), ["child", "peer"])
        self.assertEqual(len([e for e in self.db.events() if e["kind"] == "model_request"
                              and e["data"].get("spare_review")]), 2)

    def test_answered_message_also_expires_advice(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.start("peer")
            self.reviews["child"][0].result(timeout=5)
            self.db.send("new user intent")
            self.db.reply(self.db.messages(), "received")
            self.finish("child")
        self.assertFalse(self.applied())

    def test_new_commission_during_review_never_reopens_a_previous_hold(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="replan", message="inspect")):
            self.start("peer")
            self.reviews["child"][0].result(timeout=5)
            self.db.event("commission", "owner")
            self.finish("child")
            self.start("peer")
        self.assertFalse(self.applied())
        self.assertFalse(self.reviews)

    def test_pending_decision_pressure_queue_and_fixed_scope_win(self):
        self.siblings()
        self.hold("child")
        with patch.object(self.sup.db, "decisions", return_value=[dict(state="pending")]):
            self.start("peer")
        with patch.object(self.sup.queue, "lean_snapshot", return_value=dict(pressure=True)):
            self.start("peer")
        with patch.object(self.sup.agents, "waiting", [object()]):
            self.start("peer")
        with patch.object(self.sup, "fixed", {"child"}):
            self.start("peer")
        self.assertFalse(self.reviews)
        self.assertFalse(self.seen)
