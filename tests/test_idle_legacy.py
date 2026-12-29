"""An older layered run must still be able to make progress under an early composition."""

from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import blocked
from tenon_runtime.scope import management_log

from . import test_mode_policy as policy


class LegacyIdleTests(TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def legacy(self):
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_remove(config, '$.strategy')")
        return self.reopen()

    def hold(self, sup, key):
        with sup._session("manager:" + key) as session:
            session.call("task.block", task=key, reason="no solution")

    def test_authenticated_parent_can_release_child_without_changes(self):
        sup = self.legacy()
        self.hold(sup, "problem")
        sup = self.reopen()
        self.assertFalse(sup._next()["ready"])
        with patch.object(
            sup.agents, "diagnose", return_value=dict(decision="defer", message="wait")
        ) as call:
            self.assertTrue(sup._review_idle())
            call.assert_called_once()
            self.assertIn("defer", call.call_args.args[1]["allowed"])
        resumed = self.reopen()
        self.assertEqual([r["id"] for r in resumed._next()["ready"]], ["child"])
        self.assertNotIn("strategy", self.db.info()["config"])
        self.assertNotIn("proof", resumed.project.load_plan().items["problem"])

    def test_review_can_defer_to_a_grandchild_through_waiting_parent(self):
        sup = self.legacy()
        target = dict(
            workspace="main",
            file="Main/Leaf.lean",
            decl="Main.leaf",
            header="import Init\ntheorem Main.leaf : (0 : Nat) = 0 := by",
        )
        sup.project.route(
            "child",
            "use leaf",
            [dict(id="leaf", kind="leaf", statement="leaf", target=target)],
            steps=[],
            reason="refine",
        )
        self.assertTrue(sup._defer_composition("child", "wait"))
        self.hold(sup, "problem")
        self.assertEqual(sup.project.load_plan().states["child"], "waiting")
        with patch.object(
            sup.agents, "diagnose", return_value=dict(decision="defer", message="wait")
        ) as call:
            self.assertTrue(sup._review_idle())
            self.assertIn("defer", call.call_args.args[1]["allowed"])
        self.assertEqual([r["id"] for r in self.reopen()._next()["ready"]], ["leaf"])

    def test_scoped_manager_leaf_review_once_even_across_restarts(self):
        sup = self.legacy()
        self.hold(sup, "child")
        with patch.object(sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")) as call:
            self.assertFalse(sup._review_idle())
            call.assert_called_once()
        sup = self.reopen()
        with patch.object(sup.agents, "diagnose", side_effect=AssertionError("review replay")):
            self.assertFalse(sup._review_idle())

    def test_new_commission_does_not_inherit_old_review_permission(self):
        sup = self.legacy()
        self.hold(sup, "problem")
        self.db.event("commission", "owner", revision=2)
        with patch.object(sup.agents, "diagnose", side_effect=AssertionError("old review")):
            self.assertFalse(sup._review_idle())

    def test_self_report_cannot_hide_an_unfinished_premise(self):
        sup = self.legacy()
        self.db.event("issue_opened", goal="problem", source="problem", detail="composition failed")
        reply = dict(message="hold", action=dict(kind="task.block", task="problem", reason="stalled"))
        with patch.object(sup.agents, "turn", return_value=reply):
            sup._direct(sup._next(), [dict(id="problem", action="revise")], "problem")
        self.assertNotIn("blocked", sup.project.load_plan().items["problem"])
        self.assertFalse(management_log(self.db)[1])
        self.assertEqual([r["id"] for r in self.reopen()._next()["ready"]], ["child"])

    def test_manual_parent_is_protected_and_pause_explains_hidden_work(self):
        sup = self.legacy()
        sup.project.block("problem", "manual")
        self.assertFalse(sup._review_idle())
        state, reason = sup._idle_state("partial")
        self.assertEqual(state, "paused")
        self.assertIn("1 个", reason)
        self.assertIn("上级", reason)
        self.assertEqual(sup.project.load_plan().items["problem"]["blocked"], "manual")

    def test_copy_boundary_and_fixed_or_manual_goals_cannot_request_reviews(self):
        sup = self.legacy()
        self.hold(sup, "child")
        p = sup.project
        plan = p.load_plan()
        self.assertFalse(list(blocked.reviewable(self.db, p, plan, {"child"}, changed_only=True)))
        event = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
        with self.db.connect(write=True) as db:
            db.execute(
                """UPDATE run SET config=json_set(config, '$.progress_origin',
                       json_object('revision',1,'event',?))""",
                (event,),
            )
        self.assertFalse(list(blocked.reviewable(self.db, p, plan, (), changed_only=True)))

    def test_invalid_action_limit_does_not_block_pending_premises(self):
        sup = self.legacy()
        self.db.event("issue_opened", goal="problem", source="problem", detail="composition failed")
        reply = dict(message="retry", action=dict(kind="nonexistent"))
        with patch.object(sup.agents, "turn", return_value=reply):
            sup._direct(sup._next(), [dict(id="problem", action="revise")], "problem")
        self.assertTrue(self.db.rows("SELECT id FROM events WHERE kind='invalid_action'"))
        self.assertEqual([r["id"] for r in self.reopen()._next()["ready"]], ["child"])
        self.assertFalse(management_log(self.db)[1])

    def test_explicit_child_hold_and_parked_work_cannot_offer_defer(self):
        sup = self.legacy()
        self.hold(sup, "problem")
        plan = sup.project.load_plan()
        self.assertFalse(blocked.pending_premise(plan, "problem", {"child"}))
        sup.project.block("child", "manual")
        self.assertFalse(blocked.pending_premise(sup.project.load_plan(), "problem", set()))
        with patch.object(sup.agents, "diagnose", return_value=dict(decision="stop", message="wait")) as call:
            self.assertFalse(sup._review_idle())
            self.assertNotIn("defer", call.call_args.args[1]["allowed"])
        self.assertEqual(sup.project.load_plan().items["child"]["blocked"], "manual")

    def test_current_receipt_rejects_wrong_origin_or_scope(self):
        sup = self.legacy()
        self.hold(sup, "child")
        p = sup.project
        plan = p.load_plan()

        def reviews():
            return list(blocked.reviewable(self.db, p, plan, (), changed_only=True))

        self.assertTrue(reviews())
        row = self.db.rows(
            "SELECT id,data FROM events WHERE kind='tool_call' AND json_extract(data,'$.tool')='task.block'"
        )[-1]
        for field, value in (
            ("run_id", "other"),
            ("actor", "local"),
            ("workspace", "other"),
            ("call_id", "bad"),
            ("origin", "direct"),
            ("channel", "cli"),
        ):
            with self.subTest(field=field):
                with self.db.connect(write=True) as db:
                    db.execute(
                        "UPDATE events SET data=json_set(?,?,?) WHERE id=?",
                        (row["data"], "$." + field, value, row["id"]),
                    )
                self.assertFalse(reviews())
