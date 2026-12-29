"""Multi-level, journal-backed refusal handoff. All scopes and senders are synthetic."""

import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import blocked
from tenon_runtime.scope import layered_frontier, management_log
from tenon_runtime.state import encode
from . import test_mode_policy as policy


class Handoff(TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        mute = patch.object(type(self.sup), "_notify_doctor")
        mute.start()
        self.addCleanup(mute.stop)
        p = self.sup.project
        target = dict(
            workspace="main",
            file="Main/Leaf.lean",
            decl="Main.leaf",
            header="import Init\ntheorem Main.leaf : (0 : Nat) = 0 := by",
        )
        p.route(
            "child",
            "use leaf",
            [dict(id="leaf", kind="leaf", statement="leaf", target=target)],
            steps=[],
            reason="refine",
        )
        self.assertTrue(self.sup._defer_composition("child", "wait"))
        self.hold_leaf()
        self.decline("child", "first refusal")
        self.review("leaf")
        self.hold_leaf()
        self.decline("child", "fresh failure")
        self.review("child")
        self.decline("child", "manager statement")

    def hold_leaf(self):
        cursor = self.db.rows("SELECT max(id) AS n FROM events")[0]["n"]
        own = [i for i in management_log(self.db)[1] if i["goal"] == "leaf"]
        with self.sup._session("manager:leaf") as session:
            session._model_call("task.block", task="leaf", reason="failed attempt")
        self.sup._ack_issues("manager:leaf", own, "blocked", cursor)

    def decline(self, key, text):
        reply = dict(message="return", action=dict(kind="task.block", task=key, reason=text))
        with patch.object(self.sup.agents, "turn", return_value=reply):
            self.sup._direct(self.sup._next(), [dict(id=key, action="revise", revising=True)], key)

    def review(self, key):
        reply = dict(decision="replan", message="independent assessment")
        with patch.object(self.sup.agents, "diagnose", return_value=reply) as ask:
            self.assertTrue(self.sup._review_idle())
            self.assertEqual(ask.call_count, 1)
            self.assertEqual(ask.call_args.args[0], key)
            return ask.call_args.args[1]

    def candidates(self, fixed=(), frozen=()):
        p = self.sup.project
        result = {}
        list(blocked.reviewable(self.db, p, p.load_plan(), fixed, callers=result, frozen=frozen))
        return result

    def test_escalates_one_edge_after_explicit_manager_response(self):
        before = self.sup.project.load_plan().data
        self.assertEqual(list(self.candidates()), ["problem"])
        self.sup = self.reopen()
        data = self.review("problem")
        self.assertEqual(data["allowed"], ["stop", "replan"])
        self.assertIn("manager statement", data["blocked_dependencies"][0]["detail"])
        self.assertNotIn("independent assessment", encode(data["blocked_dependencies"]))
        self.sup = self.reopen()
        self.assertEqual(self.sup.project.load_plan().data, before)
        ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], [], self.sup.fixed)
        self.assertEqual([(t["id"], t["revising"]) for t in ready], [("problem", True)])
        self.decline("problem", "last")
        self.assertFalse(management_log(self.db)[1])
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate")):
            self.assertFalse(self.sup._review_idle())
        self.assertEqual(self.sup.project.load_plan().data, before)

    def test_missing_reason_labels_advice_separately(self):
        with self.db.connect(write=True) as c:
            c.execute(
                "UPDATE events SET data=json_remove(data,'$.manager_reason') WHERE kind='issue_handled'"
            )
        report = self.candidates()["problem"][0]
        self.assertIn("独立诊断意见", report.public["detail"])
        self.assertNotIn("manager statement", report.public["detail"])

    def test_no_unauthenticated_refusal(self):
        for kind, delta in [
            ("issue_handled", dict(action="dispatch")),
            ("issue_handled", dict(task_id="other")),
            ("issue_handled", dict(reopened=False)),
            ("issue_handled", dict(detail="unrelated")),
            ("doctor_applied", dict(caller_review=False)),
            ("doctor_applied", dict(fingerprint="changed")),
            ("doctor_applied", dict(decision="stop")),
            ("issue_opened", dict(reopened=False)),
        ]:
            with self.subTest(kind=kind, delta=delta):
                row = self.db.rows(
                    "SELECT id,data FROM events WHERE kind=? ORDER BY id DESC LIMIT 1", (kind,)
                )[0]

                def write(value):
                    with self.db.connect(write=True) as c:
                        c.execute("UPDATE events SET data=? WHERE id=?", (value, row["id"]))

                write(encode(json.loads(row["data"]) | delta))
                try:
                    self.assertFalse(self.candidates())
                finally:
                    write(row["data"])

    def test_never_cross_frozen_or_manual_boundaries(self):
        for key in ["problem", "child", "leaf"]:
            self.assertFalse(self.candidates(fixed=[key]))
            self.assertFalse(self.candidates(frozen=[key]))
        self.sup.project.block("child", "manual")
        self.assertFalse(self.candidates())

    def test_stale_route_or_commission(self):
        self.assertTrue(self.candidates())
        self.db.event("route", "manager:child", goal="child")
        self.assertFalse(self.candidates())
        self.db.event("commission", "owner", revision=2)
        self.assertFalse(self.candidates())

    def test_copy_boundary_cannot_reuse_partial_chain(self):
        event = self.db.rows(
            "SELECT max(id) AS n FROM events WHERE kind='doctor_applied' AND agent='doctor:leaf'"
        )[0]["n"]
        with self.db.connect(write=True) as c:
            c.execute(
                "UPDATE run SET config=json_set(config,'$.progress_origin',json_object('revision',1,'event',?))",
                (event,),
            )
        self.assertFalse(self.candidates())

    def test_resumed_leaf_no_longer_requests_revision(self):
        self.review("problem")
        self.sup.project.resume("leaf")
        ready = layered_frontier(self.db, self.sup.project, self.sup._next(), [], [], self.sup.fixed)
        self.assertFalse(any(r.get("revising") for r in ready))
        self.assertFalse(self.candidates())

    def test_abort_on_newer_report(self):
        def another(*args):
            self.db.event("issue_resolved", "system:verifier", goal="child", source="leaf")
            return dict(decision="replan", message="obsolete")

        with patch.object(self.sup.agents, "diagnose", side_effect=another):
            self.assertTrue(self.sup._review_idle())
        self.assertFalse(self.candidates())
        self.assertFalse(management_log(self.db)[1])
