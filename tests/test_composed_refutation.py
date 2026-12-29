"""Synthetic claims only. Use real Lean files, scheduling receipts and acceptance."""
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import idle_retry, refutation_notice
from tenon_runtime.proof import ProofError
from tenon_runtime.scope import delivery, management_log, materialize
from tenon_runtime.state import RunError, task_scope
from . import test_runtime_owner as owner
from . import test_mode_policy as policy
from .test_runtime_replan import target


class ComposedChecks(TestCase):
    create = owner.OwnerTests.create
    assign = owner.OwnerTests.assign
    item = owner.OwnerTests.item
    owner = owner.OwnerTests.owner
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        owner.OwnerTests.setUp(self)
        db = self.create()
        materialize(db, self.p, self.assign([self.item("result")]))
        self.p.split("result", "composition", [dict(id="fact", kind="leaf", statement="input")])
        self.p.declare("fact", target("fact", "1 = 1"))
        self.p.declare("result", target("result", "False", ("fact",)))
        with db.connect(write=True) as sql:
            sql.execute("""UPDATE run SET config=json_set(config,'$.management','layered',
                '$.context_scope','branch','$.mode','fast','$.model','local')""")
        self.sup = self.reopen()
        self.p = self.sup.project
        mute = patch.object(type(self.sup), "_notify_doctor")
        mute.start()
        self.addCleanup(mute.stop)

    def request(self):
        with self.sup._session("manager:result") as s:
            s._model_call("task.refute", task="result", reason="unverified report")

    def finish(self):
        self.p.submit("fact", "rfl")
        self.assertEqual(self.p.load_plan().states["result"], "compose")

    def park(self, *, legacy=True):
        with task_scope("compose:result"), self.sup._session("manager:result") as s:
            with patch.object(self.p, "refute", side_effect=ProofError("old protocol")), self.assertRaises(ProofError):
                s._model_call("task.refute", task="result", reason="private")
            if legacy:
                self.change("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                            "json_remove(data,'$.refutation_policy')")
            self.db.event("invalid_action", "manager:result", goal="result", role="manager",
                          action="task.refute", resource="result", reason="old protocol")
            self.db.event("tool_call", "manager:result", task="result", tool="plan.route", outcome="failed")
            s._model_call("task.block", task="result", reason="hold")
        with patch.object(self.sup.agents, "diagnose", return_value=dict(decision="stop", message="inspect")) as ask:
            self.assertFalse(self.sup._review_idle())
        self.assertEqual(ask.call_args.args[1]["interfaces"]["fact"], self.p.targets["fact"]["header"])

    def change(self, where, expr):
        with self.db.connect(write=True) as db:
            self.assertGreater(db.execute("UPDATE events SET data=" + expr + " WHERE " + where).rowcount, 0)

    def offer(self, excluded=()):
        return idle_retry.next_retry(self.db, self.p, self.p.load_plan(), (), excluded,
                                     version=self.sup._diagnosis_version)

    def test_exact_checked_sibling_preserves_source_and_is_not_a_new_deliverable(self):
        self.finish()
        before = self.p.load_plan().goals["result"]
        original = dict(self.p.targets["result"])
        self.request()
        check = "result-refutation"
        plan = self.p.load_plan()
        self.assertEqual(self.p.targets["result"], original)
        self.assertEqual({k: v for k, v in plan.goals["result"].items() if k != "blocked"}, before)
        self.assertEqual([t["id"] for t in self.p.next(early=True)["ready"]], [check])
        self.assertEqual(delivery(self.db)["counts"], {"blocked": 1})
        with self.sup._session("manager:" + check) as s:
            context = s.call("task.context", task=check)
            self.assertEqual(context["manager"]["parents"], [])
            self.assertEqual(refutation_notice.for_manager(s, check, context)["reason"], "unverified report")
            context["manager"]["parent"] = "wrong"
            self.assertNotIn("reason", refutation_notice.for_manager(s, check, context))
        with self.assertRaises(ProofError):
            self.request()
        with self.assertRaises(ProofError):
            self.p.resume("result")
        with self.assertRaises(ProofError):
            self.p.submit(check, "exact True.intro")
        self.assertFalse(self.p.refutations())
        self.p.submit(check, "exact id")
        self.assertEqual(self.p.refutations(), {"result": check})
        self.assertEqual(delivery(self.db)["counts"], {"refuted": 1})
        self.assertFalse(delivery(self.db)["accepted"])
        file = self.p.root / "main" / self.p.targets[check]["file"]
        file.write_text(file.read_text() + "\n-- drift\n")
        self.assertFalse(self.p.refutations())
        self.assertNotIn("refuted", delivery(self.db)["counts"])

    def test_unresolved_or_inflight_claim_is_never_frozen(self):
        with self.assertRaises(ProofError):
            self.request()
        self.finish()
        job, = self.db.assign([dict(goal="result", agent="prover:result", workspace="main", instruction="try")])
        with self.assertRaises(RunError):
            self.request()
        self.db.job(job, "conditional", result=dict(premises=["fact"]))
        with self.assertRaises(RunError):
            self.request()
        self.assertNotIn("result-refutation", self.p.targets)
        self.assertEqual(self.p.load_plan().states["result"], "compose")

    def test_old_refusal_buys_one_planning_turn_across_restarts(self):
        self.finish()
        self.park()
        self.assertIsNone(self.offer({"result"}))
        self.assertIsNotNone(self.offer())
        self.sup = self.reopen()
        with patch.object(self.sup.agents, "diagnose", side_effect=AssertionError("duplicate advice")):
            self.assertTrue(self.sup._continue_idle())
        self.p = self.sup.project
        self.assertNotIn("result-refutation", self.p.targets)
        self.assertEqual(self.p.load_plan().goals["result"]["children"], ["fact"])
        issue, = management_log(self.db)[1]
        self.assertEqual(issue["recovery"]["category"], "closed_premises")
        self.assertNotIn("private", str(issue))
        with self.sup._session("manager:result") as s:
            s._model_call("task.block", task="result", reason="still waiting")
        self.sup = self.reopen()
        self.assertFalse(self.sup._continue_idle())
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='issue_opened'")), 1)

    def test_refusal_under_current_protocol_is_not_new_evidence(self):
        self.finish()
        self.park(legacy=False)
        self.assertIsNone(self.offer())

    def test_authentication_rejects_cross_scope_or_superseded_receipts(self):
        self.finish()
        self.park()
        for where, field in [
            ("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'", k)
            for k in ("run_id", "workspace", "actor", "call_id", "origin", "channel", "task_id", "error_type")
        ] + [("kind='invalid_action'", "resource"), ("kind='doctor_decision'", "version"),
             ("kind='doctor_applied'", "idle"), ("kind='doctor_requested'", "allowed")]:
            with self.subTest(field=field):
                row, = self.db.rows("SELECT id,data FROM events WHERE " + where)
                self.change(where, "json_remove(data,'$." + field + "')")
                self.assertIsNone(self.offer())
                with self.db.connect(write=True) as db:
                    db.execute("UPDATE events SET data=? WHERE id=?", (row["data"],row["id"]))
        self.assertIsNotNone(self.offer())
        self.db.event("commission", "owner")
        self.assertIsNone(self.offer())

    def test_changed_route_requires_fresh_read_even_for_closed_premises(self):
        self.finish()
        with self.sup._session("manager:result") as s:
            s.call("task.context", task="result")
            self.p.route("result", "new method", ["fact"], steps=["different"], reason="alternate")
            with self.assertRaisesRegex(RunError, "核对"):
                s._model_call("task.refute", task="result", reason="check it")
            s.call("task.context", task="result")
            s._model_call("task.refute", task="result", reason="check it")
        self.assertEqual(self.p.load_plan().states["result-refutation"], "prove")

    def test_empty_assignment_leaves_route_for_manager_without_a_proof_job(self):
        self.finish()
        with self.sup._session("manager:result") as s:
            ctx = s.call("task.context", task="result")
            action = dict(kind="route", goal="result", via="new route", steps=["inspect"],
                          children=[], reuse=["fact"], workspace="main", library="Main",
                          decl="", header="", reason="change", instruction="")
            self.sup._act(action, "", {"result": ctx}, s)
        self.assertEqual(self.p.load_plan().goals["result"]["via"], "new route")
        self.assertFalse(self.db.pending())
        self.assertEqual(self.p.load_plan().states["result"], "compose")

    def test_removed_reference_is_a_veto_only_for_automatic_replay(self):
        from tenon_runtime.declarations import mentions_removed

        self.assertTrue(mentions_removed("exact _root_.Main.fact", self.p.targets, ["fact"]))
        self.assertFalse(mentions_removed("exact Main.facts -- Main.fact", self.p.targets, ["fact"]))
        self.assertFalse(mentions_removed("exact Main.fact", self.p.targets, []))

    def test_restored_manager_can_choose_negative_check_without_another_positive_job(self):
        self.finish()
        self.park()
        self.sup = self.reopen()
        self.assertTrue(self.sup._continue_idle())
        self.assertFalse(self.db.pending())
        report = self.sup._next()
        action = dict(kind="task.refute", task="result", reason="new independent check")
        with patch.object(self.sup.agents, "turn", return_value=dict(action=action, message="review")):
            self.sup._direct(report, report["ready"], "result")
        self.assertFalse(self.db.pending())
        self.assertEqual([t["id"] for t in self.sup._next()["ready"]], ["result-refutation"])
        self.assertFalse(management_log(self.db)[1])
        self.assertEqual(delivery(self.db)["counts"], {"blocked": 1})

    def test_stale_or_changed_ownership_cannot_transfer_the_report(self):
        self.finish()
        self.request()
        goal = "result-refutation"
        with self.sup._session("manager:" + goal) as s:
            context = s.call("task.context", task=goal)
            self.assertIn("reason", refutation_notice.for_manager(s, goal, context))
            self.change("kind='tool_call' AND json_extract(data,'$.tool')='task.refute'",
                        "json_set(data,'$.refutation_digest','stale')")
            self.assertNotIn("reason", refutation_notice.for_manager(s, goal, context))
        self.assertFalse(self.p.refutations())
