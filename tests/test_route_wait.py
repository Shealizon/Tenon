"""Handoff and restart of a scoped replacement, without model calls."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.proof import META, PENDING, ProofProject, RouteBusy
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import management_log
from tenon_runtime.state import Journal


def child(key):
    return dict(
        id=key,
        statement=key,
        target=dict(
            workspace="main",
            file=f"Main/{key}.lean",
            decl=f"Main.{key}",
            header=f"import Init\ntheorem Main.{key} : (0 : Nat) = 0 := by",
        ),
    )


class RouteWaitTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.p = p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=15,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.s = Supervisor(db)
        self.s.project = p
        p.route("problem", "pair", [child("left"), child("right")], steps=[])
        p.route("left", "first", [child("old")], steps=[])
        held, self.job = db.assign(
            [
                dict(goal=k, workspace="main", instruction="compose", agent="prover:" + k)
                for k in ("left", "old")
            ]
        )
        db.job(held, "conditional", result=dict(premises=["old"]))
        db.event("issue_opened", goal="left", source="left", reopened=True, detail="revise")

    def propose(self):
        new = child("fresh")
        branch = dict(
            id="fresh",
            kind="claim",
            statement="fresh",
            source="",
            decl="Main.fresh",
            header=new["target"]["header"],
            hint="new instruction",
        )
        action = dict(
            kind="route",
            goal="left",
            via="new route",
            steps=["new"],
            decl="",
            header="",
            library="Main",
            workspace="main",
            reuse=[],
            children=[branch],
            reason="replace",
            instruction="compose new",
        )
        before = self.p.plan.read_bytes()
        with patch.object(self.s.agents, "turn", side_effect=[dict(message="try", action=action)]) as turn:
            self.s._direct(self.s._next(), [dict(id="left", action="revise")], "left")
        self.assertEqual(turn.call_count, 1)
        self.assertEqual(before, self.p.plan.read_bytes())
        self.assertIn("left", self.s.route_wait)
        self.assertTrue(self.db.conditions())
        self.assertTrue(management_log(self.db)[1])
        self.assertFalse([e for e in self.db.events() if e["kind"] == "invalid_action"])

    def test_wait_for_running_and_delivery_then_replay_once_after_restart(self):
        with patch.object(self.p, "_changes", side_effect=AssertionError("no writes while waiting")):
            self.propose()
        self.assertFalse(self.s.route_wait.retry({"old": object()}))
        self.db.job(self.job, "delivered", result=dict(proof="draft"))
        self.assertFalse(self.s.route_wait.retry({}))
        self.db.job(self.job, "rejected", "handoff")
        s = Supervisor(self.db)
        s._open()
        with patch.object(s.agents, "turn", side_effect=AssertionError("duplicate model request")):
            self.assertTrue(s.route_wait.retry({}))
            self.assertFalse(s.route_wait.retry({}))
        self.assertEqual(s.project.route_info("left")["children"], ["fresh"])
        self.assertEqual(s._hint("fresh")["instruction"], "new instruction")
        self.assertFalse(self.db.conditions() or management_log(self.db)[1])
        self.assertFalse(Supervisor(self.db).route_wait)
        self.assertEqual([j["goal"] for j in self.db.pending()], ["left"])

    def test_replay_write_failure_rolls_back_before_any_assignment_is_retracted(self):
        self.propose()
        plan, meta = self.p.plan, self.p.root / META
        before = plan.read_bytes(), meta.read_bytes()
        save = self.p._save

        def interrupted_save():
            self.assertIsNotNone(self.p._lock.get())
            self.assertTrue((self.p.root / PENDING).is_file())
            save()
            self.assertNotEqual(before[0], plan.read_bytes())
            self.assertNotEqual(before[1], meta.read_bytes())
            raise OSError("interrupted save")

        with (
            patch.object(self.p, "_save", interrupted_save),
            self.assertRaisesRegex(OSError, "interrupted save"),
        ):
            self.s.route_wait.retry({})
        self.assertEqual(before, (plan.read_bytes(), meta.read_bytes()))
        self.assertNotIn("fresh", self.p.targets)
        self.assertFalse((self.p.root / PENDING).exists())
        self.assertEqual([j["goal"] for j in self.db.pending()], ["old"])
        self.assertTrue(self.db.conditions())
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["fresh"])

    def test_retract_only_unstarted_exclusive_jobs_on_commit(self):
        self.propose()
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["fresh"])
        self.assertEqual([j["goal"] for j in self.db.pending()], ["left"])
        self.assertTrue(self.db.rows("SELECT id FROM jobs WHERE goal='old' AND state='superseded'"))

    def test_never_cancel_when_other_consumer_joined_during_wait(self):
        self.propose()
        self.p.route("right", "use old", ["old"], steps=[])
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["fresh"])
        self.assertIn("old", [j["goal"] for j in self.db.pending()])

    def test_new_idle_descendant_is_added_to_the_same_handoff(self):
        self.p.route("old", "split", [child("nested")], steps=[])
        self.propose()
        self.db.assign([dict(goal="nested", workspace="main", instruction="subtask", agent="prover:nested")])
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.s.route_wait["left"]["waiting_for"], ["nested", "old"])
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertFalse(self.s.route_wait)
        self.assertEqual([j["goal"] for j in self.db.pending()], ["left"])

    def test_prepared_or_returned_assignment_is_not_retractable(self):
        self.propose()
        self.db.event("task_preparing", self.job["agent"], job=self.job["id"], goal="old")
        self.assertFalse(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["old"])

    def test_cannot_override_new_version_or_lose_its_pending_assignment(self):
        self.propose()
        self.p.route("left", "another route", ["old", child("other")], steps=[], reason="operator")
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["old", "other"])
        self.assertEqual([j["goal"] for j in self.db.pending()], ["old"])
        self.assertFalse(Supervisor(self.db).route_wait)

    def test_new_name_collision_surfaces_for_revision_keeps_job_and_proof(self):
        self.propose()
        self.p.route("right", "used name", [child("fresh")], steps=[])
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertFalse(self.s.route_wait)
        self.assertEqual([j["goal"] for j in self.db.pending()], ["old"])
        self.assertTrue(self.db.conditions())
        self.assertIn("换线未提交", management_log(self.db)[1][-1]["detail"])

    def test_new_manager_feedback_is_not_consumed_by_an_old_proposal(self):
        self.propose()
        self.db.event("issue_opened", goal="left", source="left", reopened=True, detail="new information")
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["old"])
        self.assertEqual(management_log(self.db)[1][-1]["detail"], "new information")
        self.assertTrue(self.db.conditions())

    def test_no_wait_for_manual_route_and_no_replay_when_scope_is_gone(self):
        with self.s._session("manager:left") as session, self.assertRaises(RouteBusy):
            session.call("plan.route", task="left", children=[], steps=[], via="direct", reason="replace")
        self.assertFalse(self.s.route_wait)
        self.propose()
        self.p.block("problem", "parent blocked")
        self.assertTrue(self.s.route_wait.retry({}))
        self.assertEqual(self.p.route_info("left")["children"], ["old"])
        self.assertTrue(self.db.conditions())
        self.assertFalse(self.s.route_wait)


if __name__ == "__main__":
    unittest.main()
