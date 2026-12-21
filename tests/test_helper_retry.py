"""Conflict verdicts and retry ordering in an isolated, restartable journal."""

from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from cases.prepare import prepare
from tenon_runtime.checkpoints import checkpoint, restore
from tenon_runtime.proof import ProofProject
from tenon_runtime.recovery import inspect_run
from tenon_runtime.state import Journal, RunError, task_scope


def assignment(goal):
    return dict(goal=goal, agent="prover:" + goal, workspace="main", instruction="prove")


class HelperRetryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Journal.new(Path(temp.name).resolve())
        self.db.init(SimpleNamespace(goal="root"), self.db.path / "input", {})

    def reopen(self):
        self.db = Journal.select(self.db.home, self.db.id)
        return self.db.pending()

    def candidates(self, *goals):
        jobs = self.db.assign([assignment(goal) for goal in goals])
        for job in jobs:
            self.assertIs(job["first_attempt"], True)
            self.db.job(
                job,
                "delivered",
                result=dict(
                    proof="exact h",
                    message="candidate",
                    modules=[dict(decl="Main.h", file="Main/H.lean", header="lemma Main.h : True := by")],
                ),
            )
        return jobs

    def vote(self, keep, *losers, **fields):
        with task_scope("conflict:1"):
            return self.db.assign(
                losers,
                replace=[(j, "retry") for j in losers],
                decision=dict(keep=keep, task_id="conflict:1", text="vote", **fields),
            )

    def test_retries_follow_only_the_winning_job_through_restart_and_commit(self):
        a, b, c = self.candidates("a", "b", "c")
        retries = self.vote("b", a, c, winner_job=b["id"])
        self.db.assign([assignment("independent")])
        for state in ("delivered", "applying"):
            self.db.job(b, state)
            winner, left, right, independent = self.reopen()
            self.assertEqual(winner["id"], b["id"])
            self.assertEqual([j["id"] for j in (left, right)], [j["id"] for j in retries])
            for job in (left, right, *retries):
                self.assertEqual(job["wait_for_job"], b["id"])
                self.assertIs(job["first_attempt"], False)
            self.assertIs(independent["first_attempt"], True)
            self.assertEqual(independent["wait_for_job"], 0)
        self.db.job(b, "accepted")
        self.assertTrue(all(j["wait_for_job"] == 0 for j in self.reopen()))
        (verdict,) = [e["data"] for e in self.db.events() if e["kind"] == "conflict_resolved"]
        self.assertEqual(verdict["winner_job"], b["id"])

    def test_terminal_or_parked_winner_never_waits_for_a_later_job_with_same_goal(self):
        for state in ("rejected", "superseded", "conditional", "awaiting_review"):
            with self.subTest(state=state):
                a, b = self.candidates("a" + state, "b" + state)
                self.vote(b["goal"], a)
                self.db.job(b, state)
                self.db.assign([assignment(b["goal"])])
                retry, later = self.reopen()
                self.assertEqual(retry["wait_for_job"], 0)
                self.assertIs(later["first_attempt"], False)
                for job in (retry, later):
                    self.db.job(job, "released")

    def test_reject_everyone_does_not_wait_for_unrelated_proposals(self):
        a, b, _ = self.candidates("a", "b", "unrelated")
        self.vote("", a, b)
        _, left, right = self.reopen()
        for job in (left, right):
            self.assertEqual(job["wait_for_job"], 0)
            self.assertIs(job["first_attempt"], False)

    def test_failed_vote_rolls_back_verdict_and_supersession(self):
        a, b, c = self.candidates("a", "b", "c")
        self.db.job(c, "released")
        before = self.db.pending()
        with self.assertRaises(RunError):
            self.vote("b", a, c)
        with self.assertRaises(RunError):
            self.vote("c", a)
        with self.assertRaises(RunError):
            self.vote("b", a, winner_job=c["id"])
        with self.assertRaises(RunError):
            self.vote("b", a, b)
        self.assertEqual(self.reopen(), before)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='conflict_resolved'"))

    def test_checkpoint_then_corrupt_candidate_recovery_and_release(self):
        self.db = db = Journal.new(self.db.home)
        source = db.path / "input"
        prepare("queue", source)
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                plan="plan.json",
                management="layered",
                owner="human",
                max_turns=5,
                attempts=2,
                timeout=10,
                lean_timeout=60,
                max_agents=4,
                fixed=list(project.targets),
                codex="disabled",
            ),
        )
        db.frontier(project.next())
        a, b = self.candidates("addSwap", "mulSwap")
        self.vote("addSwap", b, winner_job=a["id"])
        with db.lock():
            key = checkpoint(db)["checkpoint"]
        clone = Journal.select(db.home, restore(db.home, db.id, key)["id"])
        winner, retry = clone.pending()
        self.assertEqual(retry["wait_for_job"], winner["id"])
        with clone.connect(write=True) as connection:
            connection.execute("UPDATE jobs SET result='broken' WHERE id=?", (winner["id"],))
        with clone.lock():
            health = inspect_run(clone, repair=True)
        self.assertTrue(health["ok"], health)
        recovered, retry = clone.pending()
        self.assertEqual(recovered["state"], "assigned")
        self.assertIs(recovered["first_attempt"], False)
        self.assertEqual(recovered["wait_for_job"], 0)
        self.assertEqual(retry["wait_for_job"], recovered["id"])
        clone.job(recovered, "released")
        (retry,) = clone.pending()
        self.assertEqual(retry["wait_for_job"], 0)
        self.assertEqual(db.pending()[1]["wait_for_job"], winner["id"])

    def test_pre_upgrade_and_recovered_assignments_are_conservative(self):
        with self.db.connect(write=True) as db:
            db.execute("DROP TABLE jobs")
            db.execute("""CREATE TABLE jobs(id INTEGER PRIMARY KEY,agent TEXT,goal TEXT,
                       workspace TEXT,instruction TEXT,state TEXT,result TEXT,detail TEXT,updated TEXT)""")
            db.execute("""INSERT INTO jobs VALUES
                       (1,'prover:old','old','main','prove','assigned',NULL,NULL,'then')""")
        (old,) = self.reopen()
        self.assertIsNone(old["wait_for_job"])
        self.assertIs(old["first_attempt"], False)
        self.db.assign([assignment("new")])
        old, new = self.reopen()
        self.assertIsNone(old["wait_for_job"])
        self.assertIs(old["first_attempt"], False)
        self.assertIs(new["first_attempt"], True)
        self.db.job(new, "assigned", "recovered")
        self.db.job(old, "released")
        self.db.assign([assignment("old")])
        recovered, retry = self.reopen()
        self.assertIs(recovered["first_attempt"], False)
        self.assertIs(retry["first_attempt"], False)
