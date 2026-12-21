"""The offline estimator must preserve the sample and charge failed retries."""

from datetime import datetime, timedelta
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest

from scripts.replay_checkpoints import read_events, replay


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.events = []
        for job, goal, parents, level in [(1, "parent", [], 0), (2, "child", ["parent"], 2)]:
            self.emit("manager_state", goal=goal, parents=parents, level=level, version=1)
            self.emit("assigned", job=job, goal=goal, workspace="main")
        self.emit("conditional", job=1, goal="parent", premises=["child"])
        self.emit("conditional", job=2, goal="child", premises=["leaf"])
        self.emit("accepted", job=3, goal="leaf")
        self.emit("applying", job=2, goal="child")
        self.emit("accepted", job=2, goal="child")
        self.emit("applying", job=1, goal="parent")

    def emit(self, kind, **data):
        i = len(self.events) + 1
        self.events.append((i, datetime(2026, 1, 1) + timedelta(seconds=i), kind, data))

    def test_chain_and_singleton_control(self):
        self.emit("accepted", job=1, goal="parent")
        result = replay(self.events)
        self.assertEqual(result["observed"]["promotions"], 2)
        self.assertEqual(result["observed"]["aggregate_s"], 2)
        self.assertEqual(result["simulated"]["covered"], 2)
        self.assertEqual(result["simulated"]["sizes"], {2: 1})
        self.assertEqual(replay(self.events, limit=1)["simulated"]["sizes"], {1: 2})

    def test_failed_checkpoint_cost_and_same_goal_retry(self):
        self.emit(
            "rejected",
            job=1,
            goal="parent",
            detail="完整核验通过 3/3 项\nparent downstream\nerror: Tactic `assumption` failed",
        )
        self.emit("assigned", job=4, goal="parent", workspace="main")
        self.emit("model_request", role="manager", task="parent")
        self.emit("model_request", role="prover", task="child")
        self.emit("model_request", role="prover", task="parent")
        self.emit("rejected", job=4, goal="parent", detail="not a promotion")
        report = replay(self.events)
        (failure,) = report["observed"]["failures"]
        self.assertTrue(failure["downstream"] and failure["assumption_error"])
        self.assertEqual((failure["retry_job"], failure["retry_requests"]), (4, 1))
        self.assertEqual(failure["retry_elapsed_s"], 4)
        self.assertEqual(report["simulated"]["covered"], 2)
        self.assertEqual(report["simulated"]["fallback_retries"], 1)
        self.assertEqual(report["simulated"]["attempts"], 3)

    def test_pending_job_not_counted_and_read_only_cutoff(self):
        stop = len(self.events)
        self.emit("accepted", job=1, goal="parent")
        with tempfile.TemporaryDirectory() as tmp:
            run = Path(tmp)
            dbfile = run / "runtime.sqlite3"
            with self.assertRaises(sqlite3.OperationalError):
                read_events(run, None)
            self.assertFalse(dbfile.exists())
            db = sqlite3.connect(dbfile)
            db.execute("create table events(id, time, kind, data)")
            db.executemany(
                "insert into events values (?,?,?,?)",
                [(i, time.isoformat(), k, json.dumps(d)) for i, time, k, d in self.events],
            )
            db.commit()
            db.close()
            before = dbfile.read_bytes()
            cutoff, events = read_events(run, stop)
            self.assertEqual(dbfile.read_bytes(), before)
        self.assertEqual(cutoff, stop)
        result = replay(events)
        self.assertEqual(result["observed"]["conditional_jobs"], 2)
        self.assertEqual(result["observed"]["promotions"], 1)
        self.assertEqual(result["simulated"]["covered"], 1)

    def test_adaptive_limit_after_rejection(self):
        self.emit("rejected", job=1, goal="parent", detail="bad proof")
        for job, goal, dep in [(4, "other", "middle"), (5, "middle", "base")]:
            self.emit("assigned", job=job, goal=goal, workspace="main")
            self.emit("conditional", job=job, goal=goal, premises=[dep])
        self.emit("accepted", job=6, goal="base")
        for job, goal in [(5, "middle"), (4, "other")]:
            self.emit("applying", job=job, goal=goal)
            self.emit("accepted", job=job, goal=goal)
        self.assertEqual(replay(self.events)["simulated"]["sizes"], {2: 2, 1: 2})
        result = replay(self.events, adaptive=True)["simulated"]
        self.assertEqual(result["sizes"], {2: 1, 1: 4})
        self.assertEqual(result["covered"], 4)

    def test_unresolved_and_invalidated_jobs_not_assumed_proved(self):
        self.emit("invalidated", goal="parent", job=1)
        self.events = [e for e in self.events if e[3].get("goal") != "leaf"]
        result = replay(self.events)
        self.assertEqual(result["observed"]["invalidated"], 1)
        self.assertEqual(result["simulated"]["covered"], 0)
        self.assertEqual(result["simulated"]["uncovered_jobs"], [2])
