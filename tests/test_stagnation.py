"""Synthetic clock and journal only. No prover, network or wall-clock sleeps."""

from datetime import datetime, timedelta, timezone
import json
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime.runtime import Halt, IdleHalt
from tenon_runtime.stagnation import review
from . import test_mode_policy as policy


class ProgressClock(TestCase):
    def setUp(self):
        self.rows = []
        self.at(0, "state", state="running")

    def at(self, seconds, kind, agent=None, **data):
        when = datetime(2020, 1, 1, tzinfo=timezone.utc) + timedelta(seconds=seconds)
        self.rows.append(
            dict(time=when.isoformat(), kind=kind, agent=agent, id=len(self.rows) + 1, data=json.dumps(data))
        )

    def trial(self, i, start, length=1200, candidate=None, success=True):
        self.at(start, "assigned", "prover:x", job=i)
        self.at(start + length, "model_result", "prover:x", duration_ms=length * 1000, success=success)
        self.at(start + length, "rejected", "prover:x", job=i, checked_candidate=candidate or str(i))

    def test_exact_boundary_and_resets(self):
        for i in range(3):
            self.trial(i, i * 1200)
        self.assertTrue(review(self.rows)["prolonged"])
        for kind in ("route", "partial_verified", "invalid_action", "progress_report"):
            self.at(3601, kind, goal="p")
        self.assertTrue(review(self.rows)["prolonged"])
        for kind in (
            "commission",
            "conditional",
            "accepted",
            "condition_closed",
            "refuted",
            "interface_repaired",
        ):
            self.at(3602, kind, goal="p")
            self.assertEqual(review(self.rows)["work_ms"], 0)
            self.rows.pop()

    def test_parallel_and_pause(self):
        for i in range(3):
            self.at(0, "assigned", f"prover:{i}", job=i)
        for i in range(3):
            self.at(1200, "model_result", f"prover:{i}", success=True, duration_ms=1200000)
            self.at(1200, "rejected", f"prover:{i}", job=i, checked_candidate=str(i))
        self.at(1201, "state", state="paused")
        self.trial(3, 1400, 10000)
        self.at(12000, "state", state="running")
        self.trial(4, 12001, 2399)
        self.assertEqual(review(self.rows)["work_ms"], 3599000)
        self.assertFalse(review(self.rows)["prolonged"])

    def test_duplicate_replay_error_and_overlapping_advance(self):
        self.trial(1, 0, 3000)
        self.trial(2, 3000, 3000, candidate="1")
        self.trial(3, 6000, 3000, success=False)
        self.assertEqual(review(self.rows)["attempts"], 1)
        self.assertFalse(review(self.rows)["prolonged"])
        self.at(9000, "assigned", "prover:x", job=4)
        self.at(11999, "accepted", goal="a")
        self.at(12000, "model_result", "prover:x", success=True, duration_ms=3000000)
        self.at(12000, "rejected", "prover:x", job=4, checked_candidate="4")
        self.at(12001, "accepted", goal="a")
        self.assertEqual(review(self.rows)["work_ms"], 1000)


class ProjectStop(TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def test_hidden_child_prevents_stall_and_can_be_deferred(self):
        from tenon_runtime.blocked import autonomous_frontier

        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_set(config,'$.strategy','hierarchical')")
        sup = self.reopen()
        with sup._session("manager:problem") as manager:
            manager._model_call("task.block", task="problem", reason="pending inputs")
        self.assertFalse(sup._next()["ready"])
        self.assertFalse(autonomous_frontier(self.db, sup.project, ()))
        with patch.object(
            sup.agents, "diagnose", return_value=dict(decision="defer", message="wait")
        ) as turn:
            self.assertTrue(sup._review_idle())
            self.assertIn("defer", turn.call_args.args[1]["allowed"])
            self.assertEqual([t["id"] for t in sup._next()["ready"]], ["child"])
            self.assertFalse(sup._review_idle())
            turn.assert_called_once()

    def test_exhausted_manager_leaf_can_qualify_but_manual_hold_cannot(self):
        from tenon_runtime.blocked import autonomous_frontier

        with self.sup._session("manager:child") as manager:
            manager._model_call("task.block", task="child", reason="attempts exhausted")
        self.assertTrue(autonomous_frontier(self.db, self.sup.project, ()))
        self.sup.project.block("problem", "manual")
        self.assertFalse(autonomous_frontier(self.db, self.sup.project, ()))

    def test_real_job_receipts_and_copy_boundary(self):
        from tenon_runtime.stagnation import assess

        self.db.state("running")
        self.sup.config["attempts"] = 1
        for i, message in enumerate(
            (
                "offline",
                "error: Main.lean:2:3: type mismatch",
                "error: Main.lean:2:3: type mismatch",
                "error: Main.lean:2:3: timeout",
            )
        ):
            (job,) = self.db.assign([self.assignment])
            with self.db.connect(write=True) as conn:
                conn.execute(
                    "UPDATE events SET time='2020-01-01T00:00:00+00:00' WHERE kind IN ('assigned','state')"
                )
            self.db.event("model_result", job["agent"], duration_ms=500, success=True)
            self.sup._reject(dict(job, result=dict(proof="candidate" if i in (1, 2) else str(i))), message)
        self.assertEqual(assess(self.db)["attempts"], 1)
        with self.db.connect(write=True) as db:
            db.execute("""UPDATE run SET config=json_set(config,'$.progress_origin',
                        json_object('revision',1,'event',(SELECT max(id) FROM events)))""")
        self.assertEqual(assess(self.db)["attempts"], 0)

    def test_only_a_drained_frontier_can_request_stall(self):
        for exc, allowed, prolonged, expected in (
            (Halt, True, True, "paused"),
            (IdleHalt, True, False, "paused"),
            (IdleHalt, False, True, "paused"),
            (IdleHalt, True, True, "blocked"),
        ):
            self.db.start()
            sup = self.reopen()
            stats = dict(prolonged=prolonged, attempts=3, work_ms=3600000)
            with (
                patch.object(sup, "_cycle", side_effect=exc("blocked", "test")),
                patch("tenon_runtime.stagnation.assess", return_value=stats),
                patch("tenon_runtime.blocked.autonomous_frontier", return_value=allowed),
            ):
                sup.run()
            self.assertEqual(self.db.info()["state"], expected, self.db.info()["detail"])
