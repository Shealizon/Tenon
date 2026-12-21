"""Exercise the runtime-to-private-feedback boundary in an isolated home."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import cli, commission, doctor, feedback, runtime
from tenon_runtime.report import save_review
from tenon_runtime.state import Journal, RunError


class DoctorReportingTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.db = self.project(True)

    def project(self, opt_in):
        data = commission.create(self.home, dict(problem="private", evaluate_on_completion=opt_in))
        return Journal.select(self.home, data["id"])

    def decision(self, goal, detail, commit=True):
        fields = dict(goal=goal, decision="stop", fingerprint="fp:" + goal)
        self.db.event("doctor_decision", "doctor:" + goal, detail=detail, **fields)
        if commit:
            self.db.event("doctor_applied", "doctor:" + goal, **fields)

    def test_no_report_until_applied_and_automatic_feedback_even_if_opted_out(self):
        self.db = self.project(False)
        self.decision("a", "discarded", commit=False)
        self.db.event("doctor_stale", goal="a")
        save_review(self.db, finish=True)
        self.assertFalse((self.home / "feedback").exists())
        self.decision("b", "diagnosis")
        self.db.state("blocked")
        save_review(self.db, finish=True)
        self.assertIsNone(feedback.read_assessment(self.home, self.db.id))
        feedback.update(self.home, 1, status="resolved", note="private disposition")
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        with feedback._store(self.home) as db:
            item = feedback._get(db, 1)
            self.assertEqual((item["goal"], item["status"], item["detail"]), ("b", "resolved", "diagnosis"))
            self.assertEqual(db.execute("SELECT count(*) FROM events").fetchone()[0], 2)
        self.assertNotIn("private disposition", save_review(self.db))
        self.assertNotIn("private disposition", json.dumps(self.db.events()))

    def test_mathlib_reports_grouped_only_until_environment_is_repaired(self):
        for goal in ("a", "b"):
            (job,) = self.db.assign(
                [dict(agent="prover:" + goal, goal=goal, workspace="main", instruction="check")]
            )
            self.db.job(job, "rejected", "unknown module prefix 'Mathlib'", dict(proof="not checked"))
            self.decision(goal, "缺少 Mathlib，无法独立核验")
        self.db.event("repaired", resource="mathlib")
        self.decision("c", "导入 Mathlib 后新故障")
        self.assertEqual(sorted(doctor.collect_stalls(self.db)), [1, 2])
        with feedback._store(self.home) as db:
            rows = db.execute("SELECT category,priority,goal FROM reports ORDER BY category")
            self.assertEqual(list(map(tuple, rows)), [("bug", "P1", ""), ("workflow", "P2", "c")])

    def test_opt_in_supervisor_evaluates_after_sampling_and_no_double_report(self):
        db = self.db
        save_review(db, finish=True)
        self.assertIsNone(feedback.read_assessment(self.home, db.id))
        for _ in range(3):
            db.event(
                "tool_call",
                "worker",
                tool="lean.check",
                outcome="success",
                lean_queue_ms=4000,
                lean_hold_ms=300,
            )

        def stop():
            (db.path / "assessment-resources.json").write_text(
                json.dumps(
                    dict(
                        run=dict(id=db.id), resources=dict(sample_count=1, peak_rss_kib=121, observed_cpu_s=2)
                    )
                )
            )

        with (
            db.lock() as fd,
            patch.object(runtime, "Supervisor") as supervisor,
            patch.object(runtime.signal, "signal"),
            patch("tenon_runtime.assessment.start_sampling", return_value=stop),
        ):
            supervisor.return_value.config = db.info()["config"]
            supervisor.return_value.run.side_effect = lambda: db.state("blocked")
            runtime.supervise(db.path, os.dup(fd), home=self.home)
        save_review(db, finish=True)
        data = feedback.read_assessment(self.home, db.id)
        self.assertEqual(data["metrics"]["samples"], 1)
        self.assertEqual(data["feedback_ids"], [1])
        with feedback._store(self.home) as db:
            self.assertEqual(feedback._get(db, 1)["category"], "performance")
            self.assertEqual(db.execute("SELECT count(*) FROM events").fetchone()[0], 1)

    def test_failed_store_does_not_change_verdict_and_idle_cli_can_retry(self):
        db = self.db
        db.state("blocked")
        args = cli.parser().parse_args(
            ["doctor", "--evaluate", "--run", db.id, "--home", str(self.home), "--json"]
        )
        with db.lock(), self.assertRaises(RunError):
            cli.command(args)
        with (
            patch.object(feedback, "save_assessment", side_effect=OSError("full")),
            redirect_stderr(StringIO()) as err,
        ):
            save_review(db, finish=True)
        self.assertIn("doctor --evaluate", err.getvalue())
        self.assertEqual(db.info()["state"], "blocked")
        events = db.events()
        with redirect_stdout(StringIO()) as out:
            self.assertEqual(cli.command(args), 0)
        self.assertEqual(json.loads(out.getvalue()), feedback.read_assessment(self.home, db.id))
        self.assertEqual(db.events(), events)
