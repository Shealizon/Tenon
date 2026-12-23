"""Post-run checks on isolated journal fixtures. No model or Lean process."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.assessment import analyze, process_sample, start_sampling
from tenon_runtime.commission import create
from tenon_runtime.feedback import render_assessment
from tenon_runtime.report import review
from tenon_runtime.state import Journal, record


class AssessmentTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.db = Journal.select(self.home, create(self.home, dict(problem="private task"))["id"])

    def tool(self, tool="lean.check", actor="worker", **data):
        self.db.event(
            "tool_call",
            actor,
            tool=tool,
            role="prover",
            actor=actor,
            actor_type="llm",
            workspace="main",
            outcome="success",
            **data,
        )

    def results(self):
        result = analyze(self.db, review(self.db))
        self.assertNotIn("private task", json.dumps(result, allow_nan=False))
        return result["metrics"], result["findings"]

    def test_delivery_counts_not_historical_receipts_and_no_write(self):
        for _ in range(5):
            self.db.event("accepted", goal="same")
        snapshot = review(self.db)
        snapshot["delivery"].update(
            items=[{}, {}, {}, {}], counts=dict(proved=1, blocked=1, pending=1, refuted=1)
        )
        events = self.db.events()
        m = analyze(self.db, snapshot)["metrics"]
        self.assertEqual(m["events"], len(events))
        self.assertEqual(
            (m["targets"], m["proved"], m["blocked"], m["pending"], m["refuted"]), (4, 1, 1, 1, 1)
        )
        self.assertFalse(m["accepted"])
        for field in (
            "cpu_s",
            "peak_rss_bytes",
            "occupancy_pct",
            "cache_hit_pct",
            "standard_credits",
            "verify_s",
        ):
            self.assertIsNone(m[field])
        self.assertEqual(self.db.events(), events)
        self.assertFalse((self.home / "feedback").exists())

    def test_optional_resource_profile_must_match(self):
        path = self.db.path / "profile.json"
        for key in ("different", self.db.id):
            path.write_text(
                json.dumps(
                    dict(
                        run=dict(id=key),
                        resources=dict(peak_rss_kib=90, observed_cpu_s=4.25, sample_count=12),
                    )
                )
            )
            m, _ = self.results()
            self.assertEqual(
                (m["peak_rss_bytes"], m["cpu_s"], m["samples"]),
                (90 * 1024, 4.25, 12) if key == self.db.id else (None, None, None),
            )
        path.write_text("not json")
        self.assertIsNone(self.results()[0]["cpu_s"])

    @unittest.skipIf(os.name == "nt", "POSIX ps snapshots")
    def test_process_sample_excludes_observer_and_tracks_exited_children(self):
        with patch("tenon_runtime.assessment.subprocess.Popen") as popen:
            ps = popen.return_value.__enter__.return_value
            ps.pid, ps.returncode = 42, 0
            ps.communicate.side_effect = [
                ("10 1 100 0:01\n20 10 90 0:06\n42 10 8 0:00\n60 1 300 0:09", None),
                ("10 1 90 0:02\n42 10 8 0:00", None),
            ]
            cpu = {}
            self.assertEqual(process_sample(10, cpu), dict(cpu_s=7, rss_kib=190, processes=2))
            self.assertEqual(process_sample(10, cpu), dict(cpu_s=8, rss_kib=90, processes=1))
            self.assertEqual(popen.call_args.args[0], ["ps", "-axo", "pid=,ppid=,rss=,time="])

    def test_sampling_across_supervisors_and_profile_precedence(self):
        old = self.db.events()
        with patch(
            "tenon_runtime.assessment.process_sample",
            side_effect=[dict(cpu_s=1, rss_kib=90), OSError("private task"), dict(cpu_s=2.5, rss_kib=20)],
        ):
            for _ in range(3):
                stop = start_sampling(self.db)
                stop()
                stop()
        self.assertEqual(self.db.events(), old)
        m, _ = self.results()
        self.assertEqual(
            (m["resource_source"], m["sample_interval_s"], m["sample_failures"]), ("supervisor", 3, 1)
        )
        self.assertEqual((m["peak_rss_bytes"], m["cpu_s"], m["samples"]), (90 * 1024, 3.5, 2))
        raw = (self.db.path / "assessment-resources.json").read_text()
        self.assertNotIn("private task", raw)
        self.assertNotIn(str(self.home), raw)
        (self.db.path / "profile.json").write_text(
            json.dumps(
                dict(
                    run=dict(id=self.db.id),
                    resources=dict(peak_rss_kib=100, observed_cpu_s=4, sample_count=5),
                )
            )
        )
        m, _ = self.results()
        self.assertEqual((m["resource_source"], m["cpu_s"], m["samples"]), ("profile", 4, 5))

    def test_sampler_failures_are_isolated(self):
        before = self.db.info()
        with patch("tenon_runtime.assessment.threading.Thread.start", side_effect=RuntimeError):
            start_sampling(self.db)()
        with (
            patch("tenon_runtime.assessment.write", side_effect=OSError),
            patch("tenon_runtime.assessment.process_sample", return_value=dict(cpu_s=1, rss_kib=2)),
        ):
            start_sampling(self.db)()
        self.assertIsNone(self.results()[0]["cpu_s"])
        self.assertEqual(self.db.info(), before)

    def test_repeated_zero_cache_only_on_complete_followup_turns(self):
        for turn in range(1, 5):
            with self.db.connect(write=True) as db:
                record(db, "model_request", "worker", model="unknown")
                record(db, "turn_started", "worker", thread_id="shared", turn_id=str(turn))
                record(
                    db,
                    "token_usage",
                    "worker",
                    thread_id="shared",
                    turn_id=str(turn),
                    total=turn * 9001,
                    input_tokens=turn * 9000,
                    output_tokens=turn,
                    cached_input_tokens=0,
                )
                record(db, "model_result", "worker", duration_ms=500, success=True)
            m, findings = self.results()
            self.assertEqual(m["zero_cache_repeats"], turn - 1)
            self.assertEqual(len(findings), int(turn == 4))
        self.assertEqual((m["calls"], m["model_s"], m["tokens"], m["cache_hit_pct"]), (4, 2, 36004, 0))
        self.assertIsNone(m["standard_credits"])
        self.assertEqual(findings[0]["category"], "cost")
        self.assertIn("27,000", findings[0]["detail"])
        self.db.event("context_compacted")
        self.assertFalse(self.results()[1])

    def test_queue_and_cold_start_rules_require_repetition_and_distinct_receipts(self):
        self.tool("verify.run", duration_ms=1500, lean_hold_ms=1500)
        self.db.event("checkpoint_verified", duration_ms=1500, outcome="success", goals=["g"], cores=[])
        self.db.event("batch_checked", lean_hold_ms=700, lean_wait_ms=3100, lean_queue_ms=3000, reused=True)
        for actor in ("worker", "other"):
            self.tool(actor=actor, lean_hold_ms=5000, lean_queue_ms=100, cold_reason="released", reused=False)
        self.tool(lean_hold_ms=5000, lean_queue_ms=15000, cold_reason="first_open", reused=False)
        m, findings = self.results()
        self.assertEqual((m["verify_s"], m["lean_s"], m["lean_queue_s"]), (1.5, 15.7, 18.2))
        self.assertEqual((m["lean_checks"], m["lean_reused"]), (4, 1))
        self.assertEqual(findings, [])
        for _ in range(2):
            self.tool(lean_hold_ms=5000, lean_queue_ms=30000, cold_reason="released", reused=False)
        _, findings = self.results()
        self.assertEqual(
            [(f["fingerprint"], f["priority"]) for f in findings],
            [("lean-queue", "P3"), ("lean-release", "P4")],
        )
        self.assertTrue(all(f["evidence"].count("#") == 3 for f in findings))
        self.assertEqual(self.results()[1], findings)

    def test_query_timings_are_separate_and_one_finding_covers_all_eligible_tools(self):
        self.tool("proof.edit", lean_hold_ms=500, lean_queue_ms=0, reused=True)
        self.tool("lean.definition", view="source", reused=True)
        for tool in ("lean.types", "lean.definition"):
            for i in range(3):
                self.tool(
                    tool,
                    lean_hold_ms=4000,
                    lean_queue_ms=5000 + i * 1000,
                    reused=False,
                    cold_reason="released",
                    release_reason="verification" if i else None,
                )
        self.db.event("integrated", lean_hold_ms=9000, lean_queue_ms=9000)
        m, findings = self.results()
        self.assertEqual(
            (m["lean_checks"], m["lean_reused"], m["lean_s"], m["lean_queue_s"]), (1, 1, 24.5, 36)
        )
        for tool in ("lean.types", "lean.definition"):
            row = m["lean_by_tool"][tool]
            self.assertEqual(
                (row["checks"], row["reused"], row["queue_s"], row["queue_p95_s"], row["long_queues"]),
                (3, 0, 18, 7, 3),
            )
            self.assertEqual(row["release_reasons"], {"unknown": 1, "verification": 2})
        self.assertEqual([f["fingerprint"] for f in findings], ["lean-queue", "lean-release"])
        for finding in findings:
            self.assertIn("lean.types 3 次", finding["detail"])
            self.assertIn("lean.definition 3 次", finding["detail"])
        text = render_assessment(self.db.id, dict(metrics=m, feedback_ids=[]))
        for part in ("lean.types", "lean.definition", "核验占用 2 次", "未记录 1 次", "P95 7.00 秒"):
            self.assertIn(part, text)

    def test_queries_with_missing_or_unknown_fields_never_fabricate_causes(self):
        for i in range(20):
            self.tool(
                "lean.types",
                lean_queue_ms=100 * i,
                lean_hold_ms=2000,
                reused=False,
                cold_reason="released",
                actor=f"worker-{i}",
                release_reason="private task",
            )
        self.tool("lean.definition", reused=False, cold_reason="first_open")
        m, findings = self.results()
        self.assertFalse(findings)
        row = m["lean_by_tool"]["lean.types"]
        self.assertEqual((row["queue_p95_s"], row["release_reasons"]), (1.8, {"unknown": 20}))
        self.assertIsNone(m["lean_by_tool"]["lean.definition"]["queue_p95_s"])
