"""Interrupted acceptance may make a generated caller batchable, never verified."""

import json
import os
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from tests import test_caller_replay as fixtures


class ResumeTests(unittest.TestCase):
    def setUp(self):
        self.run_case = case = fixtures.ReplayTests()
        case.setUp()
        self.addCleanup(case.doCleanups)
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.folder = Path(temp.name)
        self.progress = self.folder / "progress.json"

    def verify(self, *args, **kwargs):
        with patch.dict(os.environ, TENON_VERIFY_DIR=str(self.folder)):
            return self.run_case.check(*args, **kwargs)

    def interrupt(self):
        case = self.run_case
        ops = case.store.records("operations")

        def execute(command, source):
            if source == case.checks["d"]:
                raise InterruptedError()
            return case.execute(command, source)

        with self.assertRaises(InterruptedError):
            self.verify(execute)
        self.assertEqual(ops, case.store.records("operations"))
        self.assertFalse(case.store.records("verifications"))
        self.assertEqual(json.loads(self.progress.read_text())["done"], 3)

    def test_interrupted_isolation_requires_fresh_lean_before_committing(self):
        self.interrupt()
        case = self.run_case
        rows = self.verify()
        self.assertEqual(len(case.calls), 2)
        self.assertEqual(case.calls[0], case.checks["d"])
        self.assertEqual(case.calls[1].count("section"), 3)
        info = json.loads(self.progress.read_text())
        self.assertEqual(
            [info[k] for k in ("done", "resumed", "isolated", "batches", "phase")],
            [4, 3, 1, 1, "consistency"],
        )
        restored = [r for r in rows if r.get("caller_key") and not r["duration_ms"]]
        self.assertEqual([r["node_id"] for r in restored], list("abc"))
        self.assertEqual(len([r for r in rows if r.get("caller_batch")]), 3)
        self.assertEqual(sum(r.get("duration_ms") or 0 for r in rows), 24)
        # Future admissions use the committed record even with no scratch directory.
        case.check()
        self.assertEqual(len(case.calls), 1)

    def test_recent_failure_overrides_staging(self):
        self.interrupt()
        case = self.run_case
        case.store.log("downstream", "failed", "", node_id="a", outcome="failed")
        self.verify()
        self.assertIn(case.checks["a"], case.calls)
        self.assertEqual(json.loads(self.progress.read_text())["resumed"], 2)

    def test_same_declarations_in_another_workspace_ignore_staged_evidence(self):
        self.interrupt()
        other = fixtures.ReplayTests()
        other.setUp()
        self.addCleanup(other.doCleanups)
        with patch.dict(os.environ, TENON_VERIFY_DIR=str(self.folder)):
            other.check()
        self.assertCountEqual(other.calls, other.checks.values())
        self.assertEqual(json.loads(self.progress.read_text())["resumed"], 0)

    def test_resource_failure_stops_queued_checks_without_a_caller_verdict(self):
        for code, text in [(-9, ""), (137, ""), (1, "std::bad_alloc")]:
            calls = []

            def killed(argv, source):
                calls.append(source)
                return CompletedProcess(argv, code, text), 1

            with self.assertRaises(MemoryError):
                self.verify(killed)
            self.assertEqual(len(calls), 1)
            self.assertFalse(self.run_case.store.records("verifications"))

    def test_compiled_change_and_corrupt_staging_require_isolation(self):
        self.interrupt()
        case = self.run_case
        (case.artifacts / "A.olean.private").write_bytes(b"changed")
        for p in self.folder.glob("caller-*.json"):
            if not json.loads(p.read_text())["output"]:
                p.write_text('{"output":')
        self.verify()
        self.assertCountEqual(case.calls, case.checks.values())

    def test_source_change_outside_checked_set_invalidates_staged_results(self):
        self.interrupt()
        case = self.run_case
        (case.store.root / "Dependency.lean").write_text("import Init\n")
        self.verify()
        self.assertCountEqual(case.calls, case.checks.values())
        self.assertEqual(json.loads(self.progress.read_text())["resumed"], 0)

    def test_artifact_changed_mid_interrupted_check_is_not_staged(self):
        case = self.run_case
        artifact = case.artifacts / "A.olean"
        original = artifact.read_bytes()

        def change(command, source):
            if source == case.checks["a"]:
                artifact.write_bytes(b"different")
            elif source == case.checks["d"]:
                raise InterruptedError()
            return case.execute(command, source)

        with self.assertRaises(InterruptedError):
            self.verify(change)
        artifact.write_bytes(original)
        self.verify()
        self.assertEqual(case.calls[:2], [case.checks["a"], case.checks["d"]])
        self.assertEqual(case.calls[2].count("section"), 2)

    def test_custom_and_unexpected_output_always_recheck_in_isolation(self):
        case = self.run_case
        self.interrupt()
        case.names["a"] += "changed"
        rows = self.verify(generated="acd")
        progress = json.loads(self.progress.read_text())
        self.assertEqual(progress["fallback"], 2)
        self.assertEqual(progress["fallback_reason"], "changed")
        self.assertTrue(any(r["action_kind"] == "downstream_batch" for r in rows))
        self.assertFalse(any(r.get("caller_batch") or not r["duration_ms"] for r in rows))
        self.assertCountEqual([s for s in case.calls if "section" not in s], case.checks.values())

    def test_worker_progress_is_not_blocked_by_first_future(self):
        case = self.run_case
        second = Event()

        def execute(command, source):
            if source == case.checks["a"]:
                self.assertTrue(second.wait(5))
                self.assertGreaterEqual(json.loads(self.progress.read_text())["done"], 1)
            if source == case.checks["c"]:
                # The second worker can only start C after B finalized its progress.
                second.set()
            return case.execute(command, source)

        self.verify(execute, workers=2)
        self.assertEqual(json.loads(self.progress.read_text())["done"], 4)

    def test_only_timed_out_batch_is_isolated_on_retry(self):
        case = self.run_case
        case.check()

        def stall(command, source):
            if "@C.t" in source:
                raise InterruptedError()
            return case.execute(command, source)

        with patch.object(fixtures.cli, "_CALLER_BATCH_SIZE", 2):
            with self.assertRaises(InterruptedError):
                self.verify(stall)
            self.assertEqual(len(list(self.folder.glob("batch-*.json"))), 1)
            with patch.dict(os.environ, TENON_VERIFY_ISOLATE="1"):
                self.verify()
        self.assertFalse(list(self.folder.glob("batch-*.json")))
        self.assertEqual(case.calls[:2], [case.checks["c"], case.checks["d"]])
        self.assertEqual(case.calls[2].count("section"), 2)
        self.assertEqual(json.loads(self.progress.read_text())["rechecking"], 2)

    def test_pause_does_not_force_isolation(self):
        self.run_case.check()

        def pause(*_):
            raise InterruptedError()

        with self.assertRaises(InterruptedError):
            self.verify(pause)
        self.verify()
        self.assertEqual(len(self.run_case.calls), 1)

    def test_timing_uses_recent_calls_in_journal_order_across_repeated_nodes(self):
        case = self.run_case
        for duration in range(1, 26):
            case.store.log("downstream", "prior isolated check", "", node_id="a", duration_ms=duration)
        case.store.log("downstream", "failed", "", node_id="b", duration_ms=200, outcome="failed")
        case.store.log("downstream", "batch", "", node_id="b", duration_ms=200, caller_batch="batch")
        self.verify()
        self.assertEqual(json.loads(self.progress.read_text())["per_check_ms"], 15.5)
