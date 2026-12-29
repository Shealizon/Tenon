"""Limits and progress never turn uncommitted work into proof evidence."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime.proof import _Acceptance, VerificationLimit, ProofError
from tenon_runtime.state import Halt
from tests.test_publication_lean import prepare, PAIR


class VerificationWindowTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.events = []

    def window(self, fixed=0):
        window = _Acceptance(
            self.home / "audit", 1710, 1200, fixed, lambda **data: self.events.append(data), True
        )
        window.start()
        sample = dict(
            phase="audit", done=4, total=1710, isolated=344, batches=43, workers=1, per_check_ms=4047
        )
        (window.folder / "progress.json").write_text(json.dumps(sample))
        window.poll()
        return window

    def test_fallback_progress_exposes_only_a_known_reason(self):
        window = self.window()
        progress = window.folder / "progress.json"
        data = dict(window.last, fallback=32, fallback_reason="unmapped")
        progress.write_text(json.dumps(data))
        window.poll()
        self.assertEqual(self.events[-1]["fallback_reason"], "unmapped")
        progress.write_text(json.dumps(dict(data, done=5, fallback_reason="private Lean output")))
        window.poll()
        self.assertEqual(window.last, data)

    def test_grouping_cold_inputs_and_wall_limit(self):
        window = self.window()
        self.assertEqual(window.limit, 2649)
        window.started -= 1201
        self.assertGreater(window.poll(), 0)
        window.changed -= 1201
        with self.assertRaisesRegex(VerificationLimit, "未推进"):
            window.poll()
        window = self.window(1200)
        window.started -= 1201
        with self.assertRaisesRegex(VerificationLimit, "时限"):
            window.poll()

    def test_corrupt_or_regressing_samples_do_not_reset_the_watchdog(self):
        window = self.window()
        for raw in (
            "{",
            "null",
            "[]",
            '{"phase":"audit","total":1710,"done":0}',
            '{"phase":"audit","total":1710,"done":100,"per_check_ms":1e999}',
        ):
            (window.folder / "progress.json").write_text(raw)
            previous = window.changed
            window.poll()
            self.assertEqual(window.changed, previous)
            self.assertEqual(window.last["done"], 4)
        window.start()
        self.assertEqual(window.attempt, 2)
        self.assertEqual(window.limit, 2400)
        window.report(
            dict(
                phase="downstream",
                done=0,
                total=1710,
                isolated=1709,
                batches=0,
                workers=1,
                per_check_ms=120000,
            )
        )
        self.assertEqual(window.limit, 86400)

    def test_real_lean_retry_after_interrupt_rolls_back_before_rechecking(self):
        sup = prepare(self.home, PAIR)
        project = sup.project
        original = project._verify
        attempts = []

        def verify(*args, **kwargs):
            if not project._acceptance:
                return original(*args, **kwargs)
            receipt = project.root / "main/.tenon/operations.jsonl"
            attempts.append(receipt.stat().st_size)
            original(*args, **kwargs)
            if len(attempts) == 1:
                raise VerificationLimit("simulated loss before commit")

        with patch.object(project, "_verify", verify), self.assertRaises(Halt) as stop:
            sup._work()
        self.assertEqual(stop.exception.state, "completed", str(stop.exception))
        self.assertEqual(len(attempts), 2)
        self.assertEqual(attempts[0], attempts[1])
        self.assertFalse(list(sup.db.path.glob(".verify-*")))
        rows = sup.db.events(limit=500)
        self.assertEqual(sum(r["kind"] == "verified" for r in rows), 1)
        self.assertEqual(sum(r["data"].get("phase") == "retry" for r in rows), 1)
        self.assertTrue(any(r["data"].get("attempt") == 2 and r["data"].get("done") == 3 for r in rows))

    def test_memory_retry_stays_serial_and_pause_never_replays(self):
        sup = prepare(self.home, PAIR)
        project = sup.project
        original = project._audit
        grants = []

        def audit(workspace, checks, incremental, workers):
            if project._acceptance:
                grants.append(workers)
                if len(grants) == 1:
                    project._acceptance.start()
                    raise VerificationLimit("killed", memory=True)
            return original(workspace, checks, incremental, workers)

        with patch.object(project, "_audit", audit), self.assertRaises(Halt) as stop:
            sup._work()
        self.assertEqual(stop.exception.state, "completed")
        self.assertEqual(len(grants), 2)
        self.assertEqual(grants[1], 0)
        with (
            patch.object(project, "audit_checkpoint", side_effect=Halt("paused", "已暂停")),
            patch.object(project, "_verify", wraps=project._verify) as attempts,
            self.assertRaises(Halt),
        ):
            project.accept(partial=True)
        attempts.assert_called_once()
        self.assertFalse((project.root / ".proof-pending.json").exists())
        self.assertEqual(len(sup.db.rows("SELECT 1 FROM events WHERE kind='verified'")), 1)

    def test_limited_attempts_and_no_retry_of_math_error(self):
        sup = prepare(self.home, PAIR)
        p = sup.project
        with patch.object(p, "_run", side_effect=VerificationLimit("timeout")) as gate:
            # Exercise the actual process boundary for a second pair of checks below.
            with self.assertRaises(VerificationLimit):
                p._verify("main")
            self.assertEqual(gate.call_count, 1)
        with self.assertRaises(Halt) as stop:
            sup._work()
        self.assertEqual(stop.exception.state, "completed")
        for error, count in [(VerificationLimit("timeout"), 2), (ProofError("type mismatch"), 1)]:

            def fail(*a, **kw):
                p._acceptance.start()
                raise error

            with patch.object(p, "_verify", side_effect=fail) as gate, self.assertRaises(type(error)):
                p.accept(partial=True)
            self.assertEqual(gate.call_count, count)
            self.assertFalse((p.root / ".proof-pending.json").exists())
