"""Synthetic v2 hierarchy. No real cgroup is touched or application started."""

import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon import linux_pressure as lp
from tenon_runtime.parallel import ToolQueue

GIB = 1 << 30
PSI = "some avg10=0.00 avg60=0.00 avg300=0.00 total=0\nfull avg10=0.00 avg60=0.00 avg300=0.00 total=0\n"


class Pressure(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.proc = Path(tmp.name) / "proc"
        self.root = Path(tmp.name) / "cgroup"
        self.group = self.root / "pool" / "service"
        self.group.mkdir(parents=True)
        (self.proc / "self").mkdir(parents=True)
        (self.proc / "pressure").mkdir()
        (self.proc / "pressure/memory").write_text(PSI)
        (self.proc / "self/cgroup").write_text("0::/pool/service\n")
        (self.proc / "vmstat").write_text("pswpout 1\n")
        (self.proc / "meminfo").write_text("MemTotal: 33554432 kB\nMemAvailable: 31457280 kB\n")
        for path in (self.group, self.group.parent, self.root):
            (path / "cpu.max").write_text("max 100000\n")
            (path / "memory.max").write_text("max\n")
            (path / "memory.high").write_text("max\n")
            (path / "memory.current").write_text(str(GIB))
            (path / "memory.events").write_text("high 0\nmax 0\noom 0\noom_kill 0\n")
            (path / "memory.swap.current").write_text("0")
            (path / "memory.pressure").write_text(PSI)
        (self.group / "memory.high").write_text(str(24 * GIB))
        (self.group / "cpu.max").write_text("700000 100000")
        self.tracker = lp.Tracker()
        self.affinity = patch.object(os, "sched_getaffinity", create=True, return_value=set(range(8)))
        self.mask = self.affinity.start()
        self.addCleanup(self.affinity.stop)

    def read(self):
        self.details = {}
        return self.tracker.read(self.details, proc=self.proc, root=self.root)

    def test_min_of_host_ancestor_and_service(self):
        self.assertEqual(self.read(), (1, 1))
        self.assertEqual(self.details["auto_cap"], 3)
        self.assertEqual(self.details["headroom_mib"], 23 * 1024)
        (self.group.parent / "cpu.max").write_text("199999 100000")
        self.assertEqual(self.read(), (1, 1))
        self.assertEqual(self.details["auto_cap"], 1)
        (self.root / "memory.max").write_text(str(10 * GIB))
        (self.root / "memory.current").write_text(str(9 * GIB))
        self.assertEqual(self.read(), (4, 1))
        self.assertEqual(self.details["headroom_mib"], 1024)

    def test_stall_events_swaps_and_recovery(self):
        with patch.object(lp, "monotonic", return_value=1) as tick:
            self.assertEqual(self.read(), (1, 1))
            (self.group / "memory.events").write_text("high 0\nmax 1\noom 1\noom_kill 1")
            self.assertEqual(self.read(), (4, 1))
            tick.return_value = 29
            self.assertEqual(self.read(), (2, 1))
            tick.return_value = 35
            self.assertEqual(self.read(), (1, 1))
            (self.proc / "vmstat").write_text("pswpout 8\n")
            self.assertEqual(self.read(), (2, 8))
            tick.return_value = 80
            (self.group / "memory.swap.current").write_text("4096")
            self.assertEqual(self.read(), (2, 8))
            tick.return_value = 120
            self.assertEqual(self.read(), (1, 8))
        (self.proc / "pressure/memory").write_text(PSI.replace("0.00", "2.50"))
        self.assertEqual(self.read(), (4, 8))

    def test_missing_unknown_or_malformed_never_green(self):
        for name, text in [
            ("cpu.max", "0 0"),
            ("memory.pressure", PSI.replace("0.00", "nan")),
            ("memory.events", "high 0"),
            ("memory.high", "-1"),
            ("memory.swap.current", ""),
        ]:
            path = self.group / name
            original = path.read_text()
            path.write_text(text)
            self.assertEqual(self.read(), (None, None))
            self.assertFalse(self.details)
            path.write_text(original)
        (self.proc / "self/cgroup").write_text("0::/../../pool/service")
        self.assertEqual(self.read(), (None, None))
        (self.proc / "self/cgroup").write_text("0::/pool/service")
        (self.group / "memory.current").unlink()
        self.assertEqual(self.read(), (None, None))

    def test_cpu_mask_and_quota_reduction_affect_admission_without_preempting_work(self):
        with (
            patch("tenon_runtime.proof._memory_pressure", side_effect=self.signal),
            patch("tenon_runtime.proof.time.monotonic", return_value=0) as now,
        ):
            queue = ToolQueue()
            with queue.lean(workers=2):
                self.mask.return_value = {1}
                now.return_value = 6
                queue.sample_lean()
                state = queue.lean_snapshot()
                self.assertEqual((state["limit"], state["active"]), (1, 2))
                (self.group / "memory.events").unlink()
                now.return_value = 12
                queue.sample_lean()
                self.assertEqual(queue.lean_snapshot()["limit"], 1)
            state = queue.lean_snapshot()
            self.assertEqual((state["active"], state["queue_samples"]), (0, 1))

    def signal(self, *, details, **kwargs):
        sample = self.read()
        details.update(self.details)
        return sample

    def test_two_independent_queues_and_recent_wait_distribution(self):
        q, other = ToolQueue(), ToolQueue()
        with patch("tenon_runtime.proof._memory_pressure", side_effect=self.signal):
            with q.lean(), other.lean():
                self.assertEqual(q.lean_snapshot()["active"], 1)
                self.assertEqual(other.lean_snapshot()["active"], 1)
        q._waits.extend(range(1, 129))
        state = q.lean_snapshot()
        self.assertEqual(
            (state["queue_samples"], state["queue_p50_ms"], state["queue_p95_ms"]), (128, 64, 122)
        )
        self.assertEqual(other.lean_snapshot()["queue_samples"], 1)
