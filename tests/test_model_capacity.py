"""Synthetic slot requests only. No project, account, Lean or model."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, nullcontext
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon import host_resources as host
from tenon_runtime import runtime, slots
from tenon_runtime.state import RunError


@unittest.skipIf(os.name == "nt", "requires advisory file locks")
class ModelCapacity(unittest.TestCase):
    def setUp(self):
        self.stack = s = ExitStack()
        self.addCleanup(s.close)
        self.home = Path(s.enter_context(TemporaryDirectory())).resolve()
        self.locks = self.home / "host"
        self.config = dict(max_agents=4, model_gateway=2)
        self.sample = dict(
            memory=24 << 30, files=160000, total=184320, nodes=220000, node_total=263168, pressure=1,
        )
        s.enter_context(patch.object(host, "ENABLED", True))
        s.enter_context(patch.object(host, "_root", return_value=self.locks))
        s.enter_context(patch.object(host, "_sample", return_value=self.sample))
        s.enter_context(patch.object(host, "_process_files", return_value=(1024, 2048)))
        s.enter_context(patch.object(runtime.connections, "connection_slot", return_value=nullcontext()))
        self.save(16)

    def save(self, n):
        return host.status(dict(lean=0, model=n, revision=host.status()["revision"]))

    def test_isolated_settings_legacy_bound_and_downgrade(self):
        self.assertEqual(host.status()["model_max"], 16)
        for n in (9, 12, 15, 16, 8, 1):
            state = self.save(n)
            self.assertEqual((state["model"], host.status()["model_limit"]), (n, n))
            old = json.loads((self.locks / "limits.json").read_text())
            self.assertEqual(old, dict(lean=0, model=min(8, n), revision=state["revision"]))
            self.assertEqual(len(list(self.locks.glob("models-*.json"))), int(n > 8))
        for n in (0, 17, "16", True, 1.5):
            with self.assertRaises(ValueError):
                self.save(n)
        self.assertEqual(host.status()["model"], 1)

    def test_atomic_commit_does_not_activate_new_limits_on_failure(self):
        initial = host.status()
        original = host.write_private

        def interrupted(path, data):
            if path.name == "limits.json":
                raise OSError("interrupted")
            original(path, data)

        with patch.object(host, "write_private", side_effect=interrupted):
            with self.assertRaises(OSError):
                self.save(10)
        self.assertEqual(host.status(), initial)
        with self.assertRaises(ValueError):
            host.status(dict(lean=0, model=16, revision="initial"))
        self.assertEqual(host.status(), initial)

    def test_mismatched_record_or_legacy_save(self):
        base = dict(lean=0, model=8, revision=host.status()["revision"])
        path = host._extension(self.locks, base)
        host.write_private(path, json.dumps(dict(base, model=16, lean=1)).encode())
        with self.assertRaises(ValueError):
            host.status()
        host.write_private(self.locks / "limits.json", json.dumps(dict(base, revision="b"*32)).encode())
        self.assertEqual(host.status()["model"], 8)

    def test_project_queues_still_enforce_project_max(self):
        self.assertEqual(slots.gateway_version(), 2)
        self.assertIsNone(slots.project_scope("x", dict(model_gateway=1)))
        self.assertIsNone(slots.project_scope("", self.config))
        self.assertEqual(slots.project_scope("x", self.config), "x")
        with patch.object(host, "ENABLED", False):
            self.assertIsNone(slots.project_scope("x", self.config))
            self.assertEqual(slots.gateway_version(), 1)
        with self.assertRaises(RunError):
            slots.validate_slots("max_agents", 16)
        with self.assertRaises(RunError):
            slots.validate_slots("lean_slots", 16)
        self.assertEqual(slots.MAX_SLOTS, 8)
        with slots.model_slot(self.home, "pilot", scope="x", limit=1), \
                slots.model_slot(self.home, "manager", scope="y", limit=1):
            self.assertEqual(host.status()["active"]["model"], 2)
            until = time.monotonic()+0.2
            with self.assertRaises(RunError):
                with slots.model_slot(self.home, "prover", scope="x", limit=1,
                                      cancelled=lambda: time.monotonic() >= until):
                    self.fail("Project was overbooked")

    def test_connection_slots_are_not_widened(self):
        with slots.model_slot(self.home, "api", scope="x", limit=1):
            until = time.monotonic()+0.2
            with self.assertRaises(RunError):
                with slots.model_slot(self.home, "api", scope="y", limit=1,
                                      cancelled=lambda: time.monotonic() >= until):
                    self.fail("Connection was overbooked")
            self.assertEqual(host.status()["active"]["model"], 0)

    def test_real_admission_uses_local_indices_and_one_host_queue(self):
        config = self.config

        def agents(i):
            journal = SimpleNamespace(
                id=str(i), home=self.home, has_messages=lambda _: False,
                rows=lambda _: [{"config": json.dumps(config)}],
            )
            return runtime.Agents(journal, None, config)

        def admission(group, k):
            return group._slot("prover:" + str(k), str(k), 0, False, announce=False)

        def enter_last():
            with admission(agents(5), 1) as (i, *_):
                return i

        with ThreadPoolExecutor(1) as pool, ExitStack() as stack:
            for run in range(4):
                group = agents(run)
                for j in range(4):
                    self.assertEqual(stack.enter_context(admission(group, j))[0], j)
            self.assertEqual(host.status()["active"]["model"], 16)
            parked = pool.submit(enter_last)
            end = time.monotonic()+3
            while not host.status()["waiting"]["model"] and time.monotonic() < end:
                time.sleep(.01)
            self.assertFalse(parked.done())
            self.assertEqual(host.status()["waiting"]["model"], 1)
            stack.close()
            self.assertEqual(parked.result(3), 0)
        self.assertEqual(host.status()["active"]["model"], 0)

    def test_pressure_and_shrink_do_not_kill_existing_work(self):
        with ExitStack() as leases:
            for _ in range(16):
                leases.enter_context(host.acquire("model", timeout=0))
            with self.assertRaises(host.Unavailable):
                host.acquire("model", timeout=0)
            self.assertEqual(self.save(7)["active"]["model"], 16)
            self.sample["pressure"] = 2
            self.assertEqual(host.status()["model_limit"], 2)
            self.sample["pressure"] = 4
            self.assertEqual(host.status()["model_limit"], 0)
            self.assertEqual(host.status()["model"], 7)
            with self.assertRaises(host.Unavailable):
                host.acquire("model", timeout=0)
        self.assertEqual(host.status()["active"]["model"], 0)
