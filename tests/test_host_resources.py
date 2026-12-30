"""Project-free admission and recovery tests. No Codex, Lean or network."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import errno
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch, Mock

from tenon import host_resources as h
from tenon_runtime import mathlib_warm
from tenon_runtime.codex import Codex, CodexError, CodexCancelled
from tenon_runtime.lean import LeanTools
from tenon_runtime.monitor_data import _failure_code
from tenon_runtime.proof import ProofProject
from tenon_runtime.slots import model_slot
from tenon_runtime.state import RunError


NORMAL = dict(memory=24 << 30, files=160000, total=184320, nodes=220000, node_total=263168, pressure=1)


class Limits(unittest.TestCase):
    def test_headroom(self):
        for updates, expected in [
            ({}, (2, 4, "normal")), ({"memory": 8 << 30}, (1, 4, "normal")),
            ({"pressure": 2}, (1, 2, "memory")), ({"pressure": 4}, (0, 0, "memory")),
            ({"pressure": None}, (1, 2, "unknown")), ({"nodes": 0}, (0, 0, "nodes")),
            ({"files": 18000}, (0, 0, "files")), ({"nodes": 41000}, (1, 2, "nodes")),
            ({"files": 25000}, (1, 2, "files")), ({"memory": None}, (1, 2, "unknown")),
            ({"nodes": None}, (1, 2, "unknown")), ({"files": None}, (1, 2, "unknown")),
        ]:
            with self.subTest(sample=updates):
                self.assertEqual(h.limits(h._DEFAULT, dict(NORMAL, **updates)), expected)
        self.assertEqual(h.limits(dict(lean=8, model=2), NORMAL), (2, 2, "normal"))
        self.assertEqual(h.limits(dict(lean=1, model=1), NORMAL), (1, 1, "normal"))

    def test_reclaimable_nodes(self):
        sample = {"kern.maxvnodes": 1000, "kern.num_vnodes": 990,
                  "kern.free_vnodes": 211, "vfs.vnstats.num_dead_vnodes": 124}
        with patch.object(h, "_read_counter", side_effect=sample.get):
            self.assertEqual(h._sample()["nodes"], 345)

    def test_other_platforms(self):
        with patch.object(h, "ENABLED", False), patch.object(h, "_root", side_effect=AssertionError):
            with h.reserve("lean"), h.reserve("model"):
                self.assertEqual(h.status(), {"supported": False})


@unittest.skipIf(os.name == "nt", "Mac advisory locks")
class Queue(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.home = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.folder = self.home / "locks"
        stack.enter_context(patch.object(h, "ENABLED", True))
        stack.enter_context(patch.object(h, "_root", return_value=self.folder))
        self.reading = NORMAL.copy()
        stack.enter_context(patch.object(h, "_sample", return_value=self.reading))
        stack.enter_context(patch.object(h, "_RAMP", 0))

    def test_settings_are_bounded_and_revisioned(self):
        info = h.status(dict(h._DEFAULT, lean=1, model=3))
        self.assertEqual(info["lean_limit"], 1)
        self.assertEqual(info["model_limit"], 3)
        with self.assertRaises(ValueError):
            h.status(h._DEFAULT)
        for bad in (dict(lean=True), dict(model=0), dict(lean=9), dict(model=17), dict(path="x")):
            with self.assertRaises(ValueError):
                h.status(dict(h._DEFAULT, revision=info["revision"], **bad))
        self.assertEqual(h.status()["revision"], info["revision"])
        self.assertEqual((self.folder / "limits.json").stat().st_mode & 0o077, 0)

    def test_foreign_file_refused(self):
        h.status()
        f = self.home / "outside"
        f.write_bytes(b"unchanged")
        (self.folder / "limits.json").symlink_to(f)
        with self.assertRaises(OSError):
            h.status(dict(h._DEFAULT, model=1))
        self.assertEqual(f.read_bytes(), b"unchanged")

    def test_setup_reuses_slot_without_bypassing_model_limit(self):
        with h.reserve("setup"), h.reserve("lean"), h.reserve("model"):
            s = h.status()
            self.assertEqual(s["active"], {"lean": 1, "model": 1})
            self.assertEqual(s["preparing"], 1)
            with self.assertRaises(h.Unavailable):
                h.acquire("setup", timeout=0)
            with h.acquire("lean", timeout=0):
                with self.assertRaises(h.Unavailable):
                    h.acquire("lean", timeout=0)
        self.assertEqual(h.status()["active"], {"lean": 0, "model": 0})

    def test_capacity_shrink_does_not_evict(self):
        with h.acquire("model"), h.acquire("model"):
            h.status(dict(h._DEFAULT, model=1))
            with self.assertRaises(h.Unavailable):
                h.acquire("model", timeout=0)
            self.assertEqual(h.status()["active"]["model"], 2)
        with h.acquire("model", timeout=0):
            self.assertEqual(h.status()["active"]["model"], 1)

    def test_fifo_setup_and_interleaved_lean(self):
        order = []

        def prepare(index, event):
            with h.reserve("setup", on_wait=lambda reason: event.set(), timeout=8):
                order.append(index)
                self.assertEqual(h.status()["preparing"], 1)
                time.sleep(.02)

        with ThreadPoolExecutor(max_workers=4) as pool:
            with h.reserve("setup"):
                jobs = []
                for i in range(4):
                    event = Event()
                    jobs.append(pool.submit(prepare, i, event))
                    self.assertTrue(event.wait(2))
                self.assertEqual(h.status()["waiting"]["lean"], 4)
                with h.acquire("lean", timeout=0):
                    self.assertEqual(h.status()["active"]["lean"], 2)
            for f in jobs:
                f.result(timeout=8)
        self.assertEqual(order, list(range(4)))
        self.assertFalse(list(self.folder.glob("*.wait")))

    def test_ramp(self):
        with patch.object(h, "_RAMP", 1), h.acquire("lean"):
            with self.assertRaises(h.Unavailable):
                h.acquire("lean", timeout=0)

    def test_low_capacity_blocks_and_cancel_cleans(self):
        for field, value in (("files", 8), ("pressure", 4), ("nodes", 8)):
            with patch.dict(self.reading, {field: value}):
                for kind in ("setup", "lean", "model"):
                    with self.assertRaises(h.Unavailable):
                        h.acquire(kind, timeout=0)
                stop = Event()
                with self.assertRaises(h.Unavailable):
                    h.acquire("lean", cancelled=stop.is_set, on_wait=lambda reason: stop.set(), timeout=1)
                self.assertEqual(h.status()["waiting"], {"lean": 0, "model": 0})
        with h.acquire("setup"):
            self.assertEqual(h.status()["preparing"], 1)

    def test_pressure_recovers_and_callback_can_observe(self):
        self.reading["pressure"] = 4
        signals = []

        def waiting(why):
            signals.append((why, h.status()["waiting"]["lean"]))
            self.reading["pressure"] = 1

        with h.reserve("setup", on_wait=waiting, timeout=2):
            self.assertEqual(signals, [("memory", 1)])

    def test_os_reclaims_crashed_owner(self):
        source = """
import os, sys
from pathlib import Path
from tenon import host_resources as h
h.ENABLED=True
h._sample=lambda: dict(memory=24 << 30, files=90000,total=120000,nodes=100000,node_total=150000,pressure=1)
h._root=lambda: Path(sys.argv[1])
ticket=h.acquire("setup",timeout=1)
os._exit(0)
"""
        subprocess.run([sys.executable, "-B", "-c", source, str(self.folder)], check=True, timeout=3)
        self.assertEqual(len(list(self.folder.glob("*.busy"))), 1)
        with h.acquire("setup", timeout=0):
            self.assertEqual(len(list(self.folder.glob("*.busy"))), 1)
        self.assertFalse(list(self.folder.glob("*.busy")))

    def test_model_connection_counts_once(self):
        with model_slot(self.home / "one", "api"), model_slot(self.home / "two", "pilot"):
            self.assertEqual(h.status()["active"]["model"], 1)
        self.assertEqual(h.status()["active"]["model"], 0)

    def test_warmer_defers(self):
        with h.acquire("setup"):
            self.assertEqual(mathlib_warm.warm(self.home, background=True),
                             dict(state="deferred", reason="resources"))

    def test_direct_lake_and_setup(self):
        stub = SimpleNamespace(cancel=None)
        stub._execute_command = lambda *a, **k: h.status()["active"]["lean"]
        self.assertEqual(ProofProject._run(stub, "lake", "env", cwd=self.home), 1)
        self.assertEqual(ProofProject._run(stub, "verify"), 0)
        with h.reserve("setup"):
            self.assertEqual(ProofProject._run(stub, "lake", "env", cwd=self.home), 1)

    def test_warm_editor_yields_to_waiter(self):
        h.status(dict(h._DEFAULT, lean=1))
        editor = LeanTools()
        server = Mock()

        def query(root, *args, **opts):
            editor._servers[(root, False)] = {"server": server}
            return True

        editor._query = query
        try:
            editor._document(self.home, "test", "", time.monotonic())
            editor._document(self.home, "test", "", time.monotonic())
            self.assertEqual(h.status()["active"]["lean"], 1)
            with h.acquire("setup", timeout=4):
                server.close.assert_called_once()
                self.assertFalse(editor._servers)
        finally:
            editor.close()

    def test_editor_failure_returns_slot(self):
        editor = LeanTools()
        editor._query = Mock(side_effect=RuntimeError("broken"))
        with self.assertRaises(RuntimeError):
            editor._document(self.home, "test", "", time.monotonic())
        self.assertEqual(h.status()["active"]["lean"], 0)

    def test_import_diagnostic(self):
        (self.home / "lake-manifest.json").write_text("{}")
        p = SimpleNamespace(_workspace=lambda env: self.home, environment=None,
                            _run=Mock(side_effect=OSError(errno.ENFILE, "raw path")))
        with self.assertRaisesRegex(RunError, "系统文件或内存资源不足"):
            mathlib_warm._probe(p)
        self.assertEqual(_failure_code(dict(state="setup_failed", detail="系统文件或内存资源不足")), "resources")


class Configuration(unittest.TestCase):
    def setUp(self):
        self.cli = c = Codex(Path.cwd())
        c._start = Mock()
        c._deadline = time.monotonic() + 10
        c._cancel = Event()

    def test_reopen_once_before_any_turn(self):
        c = self.cli
        c._rpc = Mock(side_effect=[
            CodexError("read failed", "api_error"), {"config": {}},
            {"thread": dict(id="new", originator=c._client, ephemeral=True, status={"type": "idle"}),
             "approvalPolicy": "never", "sandbox": {"type": "readOnly"}},
            {"data": []}
        ])
        deadline = c._deadline
        c._open_thread(None, isolated=True)
        self.assertEqual([call.args[0] for call in c._rpc.call_args_list],
                         ["config/read", "config/read", "thread/start", "mcpServerStatus/list"])
        c._start.assert_called_once()
        self.assertEqual(c._deadline, deadline)

    def test_no_blind_retries(self):
        c = self.cli
        for kind in ("authentication", "unsupported_protocol", "rate_limit", "invalid_request", "usage_limit"):
            c._rpc = Mock(side_effect=CodexError("refused", kind))
            with self.assertRaises(CodexError) as issue:
                c._open_thread(None)
            self.assertEqual(issue.exception.category, kind)
            c._start.assert_not_called()

    def test_repeated_config_error_classified(self):
        c = self.cli
        c._rpc = Mock(side_effect=CodexError("read failed", "api_error"))
        with self.assertRaises(CodexError) as exc:
            c._open_thread(None)
        self.assertEqual(exc.exception.category, "client_config")
        self.assertEqual(c._rpc.call_count, 2)
        for category in ("client_config", "api_error"):
            self.assertEqual(_failure_code(dict(
                state="failed", detail=f"Codex rejected config/read ({category})")), "client-config")

    def test_cancel_before_reopen(self):
        c = self.cli
        c._rpc = Mock(side_effect=CodexError("read failed", "api_error"))
        c._cancel.set()
        with self.assertRaises(CodexCancelled):
            c._open_thread(None)
        c._start.assert_not_called()


if __name__ == "__main__":
    unittest.main()
