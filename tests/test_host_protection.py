"""Project-free host pressure and sanitized failure handling. No live providers."""

from contextlib import ExitStack
import errno
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon import host_resources as host
from tenon_runtime import pilot
from tenon_runtime.codex import Codex, CodexError
from tenon_runtime.monitor_data import _failure_code


GIB = 1 << 30
NORMAL = dict(
    memory=24 * GIB,
    files=160000,
    total=184320,
    nodes=220000,
    node_total=263168,
    headroom=8 * GIB,
    pressure=1,
    swap_used=0,
    swap_total=0,
)


@unittest.skipIf(os.name == "nt", "host leases use advisory file locks on macOS")
class Protection(unittest.TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.home = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
        self.stats = NORMAL.copy()
        self.clock = 1_000_000_000
        stack.enter_context(patch.object(host, "_root", return_value=self.home / "locks"))
        stack.enter_context(patch.object(host, "ENABLED", True))
        stack.enter_context(patch.object(host, "_sample", return_value=self.stats))
        self.fds = stack.enter_context(patch.object(host, "_process_files", return_value=(900, 1024)))
        stack.enter_context(patch.object(host.time, "monotonic_ns", side_effect=lambda: self.clock))
        stack.enter_context(patch.object(host, "_RAMP", 2))

    def verify(self, lean, model, reason, *, advance=0):
        self.clock += int(advance * 1e9)
        state = host.status()
        self.assertEqual((state["lean_limit"], state["model_limit"], state["reason"]), (lean, model, reason))

    def test_pressure_is_not_inferred_from_old_swap_alone(self):
        for sample, expected in [
            (dict(swap_used=2 * GIB, swap_total=2 * GIB), (2, 4, "normal")),
            (dict(headroom=GIB), (1, 2, "memory")),
            (dict(headroom=GIB, swap_used=2 * GIB, swap_total=2 * GIB), (0, 0, "memory")),
            (dict(headroom=GIB, pressure=2), (0, 0, "memory")),
            (dict(pressure=4), (0, 0, "memory")),
            (dict(headroom=None), (1, 2, "unknown")),
            (dict(swap_used=None), (1, 2, "unknown")),
            (dict(swap_total=None, files=0), (0, 0, "files")),
        ]:
            with self.subTest(sample=sample):
                self.assertEqual(host.limits(host._DEFAULT, dict(NORMAL, **sample)), expected)

    def test_stepwise_resume_and_relapse(self):
        self.verify(2, 4, "normal")
        self.stats["files"] = 1
        self.verify(0, 0, "files")
        self.stats["files"] = NORMAL["files"]
        self.verify(0, 0, "recovering")
        self.verify(0, 0, "recovering", advance=1)
        with self.assertRaises(host.Unavailable):
            host.acquire("model", timeout=0)
        self.stats["pressure"] = 4
        self.verify(0, 0, "memory")
        self.stats["pressure"] = 2
        self.verify(0, 0, "memory", advance=6)
        self.stats["pressure"] = 1
        self.verify(0, 0, "recovering")
        self.verify(1, 1, "recovering", advance=2)
        with host.acquire("model", timeout=0):
            with self.assertRaises(host.Unavailable):
                host.acquire("model", timeout=0)
        self.verify(2, 2, "recovering", advance=2)
        self.verify(2, 3, "recovering", advance=2)
        self.verify(2, 4, "normal", advance=2)

    def test_local_fd_limit_does_not_block_other_workers(self):
        self.fds.return_value = (14, 256)
        self.verify(0, 0, "process")
        for kind in ("model", "lean", "setup"):
            with self.assertRaisesRegex(host.Unavailable, "当前进程"):
                host.acquire(kind, timeout=0)
        self.assertFalse(list((self.home / "locks").glob("*.wait")))
        self.fds.return_value = (46, 256)
        self.verify(1, 1, "process")
        self.fds.return_value = (180, 256)
        self.verify(2, 4, "normal")
        with host.acquire("setup", timeout=0):
            self.assertEqual(host.status()["preparing"], 1)
        self.fds.return_value = (None, None)
        self.verify(1, 2, "unknown")

    def test_defers_standby_for_active_lean_or_model(self):
        for pool in ("lean", "model"):
            with host.acquire(pool, timeout=0):
                self.clock += 4 * 10**9
                with self.assertRaises(host.Unavailable):
                    host.acquire("setup", timeout=0, background=True)
        self.stats["pressure"] = 2
        with self.assertRaises(host.Unavailable):
            host.acquire("setup", timeout=0, background=True)
        self.assertEqual(host.status()["waiting"], {"model": 0, "lean": 0})

    def test_failed_and_cancelled_owner_no_new_turn(self):
        for code in (errno.ENFILE, errno.EMFILE, errno.ENOMEM):
            with patch.object(host, "_checked", side_effect=OSError(code, "/private/file")):
                with self.assertRaises(host.Unavailable) as error:
                    host.acquire("model")
            self.assertNotIn("/private/", str(error.exception))
        with self.assertRaises(host.Unavailable):
            host.acquire("model", cancelled=lambda: True)
        self.assertEqual(host.status()["active"], {"model": 0, "lean": 0})

    def test_file_pressure_preflight(self):
        with Codex(self.home) as client:
            with patch.object(client, "_connect", side_effect=OSError(errno.EMFILE, "/private/file")):
                with self.assertRaises(CodexError) as err:
                    client.turn("unused", {})
            self.assertEqual(err.exception.category, "resources")
            self.assertNotIn("/private/", str(err.exception))
            self.assertEqual(_failure_code(dict(state="failed", detail=str(err.exception))), "resources")

    def test_sanitized_failure_no_fake_usage(self):
        key = "draft"
        with pilot._store(self.home) as db:
            db.execute("INSERT INTO threads(id,run,title,updated) VALUES(?, '', 'Local', '0')", (key,))
        for code, text in [
            ("client_config", "配置读取失败"),
            ("api_error", "服务异常"),
            ("api_connection", "无法连接"),
            ("resources", "资源不足"),
            ("server_busy", "繁忙"),
            ("private string", "助手暂时"),
        ]:
            job = pilot._Request(self.home, "", key, {})
            job.model = pilot.DEFAULT_MODEL
            with pilot._store(self.home) as db:
                db.execute("UPDATE threads SET pending=? WHERE id=?", (job.token, key))
            with patch.object(job, "_answer", side_effect=CodexError("sensitive-value", code)) as turn:
                job.execute()
            turn.assert_called_once()
            with pilot._store(self.home) as db:
                row = db.execute(
                    "SELECT error,updated,pending,failure FROM threads WHERE id=?", (key,)
                ).fetchone()
                self.assertEqual(db.execute("SELECT count(*) FROM usage").fetchone()[0], 0)
                self.assertIsNone(row["pending"])
                self.assertIn(text, row["error"])
                details = json.loads(row["failure"])
                self.assertEqual(
                    details,
                    {
                        "stage": "config" if code == "client_config" else "local",
                        "category": "unknown" if code == "private string" else code,
                        "time": row["updated"],
                    },
                )
                self.assertNotIn("sensitive-value", str(dict(row)))
        self.assertFalse((self.home / "runs").exists())

    def test_serial_setup_independent_model_slots_and_abrupt_owner_exit(self):
        """Pipe synchronization instead of heavy jobs or machine pressure."""
        import select
        import subprocess
        import sys

        worker = """
from tenon import host_resources as h
from pathlib import Path
import sys
h._root = lambda: Path(sys.argv[1])
h._sample = lambda: dict(memory=24<<30,files=90000,total=120000,nodes=100000,node_total=150000,pressure=1)
h._process_files = lambda: (900,1024)
h._RAMP = 0
h.ENABLED = True
with h.acquire(sys.argv[2],on_wait=lambda why:print('waiting',flush=True),timeout=20):
    print('busy',flush=True)
    sys.stdin.readline()
"""

        def launch(pool, want):
            p = subprocess.Popen(
                [sys.executable, "-B", "-c", worker, str(self.home / "locks"), pool],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                text=True,
            )

            def close():
                if p.poll() is None:
                    p.kill()
                p.wait(timeout=5)
                p.stdin.close()
                p.stdout.close()

            self.addCleanup(close)
            state(p, want)
            return p

        def state(p, want):
            self.assertTrue(select.select([p.stdout], [], [], 5)[0])
            self.assertEqual(p.stdout.readline().strip(), want)

        def end(p, *, crash=False):
            if crash:
                p.kill()
            else:
                p.stdin.write("done\n")
                p.stdin.flush()
            rc = p.wait(timeout=5)
            self.assertEqual(rc != 0, crash)

        host.status(dict(host._DEFAULT, model=2))
        jobs = [launch("setup", "busy" if not i else "waiting") for i in range(5)]
        models = [launch("model", "busy" if i < 2 else "waiting") for i in range(4)]
        self.assertEqual(host.status()["active"], {"lean": 1, "model": 2})
        self.assertEqual(host.status()["waiting"], {"lean": 4, "model": 2})
        end(jobs[0], crash=True)
        end(models[3], crash=True)
        end(models[0])
        state(models[2], "busy")
        self.assertEqual(host.status()["active"]["model"], 2)
        for i in range(1, 5):
            state(jobs[i], "busy")
            self.assertEqual(host.status()["preparing"], 1)
            self.assertEqual(host.status()["waiting"]["lean"], 4 - i)
            end(jobs[i])
        for p in models[1:3]:
            end(p)
        self.assertEqual(host.status()["active"], {"lean": 0, "model": 0})
        self.assertEqual(host.status()["waiting"], {"lean": 0, "model": 0})
        self.assertFalse(any(x for x in (self.home / "locks").iterdir() if x.suffix in (".busy", ".wait")))
