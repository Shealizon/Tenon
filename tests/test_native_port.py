"""Accountless CLI, lease and concurrency checks for an installed Tenon or source tree."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path, PureWindowsPath
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import time
import unittest

from tenon.portable import alive, file_lock, handoff, mount_directory, owned, private, relative_path, user_id
from tenon_runtime import background
from tenon_runtime.monitor_data import _alive
from tenon_runtime.slots import model_slot
from tenon_runtime.state import Journal, RunError


class NativeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix="Tenon 临时 ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.root = Path(background.__file__).resolve().parents[1]
        self.env = dict(os.environ, TENON_HOME=str(self.home), TENON_CODEX="false")
        self.python = [sys.executable, "-X", "utf8", "-B"]

    def test_cli_without_panel_or_account(self):
        result = subprocess.run(
            [*self.python, "-m", "tenon_runtime", "project", "list", "--json"],
            cwd=self.root,
            env=self.env,
            capture_output=True,
            timeout=20,
            check=True,
        )
        self.assertIn(json.loads(result.stdout), ([], {"projects": []}, {"runs": []}))

    def test_process_tree_and_native_paths(self):
        from tenon_runtime.assessment import process_sample

        self.assertGreater(process_sample(os.getpid(), {}, timeout=5)["rss_kib"], 0)
        for name in ("C:relative", "C:/Windows", "a/t.lean:ads", "a/NUL.lean", "/absolute"):
            with self.subTest(name=name):
                self.assertFalse(relative_path(PureWindowsPath(name)))
        self.assertTrue(relative_path(PureWindowsPath("数学/Module.lean")))

    def test_agent_transport_without_real_account(self):
        from tenon_runtime.codex import Codex, CodexTimeout

        with Codex(self.home) as client:
            client._process = subprocess.Popen(
                [
                    *self.python,
                    "-c",
                    "import sys; print(sys.stdin.readline(), end='', flush=True); sys.stdin.read()",
                ],
                cwd=self.home,
                env=self.env,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                bufsize=0,
            )
            if os.name != "nt":
                os.set_blocking(client._process.stdin.fileno(), False)
            client._buffer = bytearray()
            client._deadline = time.monotonic() + 10
            client._cancel = None
            client._send({"test": "合" * 40000})
            while (packet := client._receive()) is None:
                pass
            self.assertEqual(packet, {"test": "合" * 40000})
            client._deadline = time.monotonic() + 0.05
            with self.assertRaises(CodexTimeout):
                while client._receive() is None:
                    pass

    def test_native_lock_shared_access_and_owner(self):
        path = self.home / "权限.lock"
        with path.open("xb") as owner:
            self.assertTrue(owned(owner.fileno()))
            self.assertGreaterEqual(user_id(), 0)
        path.chmod(0o600)
        self.assertTrue(private(path))
        with path.open("r+b") as a, path.open("r+b") as b, path.open("r+b") as c:
            file_lock(a, shared=True)
            file_lock(b, shared=True, blocking=False)
            with self.assertRaises(BlockingIOError):
                file_lock(c, blocking=False)
        with path.open("r+b") as writer:
            file_lock(writer, blocking=False)

    def test_worker_handoff_survives_parent_close(self):
        journal = Journal.new(self.home)
        code = """import os,sys
from tenon.portable import received
fd=received(int(sys.argv[1]))
print('ready',flush=True)
sys.stdin.buffer.read()
os.close(fd)
"""
        with journal.lock() as fd, handoff(fd) as (inherited, options):
            child = subprocess.Popen(
                [*self.python, "-c", code, str(inherited)],
                env=self.env,
                cwd=self.root,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                **options,
            )
        with child:
            try:
                self.assertTrue(alive(child.pid))
                self.assertTrue(_alive(journal.path))
                with self.assertRaises(RunError), journal.lock():
                    self.fail("inherited writer lease was lost")
                out, err = child.communicate(timeout=10)
                self.assertEqual(child.returncode, 0, err)
                self.assertEqual(out.strip(), b"ready")
            finally:
                if child.poll() is None:
                    child.kill()
        self.assertFalse(_alive(journal.path))
        with journal.lock():
            self.assertTrue(journal.owned())

    def test_cancel_an_active_request(self):
        from tenon_runtime.pilot import _Cancelled

        path = self.home / "turn"
        with background.lease(path) as fd:
            cancel = _Cancelled(fd)
            self.assertFalse(cancel.is_set())
            path.unlink()
            self.assertTrue(cancel.is_set())

    def test_four_slots_and_readable_leases(self):
        path = self.home / "progress"
        with background.lease(path) as fd:
            background.publish(fd, {"active": 4})
            self.assertEqual(background.preview(path), {"active": 4})
            with background.lease(path) as second:
                self.assertIsNone(second)
        self.assertFalse(background.preview(path))
        rendezvous = Barrier(4, timeout=10)

        def occupy(index):
            with model_slot(self.home, "proof", limit=4) as slot:
                rendezvous.wait()
                return slot

        with ThreadPoolExecutor(max_workers=4) as pool:
            self.assertEqual(set(pool.map(occupy, range(4))), set(range(4)))

    def test_disposable_lake_mount(self):
        package = self.home / "packages"
        package.mkdir()
        with TemporaryDirectory(dir=self.home) as folder:
            mount = Path(folder) / "packages"
            mount_directory(package, mount)
            self.assertEqual(mount.resolve(), package)
        self.assertTrue(package.is_dir())

    @unittest.skipUnless(os.getenv("TENON_TEST_LEAN") == "1", "set TENON_TEST_LEAN=1 with installed Lake")
    def test_lean_preview_and_verified_submission(self):
        from tenon_runtime.lean import LeanTools
        from tenon_runtime.proof import ProofProject
        from tenon_runtime.protocol import DEFAULT_TOOLCHAIN, new_input

        source = new_input(self.home / "委托", "反身性", None, None, DEFAULT_TOOLCHAIN)
        project = ProofProject.prepare(source, self.home / "验证 project")
        name = "Main/Identity.lean"
        header = "import Init\ntheorem Main.identity (n : Nat) : n + 0 = n := by"
        project.declare("problem", dict(workspace="main", file=name, decl="Main.identity", header=header))
        editor = LeanTools(timeout=90)
        try:
            check = editor.check(project.root / "main", name, header + "\n  rfl\n")
            self.assertTrue(check["ok"], check.get("diagnostics"))
        finally:
            editor.close()
        project.submit("problem", "rfl")
        self.assertEqual(project.load_plan().states["problem"], "done")


if __name__ == "__main__":
    unittest.main(verbosity=2)
