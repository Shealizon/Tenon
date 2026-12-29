"""Accountless CLI, lease and concurrency checks for an installed Tenon or source tree."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path, PureWindowsPath
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Barrier
import time
import unittest
from unittest.mock import Mock, patch

from tenon.portable import (
    alive,
    file_lock,
    handoff,
    mount_directory,
    open_local,
    owned,
    private,
    private_dir,
    private_output,
    private_tempfile,
    relative_path,
    user_id,
    write_private,
)
from tenon_runtime import background
from tenon_runtime.monitor_data import _alive
from tenon_runtime.slots import model_slot
from tenon_runtime.state import Journal, RunError, check_database


class NativeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix="Tenon 临时 ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve() / "home"
        private_dir(self.home)
        self.assertTrue(private(self.home))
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

    def test_first_submission_reopens_without_settings(self):
        from tenon_runtime import Workspace

        # A request ID takes the submission lock before Journal.new creates runs.
        home = self.home.parent / "new-workspace"
        params = dict(problem="True", system_env="basic", request_id="first_submission")
        with patch.dict(os.environ, TENON_CODEX=sys.executable):
            os.environ.pop("TENON_TOKEN_FILE", None)
            run = Workspace.open(home).call("project.create", **params)["id"]
            self.assertTrue(private(home))
            self.assertTrue(private(home / "runs"))
            self.assertEqual(Workspace.open(home).call("project.create", **params)["id"], run)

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
        with os.fdopen(open_local(path, os.O_CREAT | os.O_EXCL | os.O_RDWR), "wb") as owner:
            self.assertTrue(owned(owner.fileno()))
            self.assertGreaterEqual(user_id(), 0)
        self.assertTrue(private(path))
        with path.open("r+b") as a, path.open("r+b") as b, path.open("r+b") as c:
            file_lock(a, shared=True)
            file_lock(b, shared=True, blocking=False)
            with self.assertRaises(BlockingIOError):
                file_lock(c, blocking=False)
        with path.open("r+b") as writer:
            file_lock(writer, blocking=False)

    def test_private_storage_and_replacement(self):
        target = self.home / "session.json"
        write_private(target, b"old")
        write_private(target, b"new")
        self.assertTrue(private(target))
        self.assertEqual(target.read_bytes(), b"new")
        with self.assertRaises(ValueError), private_output(target) as out:
            out.write(b"partial")
            raise ValueError("cancelled")
        self.assertEqual(list(self.home.iterdir()), [target])
        with private_tempfile() as tmp:
            self.assertTrue(private(tmp.fileno()))
            tmp.write(b"input")
            tmp.seek(0)
            self.assertEqual(tmp.read(), b"input")
        with self.assertRaises(FileExistsError):
            private_dir(target)
        self.assertEqual(target.read_bytes(), b"new")

    def test_database_rejects_linked_files(self):
        db = self.home / "local.db"
        self.assertFalse(check_database(db, "unsafe", create=False))
        self.assertFalse(db.exists())
        check_database(db, "unsafe")
        self.assertTrue(private(db))
        os.link(db, self.home / "other")
        with self.assertRaises(RunError):
            check_database(db, "unsafe")

    def test_concurrent_rollback_journal(self):
        path = self.home / "local.db"
        check_database(path, "unsafe")
        with closing(sqlite3.connect(path)) as writer, ThreadPoolExecutor(1) as pool:
            writer.execute("CREATE TABLE sample(n INTEGER)")
            writer.execute("INSERT INTO sample VALUES(1)")
            self.assertTrue(path.with_name("local.db-journal").exists())
            reader = pool.submit(check_database, path, "unsafe", create=False)
            time.sleep(0.025)
            writer.commit()
            self.assertTrue(reader.result(timeout=2))
            self.assertEqual(writer.execute("SELECT n FROM sample").fetchall(), [(1,)])

    def test_commit_unlinks_journal_during_lstat(self):
        db = self.home / "local.db"
        check_database(db, "unsafe")
        journal = db.with_name("local.db-journal")
        original = Path.lstat

        def during_commit(path):
            if path == journal and not seen:
                seen.append(path)
                return Mock(st_nlink=0)
            return original(path)

        seen = []
        with patch.object(Path, "lstat", during_commit):
            self.assertTrue(check_database(db, "unsafe", create=False))
        self.assertEqual(seen, [journal])
        # A new sidecar at the same path still has to pass all safety checks.
        seen.clear()
        journal.write_bytes(b"replacement")
        os.link(journal, self.home / "linked")
        with patch.object(Path, "lstat", during_commit), self.assertRaises(RunError):
            check_database(db, "unsafe", create=False)

    def test_untrusted_journal_stays_rejected(self):
        path = self.home / "local.db"
        check_database(path, "unsafe")
        journal = path.with_name("local.db-journal")
        journal.write_bytes(b"do not use")
        with patch("tenon_runtime.state.owned", side_effect=lambda p, info: p != journal):
            with self.assertRaises(RunError):
                check_database(path, "unsafe")
        self.assertEqual(journal.read_bytes(), b"do not use")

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

    @unittest.skipUnless(os.name == "nt", "Windows console inheritance")
    def test_background_venv_does_not_open_a_window(self):
        from tenon.portable import BACKGROUND_FLAGS

        self.assertTrue(BACKGROUND_FLAGS & subprocess.CREATE_NO_WINDOW)
        self.assertFalse(BACKGROUND_FLAGS & subprocess.DETACHED_PROCESS)
        # The venv redirector launches another python.exe. Check that process too.
        probe = """
import ctypes as c
from ctypes.wintypes import HWND
console = c.windll.kernel32.GetConsoleWindow
console.restype = HWND
visible = c.windll.user32.IsWindowVisible
visible.argtypes = [HWND]
print(bool(visible(console())))
"""
        child = subprocess.run(
            [*self.python, "-c", probe],
            capture_output=True,
            check=True,
            timeout=20,
            creationflags=BACKGROUND_FLAGS,
        )
        self.assertEqual(child.stdout.strip(), b"False")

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

        toolchain = os.getenv("TENON_TEST_TOOLCHAIN") or DEFAULT_TOOLCHAIN
        source = new_input(self.home / "委托", "反身性", None, None, toolchain)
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
