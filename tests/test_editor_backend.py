"""Versioned diagnostics only. No Tenon run, journal, gate or model."""
from pathlib import Path
import subprocess
import shutil
import sys
import unittest
from tempfile import TemporaryDirectory
from unittest.mock import patch

from tenon import host_resources
from tenon.hot import Server
from tenon_runtime.lean import LeanTools, LeanError, _file_worker
from tenon_runtime.protocol import BASIC_LAKEFILE


class Backend(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        (root / "Main").mkdir()
        (root / "lakefile.toml").write_text(BASIC_LAKEFILE)
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        self.api = LeanTools(timeout=30)
        self.addCleanup(self.api.close)
        self.file = "Main/Test.lean"
        self.head = "import Init\ntheorem test (x : Nat) : x = x := by\n"

    def test_unknown_configuration_uses_workspace_server(self):
        self.assertFalse(_file_worker(self.root))  # No manifest yet
        (self.root / "lake-manifest.json").write_text('{"packages":[]}')
        (self.root / "lakefile.toml").write_text('moreGlobalServerArgs = ["-j1"]\n' + BASIC_LAKEFILE)
        self.assertFalse(_file_worker(self.root))
        (self.root / "lakefile.toml").write_text(BASIC_LAKEFILE)
        (self.root / "lean-toolchain").write_text("other\n")
        self.assertFalse(_file_worker(self.root))

    def test_late_responses_never_replace_current_version(self):
        server = Server(self.root / self.file, timeout=2)
        server.worker = True
        def diagnostics(version, uri, body):
            server.inbox.put(dict(method="textDocument/publishDiagnostics", params=dict(
                uri=uri, version=version, diagnostics=[body])))
        with patch.object(server, "send"):
            diagnostics(1, server.uri, "first")
            server.inbox.put(dict(id=1, result={}))
            self.assertEqual(server.check("v1"), ["first"])
            diagnostics(2, server.uri, "latest")
            diagnostics(1, server.uri, "stale")
            diagnostics(2, "other", "wrong")
            server.inbox.put(dict(id=1, result={}))
            server.inbox.put(dict(id=2, result={}))
            self.assertEqual(server.check("v2"), ["latest"])
            diagnostics(1, server.uri, "not-current")
            server.inbox.put(dict(id=3, result={}))
            with self.assertRaises(OSError):
                server.check("v3")

    @patch("tenon_runtime.lean._file_worker", return_value=True)
    def test_worker_restart_falls_back_once_and_drops_old_results(self, _):
        from unittest.mock import Mock

        first, second = Mock(), Mock(worker=False)
        first.check.side_effect = OSError("worker requested restart")
        second.check.return_value = []
        second.proc.poll.return_value = None
        with patch("tenon_runtime.lean.Server", side_effect=[first, second]) as servers:
            data = self.api.check(self.root, self.file, self.head)
            self.assertTrue(data["ok"])
            self.assertEqual(data["cold_reason"], "worker_reopened")
            self.assertEqual(data["backend"], "workspace")
            first.close.assert_called_once_with(force=True)
            self.assertTrue(self.api.check(self.root, self.file, self.head)["reused"])
            self.assertEqual(servers.call_count, 2)

    @patch("tenon_runtime.lean._file_worker", return_value=True)
    def test_no_retry_on_interruption(self, _):
        for failure in (TimeoutError("timeout"), InterruptedError("stop")):
            with patch("tenon_runtime.lean.Server") as servers:
                servers.return_value.check.side_effect = failure
                with self.assertRaises(LeanError):
                    self.api.check(self.root, self.file, self.head)
                servers.assert_called_once()
                servers.return_value.close.assert_called_once_with(force=True)
                self.assertFalse(self.api._servers)

    @unittest.skipUnless(shutil.which("lake") and sys.version_info >= (3, 11), "Lean 4.35 and tomllib")
    def test_real_goals_diagnostics_and_definition_separation(self):
        subprocess.run(["lake", "env", "lean", "--version"], cwd=self.root,
                       capture_output=True, timeout=20, check=True)
        self.assertTrue(_file_worker(self.root))
        live = self.api.goals(self.root, self.file, self.head, 3, 1)
        self.assertIn("⊢ x = x", live["goals"][0])
        self.assertEqual(live["backend"], "file")
        line = "  let 𝒳 := x; exact unknownName"
        bad = self.api.check(self.root, self.file, self.head + line)
        failure = next(x for x in bad["diagnostics"] if "unknownName" in x["message"])
        self.assertEqual((failure["line"], failure["column"]), (3, line.index("unknownName") + 1))
        self.assertEqual(bad["version"], 2)
        definition = self.api.definition(self.root, "Nat.add_assoc")
        self.assertEqual(definition["matches"][0]["library"], "lean")
        self.assertFalse(self.api._servers[self.root, True]["server"].worker)
        good = self.api.check(self.root, self.file, self.head + "  rfl")
        self.assertTrue(good["ok"])
        if host_resources.ENABLED:
            self.assertFalse(good["reused"])
            self.assertEqual(good["release_reason"], "host")
            self.assertEqual((good["version"], good["backend"]), (1, "file"))
            self.assertEqual(len(self.api._servers), 1)
        else:
            self.assertTrue(good["reused"])
            self.assertEqual((good["version"], good["backend"]), (3, "file"))
        processes = [x["server"].proc for x in self.api._servers.values()]
        self.api.close()
        self.assertTrue(all(p.poll() is not None for p in processes))
