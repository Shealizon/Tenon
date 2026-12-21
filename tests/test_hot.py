import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock

from cases.prepare import TOOLCHAIN
from tenon.__main__ import metrics
from tenon.hot import Server
from tenon.models import Node, Workspace
from tenon.store import Store


class SessionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve() / "Hot test"
        self.root.mkdir()
        (self.root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (self.root / "lakefile.toml").write_text('name = "Trial"\n')
        self.source = "theorem demo : ∀ n : Nat, n + 0 = n := by intro n; rfl\n"
        (self.root / "Trial.lean").write_text(self.source)
        self.store = Store(self.root)
        self.store.init(
            Workspace("trial", "testing", ".", "goal"), [Node("goal", "theorem", "demo", None, [], "demo")]
        )

    def run_hot(self, lines, file="Trial.lean", *args):
        return subprocess.run(
            [sys.executable, "-m", "tenon", "hot", self.root, file, *args],
            input=lines,
            capture_output=True,
            text=True,
            timeout=35,
        )

    def test_real_session_changes_unicode_error_warning_and_recovery(self):
        bad = self.source.replace("n + 0", "n + 1")
        drafts = [bad, "theorem test : True := by sorry\n", "#check Nat\n"]
        lines = "\n" + "".join(json.dumps({"text": d}) + "\n" for d in drafts) + "{}\nq\n"
        run = self.run_hot(lines, "Trial.lean", "-n", "goal", "-m", "live edit")
        self.assertEqual(run.returncode, 0, run.stderr + run.stdout)
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        self.assertEqual([r["version"] for r in rows], [1, 2, 3, 4, 5])
        self.assertEqual([r["status"] for r in rows], [0, 1, 0, 0, 0])
        self.assertIn("error:", rows[1]["messages"][0])
        self.assertIn("warning:", rows[2]["messages"][0])
        self.assertIn("Nat", rows[3]["messages"][0])
        self.assertEqual(rows[4]["messages"], [])
        self.assertEqual((self.root / "Trial.lean").read_text(), self.source)
        ops = self.store.records("operations", 1)
        self.assertEqual([r["action_kind"] for r in ops], ["lsp_open"] + ["lsp_change"] * 4)
        self.assertTrue(all(r["node_id"] == "goal" and r["intent"] == "live edit" for r in ops))
        self.assertEqual(self.store.read_blob(ops[1]["stdin_hash"]).decode(), bad)
        self.assertEqual(metrics(ops)["lean_checks"]["lsp_change"]["failures"], 1)
        self.assertEqual(self.store.records("verifications"), [])

    def test_draft_without_writing_file_returns_error_on_last_version(self):
        run = self.run_hot('{"text":"example : False := by trivial"}\n', "Scratch.lean")
        self.assertEqual(run.returncode, 1, run.stderr + run.stdout)
        self.assertFalse((self.root / "Scratch.lean").exists())
        self.assertEqual(json.loads(run.stdout)["status"], 1)

    def test_reject_invalid_path_and_commands(self):
        for data, file in [
            ("\n", "../File.lean"),
            ("\n", "Trial.txt"),
            ('{"text":3}', "Trial.lean"),
            ('{"body":""}', "Trial.lean"),
        ]:
            self.assertEqual(self.run_hot(data, file).returncode, 2)
        self.assertEqual(len(self.store.records("operations")), 1)

    def test_changed_local_import_requires_a_fresh_session(self):
        cmd = [
            sys.executable,
            "-m",
            "tenon",
            "hot",
            self.root,
            "Trial.lean",
            "--timeout",
            "10",
            "-n",
            "unknown",
        ]
        with subprocess.Popen(
            cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
        ) as process:
            process.stdin.write("\n")
            process.stdin.flush()
            first = json.loads(process.stdout.readline())
            (self.root / "Other.lean").write_text("def y := 1\n")
            result, err = process.communicate("\n", timeout=12)
        self.assertIn("未登记节点", err)
        self.assertEqual(first["status"], 0)
        self.assertEqual(process.returncode, 2)
        self.assertIn("构建依赖", json.loads(result)["messages"][0])
        self.assertEqual(self.store.records("operations")[-1]["outcome"], "failed")

    def test_change_during_diagnostics_invalidates_the_same_request(self):
        # Make the edit inside Lean so the race is reproducible without sleeps.
        upstream = self.root / "Other.lean"
        upstream.write_text("def y := 1")
        path = json.dumps(str(upstream), ensure_ascii=False)
        draft = f'#eval IO.FS.writeFile {path} "def y := 2"\n'
        run = self.run_hot(json.dumps({"text": draft}) + "\n")
        self.assertEqual(upstream.read_text(), "def y := 2", run.stderr + run.stdout)
        self.assertEqual(run.returncode, 2, run.stderr + run.stdout)
        row = json.loads(run.stdout)
        self.assertEqual((row["version"], row["status"]), (1, 2))
        self.assertIn("构建依赖", row["messages"][0])
        self.assertEqual(self.store.records("verifications"), [])


class ProtocolTests(unittest.TestCase):
    def setUp(self):
        self.server = Server(Path.cwd() / "Trial.lean", 1)
        self.server.send = Mock()

    def publish(self, version, diagnostics, uri=None):
        params = dict(uri=uri or self.server.uri, version=version, diagnostics=diagnostics)
        self.server.inbox.put(dict(method="textDocument/publishDiagnostics", params=params))

    def test_only_final_publication_for_current_uri_and_version(self):
        self.publish(1, [{"severity": 1}])
        self.publish(1, [])
        self.publish(1, [{"severity": 1}], "file:///other.lean")
        self.publish(0, [{"severity": 1}])
        self.server.inbox.put(dict(id=1, result={}))
        self.assertEqual(self.server.check(""), [])
        self.publish(1, [])
        self.server.inbox.put(dict(id=2, result={}))
        with self.assertRaisesRegex(OSError, "当前文档版本"):
            self.server.check("broken")

    def test_protocol_error_timeout_and_disconnect_never_pass(self):
        self.publish(1, [])
        self.server.inbox.put(dict(id=1, error=dict(code=1, message="crash")))
        with self.assertRaisesRegex(OSError, "crash"):
            self.server.check("x")
        self.server.inbox.put(EOFError("closed"))
        with self.assertRaisesRegex(OSError, "closed"):
            self.server.check("y")
        self.server.timeout = 0.01
        with self.assertRaises(TimeoutError):
            self.server.check("z")
