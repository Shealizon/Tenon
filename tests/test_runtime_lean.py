"""The editor operates only on disposable Lake projects, without Tenon state."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import patch

from tenon import host_resources
from tenon.hot import Server
from tenon_runtime.lean import LeanError, LeanInputsChanged, LeanTools, _env


def project(root):
    root.mkdir()
    (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
    (root / "lakefile.toml").write_text('name = "Tiny"\n[[lean_lib]]\nname = "Tiny"\n')
    (root / "Tiny.lean").write_text("namespace Tiny\ndef square (n : Nat) := n*n\nend Tiny\n")
    return root


class LeanTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.root = project(self.home / "题目 1")
        self.tools = LeanTools(timeout=25)
        self.addCleanup(self.tools.close)
        self.file = "Tiny/New.lean"
        self.head = "import Init\ntheorem demo (n : Nat) : n = n := by\n"

    def test_undelivered_draft_goals_unicode_and_reuse(self):
        # No registered workspace, file, or even parent folder is needed.
        goal = self.tools.goals(self.root, self.file, self.head, 3, 1)
        self.assertEqual(goal["version"], 1)
        self.assertFalse(goal["reused"])
        self.assertEqual(goal["cold_reason"], "first_open")
        self.assertIn("⊢ n = n", goal["goals"][0])
        again = self.tools.check(self.root, self.file, self.head)
        self.assertEqual(again["version"], 1)
        self.assertTrue(again["reused"])
        self.assertNotIn("cold_reason", again)
        error_line = "  let 𝒳 := n; exact unknownName"
        err = self.tools.check(self.root, self.file, self.head + error_line)
        self.assertFalse(err["ok"])
        self.assertTrue(self.tools.keep_failed)
        self.assertEqual(err["version"], 2)
        d = next(d for d in err["diagnostics"] if "unknownName" in d["message"])
        self.assertEqual((d["line"], d["column"]), (3, error_line.index("unknownName") + 1))
        self.assertEqual(d["end_column"], len(error_line) + 1)
        solved_line = "  let 𝒳 := n; rfl"
        text = self.head + solved_line
        solved = self.tools.goals(self.root, self.file, text, 3, len(solved_line) + 1)
        self.assertTrue(solved["ok"], solved)
        self.assertFalse(self.tools.keep_failed)
        self.assertEqual(solved["goals"], [])
        self.assertEqual(solved["version"], 3)
        self.assertIsNone(self.tools.goals(self.root, self.file, text, 1, 1)["goals"])
        self.assertFalse((self.root / self.file).exists())
        self.assertFalse((self.root / ".tenon").exists())

    def test_type_lookup_uses_bound_imports_and_respects_editor_capacity(self):
        subprocess.run(
            ["lake", "build", "Tiny"], cwd=self.root, env=_env(), capture_output=True, check=True, timeout=35
        )
        text = "import Tiny\nexample : Tiny.square 2 = 4 := by rfl"
        self.assertTrue(self.tools.check(self.root, self.file, text)["ok"])
        info = self.tools.definition(self.root, "Tiny.square", header="import Tiny\n" + self.head)
        self.assertIn("Tiny.square (n : Nat) : Nat", info["type"])
        self.assertEqual(info["matches"][0]["file"], "Tiny.lean")
        self.assertEqual(info["matches"][0]["line"], 2)
        again = self.tools.check(self.root, self.file, text)
        self.assertTrue(again["ok"])
        if host_resources.ENABLED:
            # One active host permit cannot keep two separate LSP processes.
            self.assertEqual((again["reused"], again["release_reason"]), (False, "host"))
            self.assertEqual(len(self.tools._servers), 1)
        else:
            self.assertTrue(again["reused"])
        builtin = self.tools.definition(self.root, "Nat.add_assoc")
        self.assertIn("Nat.add_assoc", builtin["type"])
        loc = builtin["matches"][0]
        self.assertEqual(loc["library"], "lean")
        source = self.tools.read(
            self.root, loc["file"], start=loc["line"], end=loc["line"], library=loc["library"]
        )
        self.assertIn("add_assoc", source["text"])
        not_imported = self.tools.definition(self.root, "Tiny.square")
        self.assertFalse(not_imported["ok"])
        self.assertEqual(not_imported["matches"][0]["file"], "Tiny.lean")
        self.assertFalse((self.root / "TenonTypeLookup.lean").exists())

    def test_unchanged_text_reopens_after_changed_input_and_between_rounds(self):
        text = self.head + "  rfl"
        for root in [self.root, project(self.home / "题目 2")]:
            self.assertFalse(self.tools.check(root, self.file, text)["reused"])
        if host_resources.ENABLED:
            restarted = self.tools.check(self.root, self.file, text)
            self.assertEqual((restarted["reused"], restarted["release_reason"]), (False, "host"))
        (self.root / "Other.lean").write_text("def z : Nat := 0")
        self.assertEqual(self.tools.check(self.root, self.file, text)["cold_reason"], "inputs_changed")
        self.tools.close()
        self.tools.close()
        self.assertEqual(self.tools.check(self.root, self.file, text)["cold_reason"], "released")

    @patch("tenon_runtime.lean.Server")
    def test_queue_hint_and_cold_reasons(self, factory):
        server = factory.return_value
        server.version = 1
        server.proc.poll.return_value = None
        point = dict(line=0, character=0)
        error = dict(severity=1, message="unsolved goals", range=dict(start=point, end=point))
        server.check.return_value = [error]
        server.at.return_value = []
        args = (self.root, self.file, self.head)
        self.assertEqual(self.tools.check(*args)["cold_reason"], "first_open")
        self.assertTrue(self.tools.keep_failed)
        self.assertNotIn("cold_reason", self.tools.check(*args))
        self.assertTrue(self.tools.keep_failed)
        server.check.assert_called_once()
        self.assertFalse(self.tools.definition(self.root, "Nat", library="lean")["ok"])
        self.assertFalse(self.tools.keep_failed)
        if host_resources.ENABLED:
            self.assertEqual(self.tools.check(*args)["release_reason"], "host")
        server.proc.poll.return_value = 1
        self.assertEqual(self.tools.check(*args)["cold_reason"], "server_exited")
        server.proc.poll.return_value = None
        moved = self.tools.check(self.root, "Tiny/Other.lean", self.head)
        self.assertEqual(moved["cold_reason"], "path_changed")
        self.assertTrue(self.tools.keep_failed)
        self.tools.close()
        self.assertFalse(self.tools.keep_failed)
        self.assertEqual(self.tools.check(*args)["cold_reason"], "released")
        server.check.side_effect = [[dict(message="Imports are out of date and must be rebuilt")], []]
        result = self.tools.check(self.root, self.file, self.head + "  rfl")
        self.assertEqual(result["cold_reason"], "imports_rebuilt")
        self.assertFalse(result["reused"])
        self.assertFalse(self.tools.keep_failed)

    @patch("tenon_runtime.lean.Server")
    def test_unscoped_query_rejects_restored_mtime_between_and_during_reads(self, factory):
        server = factory.return_value
        server.version = 1
        server.proc.poll.return_value = None
        server.check.return_value = []
        dep = self.root / "Indirect.lean"
        dep.write_bytes(b"def item : Nat := 1\n")
        (self.root / "Tiny.lean").write_text("import Indirect -- extra context\n")
        args = (self.root, self.file, "import Tiny\nexample : True := by trivial\n")

        def edit(*_args, **_kwargs):
            old = dep.stat()
            data = dep.read_bytes()
            dep.write_bytes(data.replace(b"Nat", b"Int") if b"Nat" in data else data.replace(b"Int", b"Nat"))
            os.utime(dep, ns=(old.st_atime_ns, old.st_mtime_ns))
            new = dep.stat()
            self.assertEqual((old.st_ino, old.st_size, old.st_mtime_ns), (new.st_ino, new.st_size, new.st_mtime_ns))
            return []

        self.assertFalse(self.tools.check(*args)["reused"])
        self.assertTrue(self.tools.check(*args)["reused"])
        edit()
        self.assertEqual(self.tools.check(*args)["cold_reason"], "inputs_changed")
        server.check.side_effect = edit
        with self.assertRaises(LeanInputsChanged):
            self.tools.check(self.root, self.file, args[2] + "-- next draft\n")
        server.close.assert_called_with(force=True)
        self.assertFalse(self.tools._servers)

    @patch("tenon_runtime.lean.Server")
    def test_revision_guard_discards_stale_failure_hint(self, factory):
        server = factory.return_value
        server.version = 1
        server.proc.poll.return_value = None
        point = dict(line=0, character=0)
        server.check.return_value = [dict(severity=1, message="unsolved", range=dict(start=point, end=point))]
        args = (self.root, self.file, self.head)
        self.tools.check(*args, revision=("old", lambda: "old"))
        self.assertTrue(self.tools.keep_failed)
        with self.assertRaisesRegex(LeanError, "sources changed"):
            self.tools.check(*args, revision=("old", lambda: "new"))
        self.assertFalse(self.tools._servers)
        self.assertFalse(self.tools.keep_failed)
        server.close.assert_called_once_with(force=True)
        self.assertEqual(
            self.tools.check(*args, revision=("new", lambda: "new"))["cold_reason"], "query_failed"
        )

    def test_path_scoped_read_search_and_files(self):
        other = project(self.root / "other")
        (self.root / "alias").symlink_to(other, target_is_directory=True)
        (self.root / "hidden.lean").symlink_to(other / "Tiny.lean")
        os.link(other / "Tiny.lean", self.root / "linked.lean")
        (self.root / ".state").mkdir()
        (self.root / ".state/old.lean").write_text("previous round")
        (self.root / "B.lean").write_text("a literal + [not regex]\n" * 202)
        files = self.tools.files(self.root)
        self.assertEqual(files["files"], ["B.lean", "Tiny.lean"])
        self.assertFalse(files["truncated"])
        self.assertTrue(self.tools.files(self.root, limit=1)["truncated"])
        found = self.tools.search(self.root, "+ [not", limit=1)
        self.assertTrue(found["truncated"])
        (hit,) = found["matches"]
        self.assertEqual((hit["line"], hit["library"]), (1, "project"))
        read = self.tools.read(self.root, hit["file"], library=hit["library"])
        self.assertTrue(read["truncated"])
        self.assertEqual((read["start"], read["end"]), (1, 180))
        self.assertEqual(read["text"].splitlines()[0], hit["text"])
        self.assertEqual(len(self.tools.search(self.root, "n*n")["matches"]), 1)
        for key in [
            "../x.lean",
            "other/Tiny.lean",
            ".state/old.lean",
            "alias/Tiny.lean",
            "hidden.lean",
            "linked.lean",
            "lakefile.toml",
            str(self.root / "Tiny.lean"),
        ]:
            with self.subTest(file=key), self.assertRaises(LeanError):
                self.tools.read(self.root, key)
            with self.subTest(file=key), self.assertRaises(LeanError):
                self.tools.check(self.root, key, self.head)

    def test_explicit_libraries_and_no_unpinned_external_alias(self):
        pkg = self.root / ".lake/packages/mathlib"
        pkg.parent.mkdir(parents=True)
        pkg.symlink_to(self.home, target_is_directory=True)
        with self.assertRaises(LeanError):
            self.tools.search(self.root, "secret", library="mathlib")
        pkg.unlink()
        (pkg / "Mathlib").mkdir(parents=True)
        (pkg / "Mathlib/Test.lean").write_text("theorem sample : True := by trivial")
        self.assertEqual(self.tools.files(self.root, library="mathlib")["files"], ["Mathlib/Test.lean"])
        self.assertFalse(self.tools.search(self.root, "sample")["matches"])
        (loc,) = self.tools.search(self.root, "sample", library="mathlib")["matches"]
        self.assertEqual(loc["library"], "mathlib")
        self.assertIn("sample", self.tools.read(self.root, loc["file"], library="mathlib")["text"])

    def test_reject_commands_identifiers_positions_and_inherited_paths(self):
        for text in (
            "#eval IO.println 1",
            self.head + "  run_tac pure ()",
            self.head + "sorry",
            "def newValue := 0",
            self.head + "  rfl\nexample : True := by trivial",
        ):
            with self.assertRaises(LeanError):
                self.tools.check(self.root, self.file, text)
        for name in ("x\n#eval 1", "Nat.add_assoc; Nat.add_comm", "x/Other"):
            with self.assertRaises(LeanError):
                self.tools.definition(self.root, name)
        with self.assertRaises(LeanError):
            self.tools.definition(self.root, "Nat", header="import Init\n#eval 0")
        for line, col in ((0, 1), (1, 0), (3, 2), (4, 1), (True, 1)):
            with self.assertRaises(LeanError):
                self.tools.goals(self.root, self.file, self.head, line, col)
        with patch.dict(os.environ, LEAN_PATH="outside", TENON_ACTOR="parent", CODEX_THREAD_ID="old"):
            self.assertFalse(set(_env()) & {"TENON_ACTOR", "LEAN_PATH", "CODEX_THREAD_ID"})

    def test_cancellation_and_timeout(self):
        stopped = Event()
        stopped.set()
        for client in (LeanTools(timeout=0.001), LeanTools(cancel=stopped)):
            self.addCleanup(client.close)
            with self.assertRaises(LeanError):
                client.check(self.root, self.file, self.head)
            self.assertFalse(client._servers)

    def test_inflight_cancel_reaps_lake_and_discards_document(self):
        stop = Event()
        client = LeanTools(timeout=25, cancel=stop)
        self.addCleanup(client.close)
        send = Server.send
        processes = []

        def interrupt(server, **payload):
            send(server, **payload)
            if payload.get("method") == "textDocument/waitForDiagnostics":
                processes.append(server.proc)
                stop.set()

        with patch.object(Server, "send", interrupt), self.assertRaisesRegex(LeanError, "取消"):
            client.check(self.root, self.file, self.head)
        (process,) = processes
        self.assertIsNotNone(process.poll())
        stop.clear()
        result = client.check(self.root, self.file, self.head + "  rfl")
        self.assertTrue(result["ok"])
        self.assertFalse(result["reused"])
