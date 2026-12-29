"""Crash and damaged-file tests using a private project without Lean or Codex."""

import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon.models import Node, Workspace
from tenon.store import Store
from tenon_runtime.proof import (
    META,
    PENDING,
    ProofError,
    ProofProject,
    _proof_lock,
    recover_workspace_files,
    write,
)


class ProofRecoveryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = self.root = Path(temp.name).resolve()
        self.ws = root / "main"
        self.ws.mkdir()
        self.store = Store(self.ws)
        (self.ws / "lakefile.toml").write_bytes(b'name = "Main"\r\n')
        self.source = self.ws / "Main.lean"
        self.source.write_bytes(b"-- input\r\n")
        self.project = ProofProject(root, "plan.json", "a")
        self.project.plan.write_text(json.dumps(dict(root="a", goals={"a": {"statement": "A"}})))
        self.project.workspaces = ["main"]
        self.project._save()
        self.meta = root / META
        self.pending = root / PENDING

    def register(self):
        self.store.init(
            Workspace("main", "main", ".", "a"),
            [Node("a", "theorem", "A", None, [], "A", lean_file="Main.lean", lean_decl_name="Main.a")],
        )

    def interrupt(self):
        with self.project._transaction("main", self.source):
            marker = self.pending.read_bytes()
        self.pending.write_bytes(marker)
        self.project.plan.write_text("{}")
        self.source.write_bytes(b"uncommitted")
        return marker

    @unittest.skipUnless(os.name == "posix", "fork/exec lease inheritance")
    def test_transient_fork_lease_retries_before_recovery(self):
        self.interrupt()
        # dup shares the open file description, as it would between fork and exec.
        with _proof_lock(self.root) as fd:
            inherited = os.fdopen(os.dup(fd), "rb")

        def release(_):
            self.assertTrue(self.pending.exists())
            self.assertEqual(self.source.read_bytes(), b"uncommitted")
            inherited.close()

        with inherited, patch("tenon_runtime.proof.time.sleep", side_effect=release) as wait:
            ProofProject.open(self.root)
            wait.assert_called_once()
        self.assertEqual(self.source.read_bytes(), b"-- input\r\n")
        self.assertFalse(self.pending.exists())

    def test_active_lease_stays_exclusive_and_wait_is_bounded(self):
        with patch("tenon_runtime.proof.time.sleep") as wait, _proof_lock(self.root):
            wait.assert_not_called()
            with self.assertRaisesRegex(ProofError, "still active"), _proof_lock(self.root):
                self.fail("entered a second writer")
            self.assertLess(sum(call.args[0] for call in wait.call_args_list), 0.05)
            if os.name != "posix":
                wait.assert_not_called()

    def test_lock_io_error_is_not_retried(self):
        with patch("tenon_runtime.proof.lease_fd", side_effect=PermissionError) as acquire:
            with self.assertRaises(PermissionError), _proof_lock(self.root):
                self.fail("entered without a lease")
            acquire.assert_called_once()

    def test_missing_or_damaged_metadata_and_plan(self):
        old = self.meta.read_bytes()
        for damage in (None, b"incomplete"):
            with self.subTest(damage=damage):
                self.interrupt()
                self.project.plan.unlink()
                self.meta.unlink()
                if damage:
                    self.meta.write_bytes(damage)
                with self.assertRaisesRegex(ProofError, "pending"):
                    ProofProject.open(self.root, recover=False)
                self.assertFalse(self.project.plan.exists())
                reopened = ProofProject.open(self.root)
                self.assertEqual(self.meta.read_bytes(), old)
                self.assertEqual(json.loads(reopened.plan.read_text())["root"], "a")
                self.assertEqual(self.source.read_bytes(), b"-- input\r\n")
                self.assertFalse(self.pending.exists())

    def test_old_marker_is_supported_and_cannot_delete_unrelated_files(self):
        record = json.loads(self.interrupt())
        record.pop("sha256")
        record["files"].pop(META)
        valid = json.dumps(record)
        unrelated = self.root / "unrelated.lean"
        unrelated.write_text("keep")
        record["files"]["unrelated.lean"] = None
        self.pending.write_text(json.dumps(record))
        with self.assertRaises(ProofError):
            ProofProject.open(self.root)
        self.assertTrue(unrelated.exists())
        self.assertEqual(self.source.read_bytes(), b"uncommitted")
        self.pending.write_text(valid)
        ProofProject.open(self.root)
        self.assertEqual(self.source.read_bytes(), b"-- input\r\n")

    def test_bad_checksum_preserves_current_files(self):
        record = json.loads(self.interrupt())
        record["files"]["main/Main.lean"] = "changed"
        self.pending.write_text(json.dumps(record))
        with self.assertRaisesRegex(ProofError, "校验和"):
            ProofProject.open(self.root)
        self.assertTrue(self.pending.exists())
        self.assertEqual(self.source.read_bytes(), b"uncommitted")
        self.assertEqual(self.project.plan.read_text(), "{}")

    def test_truncated_log_never_zero_filled_or_partially_repaired(self):
        self.register()
        operations = self.store.state / "operations.jsonl"
        checks = self.store.state / "verifications.jsonl"
        checks.write_bytes(b'{"id":"old"}\n')
        marker = self.interrupt()
        original = operations.read_bytes()
        operations.write_bytes(original + b'{"unfinished"')
        checks.write_bytes(b'{"id"')
        for _ in range(2):
            with self.assertRaisesRegex(ProofError, "verifications.jsonl"):
                ProofProject.open(self.root)
            self.assertEqual(self.pending.read_bytes(), marker)
            self.assertEqual(checks.read_bytes(), b'{"id"')
            self.assertEqual(self.source.read_bytes(), b"uncommitted")
            self.assertEqual(operations.read_bytes(), original + b'{"unfinished"')
        checks.write_bytes(b'{"id":"old"}\n')
        ProofProject.open(self.root)
        self.assertEqual(operations.read_bytes(), original)
        self.assertFalse(self.pending.exists())

    def test_recovery_is_idempotent_after_partial_io_failure(self):
        self.register()
        marker = self.interrupt()

        def fail_last(path, text):
            if path == self.source:
                raise OSError("full disk")
            write(path, text)

        with patch("tenon_runtime.proof.write", side_effect=fail_last), self.assertRaises(OSError):
            ProofProject.open(self.root)
        self.assertEqual(self.pending.read_bytes(), marker)
        self.assertEqual(json.loads(self.project.plan.read_text())["root"], "a")
        self.assertEqual(self.source.read_bytes(), b"uncommitted")
        ProofProject.open(self.root)
        self.assertEqual(self.source.read_bytes(), b"-- input\r\n")
        self.assertFalse(self.pending.exists())

    def test_snapshot_repairs_only_absent_files_and_keeps_blobs_immutable(self):
        self.register()
        nodes = self.store.state / "nodes.json"
        expected = nodes.read_bytes()
        nodes.unlink()
        self.source.unlink()
        report = recover_workspace_files(self.project)
        self.assertEqual({r["path"] for r in report}, {"main/Main.lean", "main/.tenon/nodes.json"})
        self.assertFalse(any(r["fixed"] for r in report))
        self.assertFalse(nodes.exists() or self.source.exists())
        with self.project._locked(), self.assertRaises(ProofError):
            recover_workspace_files(self.project, apply=True)
        repaired = recover_workspace_files(self.project, apply=True)
        self.assertEqual(len(repaired), 2)
        self.assertTrue(all(r["fixed"] for r in repaired))
        self.assertEqual(nodes.read_bytes(), expected)
        self.assertEqual(self.source.read_bytes(), b"-- input\r\n")
        self.source.write_text("new")
        self.assertEqual(recover_workspace_files(self.project, apply=True), [])
        self.assertEqual(self.source.read_text(), "new")
        self.assertEqual(
            self.store.read_blob(self.store.operation(1)["snapshots"]["Main.lean"]), b"-- input\r\n"
        )

    def test_untrusted_or_outdated_snapshot_is_never_applied(self):
        self.register()
        self.source.unlink()
        config = self.ws / "lakefile.toml"
        original = config.read_bytes()
        config.write_bytes(b"changed")
        self.assertEqual(recover_workspace_files(self.project, apply=True), [])
        config.write_bytes(original)
        blob = self.store.state / "snapshots" / self.store.operation(1)["snapshots"]["Main.lean"]
        raw = blob.read_bytes()
        blob.write_bytes(raw + b"bad")
        self.assertEqual(recover_workspace_files(self.project, apply=True), [])
        blob.unlink()
        elsewhere = self.root / "copy"
        elsewhere.write_bytes(raw)
        blob.symlink_to(elsewhere)
        self.assertEqual(recover_workspace_files(self.project, apply=True), [])
        blob.unlink()
        blob.write_bytes(raw)
        self.store.log("remove", "source removed", "no longer used")
        self.assertEqual(recover_workspace_files(self.project, apply=True), [])
        self.assertFalse(self.source.exists())
