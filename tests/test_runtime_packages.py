"""Private verifier snapshots share only the exact pinned Lake checkouts."""

import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime.packages import git
from tenon_runtime.proof import ProofError, ProofProject, attach_packages


class SnapshotPackagesTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="tenon packages ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.pkg = self.home / "cache/Dep"
        self.pkg.mkdir(parents=True)
        (self.pkg / "lakefile.toml").write_text('name = "Dep"\n')
        git(self.pkg, "init", "-q")
        git(self.pkg, "add", ".")
        self.commit()
        rev = git(self.pkg, "rev-parse", "HEAD")
        self.lock = json.dumps({"packages": [{"type": "git", "name": "Dep", "rev": rev}]})
        self.ws = self.home / "project/main"
        self.ws.mkdir(parents=True)
        (self.ws / "lake-manifest.json").write_text(self.lock)
        self.local = self.ws / ".lake/packages/Dep"
        self.p = ProofProject(self.ws.parent, "plan.json", "root")
        self.p.workspaces = ["main"]
        self.p._save()

    def commit(self):
        git(
            self.pkg,
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.org",
            "commit",
            "-qam",
            "fixture",
        )

    def test_mounted_case_and_build_products(self):
        attach_packages(self.ws, self.pkg.parent, {self.ws})
        self.assertTrue(self.local.is_symlink())
        copy = self.p._snapshot(self.home / "snapshot")
        self.assertEqual((copy.root / "main/.lake/packages/Dep").readlink(), self.pkg)
        before = copy._inputs()
        output = self.pkg / ".lake/build/lib/lean/Dep.olean"
        output.parent.mkdir(parents=True)
        output.write_bytes(b"build output")
        self.assertEqual(self.p._inputs(), before)
        (self.pkg / "New.lean").touch()
        with self.assertRaisesRegex(ProofError, "未提交变更"):
            self.p._inputs()

    def test_regular_checkout_rechecks_dirty_or_moved_head(self):
        shutil.copytree(self.pkg, self.local)
        self.assertFalse(self.local.is_symlink())
        copy = self.p._snapshot(self.home / "snapshot")
        self.assertEqual(copy._inputs(), self.p._inputs())
        (self.local / "lakefile.toml").write_text('name = "changed"\n')
        with self.assertRaisesRegex(ProofError, "未提交变更"):
            self.p._inputs()
        self.pkg = self.local
        self.commit()
        with self.assertRaisesRegex(ProofError, "revision mismatch"):
            self.p._inputs()

    def test_retarget_is_stale_even_at_same_commit_and_link_chain_is_refused(self):
        attach_packages(self.ws, self.pkg.parent, {self.ws})
        before = self.p._snapshot(self.home / "snapshot")._inputs()
        replacement = self.home / "other/Dep"
        shutil.copytree(self.pkg, replacement)
        self.local.unlink()
        self.local.symlink_to(replacement)
        self.assertNotEqual(before, self.p._inputs())
        replacement.rename(self.home / "old")
        replacement.symlink_to(self.pkg)
        with self.assertRaisesRegex(ProofError, "invalid dependency link"):
            self.p._inputs()
        with self.assertRaisesRegex(ProofError, "symbolic link"):
            attach_packages(self.ws, replacement.parent, {self.ws})

    def test_shared_dependency_checked_once_per_read(self):
        other = self.ws.parent / "other"
        other.mkdir()
        (other / "lake-manifest.json").write_text(self.lock)
        for workspace in (self.ws, other):
            attach_packages(workspace, self.pkg.parent, {self.ws, other})
        self.p.workspaces.append("other")
        with patch("tenon_runtime.proof.git", wraps=git) as calls:
            self.p._inputs()
            self.assertEqual(calls.call_count, 1)
