"""Exercise the Windows copy policy without a remote, Lean, or a large cache."""

import json
import os
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import packages


class PackageSteps(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve() / "中文"
        self.src = src = root / "Sample"
        self.out = root / "output"
        src.mkdir(parents=True)
        packages.git(src, "init", "-q")
        (src / ".gitignore").write_text(".lake/\n")
        (src / "M").mkdir()
        (src / "M/A.lean").write_text("import Init\n")
        packages.git(src, "add", ".")
        packages.git(src, "-c", "user.name=test", "-c", "user.email=test@example.org", "commit", "-qm", "v")
        self.rev = packages.git(src, "rev-parse", "HEAD")
        self.folder = Path(".lake/build/lib/lean/M")
        self.build = build = src / self.folder
        build.mkdir(parents=True)
        for name in ["A.olean", "A.olean.private.hash", "X.olean", "A.c", "A.olean.tmp"]:
            (build / name).write_bytes(name.encode())
        policy = patch.object(packages, "_FILTER_FIRST", True)
        policy.start()
        self.addCleanup(policy.stop)

    def export(self, revision=None):
        metrics = {}
        packages.export_packages(self.root, self.out,
                                 {"Sample": (revision or self.rev, "https://example.invalid/secret")},
                                 metrics=metrics)
        return metrics

    def test_independent_checkout_and_filter_before_copy(self):
        with patch.object(shutil, "copy2", wraps=shutil.copy2) as copy:
            metrics = self.export()
        self.assertEqual(copy.call_count, 2)
        row, = metrics["package_steps"]
        self.assertEqual((row["copied"], row["skipped"]), (2, 3))
        self.assertFalse(any(x in json.dumps(metrics) for x in ("secret", "Sample", str(self.root))))
        for key in ("source_check_ns", "checkout_ns", "write_ns", "filter_ns", "target_check_ns"):
            self.assertGreaterEqual(row[key], 0)
        out = self.out / "Sample"
        self.assertEqual(packages.git(out, "rev-parse", "HEAD"), self.rev)
        self.assertFalse((out / ".git/objects/info/alternates").exists())
        dest = out / self.folder
        self.assertEqual({f.name for f in dest.iterdir()}, {"A.olean", "A.olean.private.hash"})
        for file in dest.iterdir():
            self.assertEqual(file.read_bytes(), (self.build / file.name).read_bytes())
            self.assertFalse(file.samefile(self.build / file.name))
        (dest / "A.olean").write_bytes(b"project")
        (self.build / "A.olean.private.hash").write_bytes(b"source")
        self.assertEqual((self.build / "A.olean").read_bytes(), b"A.olean")
        self.assertEqual((dest / "A.olean.private.hash").read_bytes(), b"A.olean.private.hash")

    def test_wrong_revision_dirty_and_partial_copy_never_publish(self):
        with self.assertRaises(ValueError):
            self.export("0"*40)
        self.assertFalse(self.out.exists())
        with patch.object(shutil, "copy2", side_effect=OSError("copy interrupted")):
            with self.assertRaises(OSError):
                self.export()
        self.assertFalse(self.out.exists())
        (self.src / "M/A.lean").write_bytes(b"changed")
        with self.assertRaises(ValueError):
            self.export()
        self.assertFalse(self.out.exists())

    def test_link_in_artifact_tree_rejected_without_following(self):
        external = self.root / "outside"
        external.mkdir()
        link = self.build / "Nested"
        if os.name == "nt":
            import subprocess
            subprocess.run(["cmd", "/d", "/c", "mklink", "/J", str(link), str(external)], check=True)
            self.addCleanup(os.rmdir, link)
        else:
            link.symlink_to(external, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "链接"):
            self.export()
        self.assertFalse(self.out.exists())
        self.assertFalse(list(external.iterdir()))

    def test_multiple_pins_are_checked_before_one_atomic_publish(self):
        for name in ("other", "third"):
            shutil.copytree(self.src, self.root / name)
        pins = {name: (self.rev, "https://example.invalid/repo") for name in ("Sample", "other", "third")}
        with self.assertRaisesRegex(ValueError, "大小写"):
            packages.export_packages(self.root, self.out, dict(pins, sample=pins["Sample"]))
        dirty = self.root / "third/untracked"
        dirty.write_text("pending")
        with self.assertRaisesRegex(ValueError, "未提交"):
            packages.export_packages(self.root, self.out, pins)
        self.assertFalse(self.out.exists())
        dirty.unlink()
        measurements = {}
        packages.export_packages(self.root, self.out, pins, metrics=measurements)
        self.assertEqual(measurements["package_workers"], 2)
        self.assertEqual(measurements["checked_packages"], 3)
        self.assertEqual([r["index"] for r in measurements["package_steps"]], [1, 2, 3])
        self.assertGreater(measurements["package_wall_ns"], 0)
        for name in pins:
            packages.check_package(self.out / name, self.rev)
            self.assertFalse((self.out / name / self.folder / "A.olean").samefile(self.build / "A.olean"))

    def test_wrong_pin_and_staged_dirty_and_untracked_are_detected_in_one_read(self):
        with patch.object(packages, "git", wraps=packages.git) as cmd:
            packages.check_package(self.src,self.rev)
            self.assertEqual(cmd.call_count,1)
        (self.src / "new file").write_text("new")
        for staged in False, True:
            if staged:
                packages.git(self.src, "add", ".")
            with self.assertRaisesRegex(ValueError,"未提交"):
                packages.check_package(self.src,self.rev)
