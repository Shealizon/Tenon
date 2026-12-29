"""Check Windows cache selection without Lake or network access."""

from hashlib import sha256
from pathlib import Path, PureWindowsPath
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon.portable import extended_path
from tenon_runtime import packages, presets
from tenon_runtime.protocol import DEFAULT_TOOLCHAIN, MATHLIB_REVISION, mathlib_cache_path
from tenon_runtime.state import RunError


class MathlibWindowsPaths(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.cache = self.home / "cache" / "mathlib"
        self.legacy = self.cache / sha256(DEFAULT_TOOLCHAIN.encode()).hexdigest() / "main"
        self.compact = self.cache / DEFAULT_TOOLCHAIN.split(":")[1] / "main"

    def test_compact_staging_fits_an_actual_deep_cache_entry(self):
        # leantar on Windows reported OS error 3 for this entry at 287
        # characters. Check the temporary extraction path, not just the final one.
        home = PureWindowsPath("C:/Users/Researcher/.local/state/tenon")
        filename = (
            ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/"
            "ContinuousFunctionalCalculus/Rpow/IntegralRepresentation.olean.private.hash"
        )
        with patch.object(sys, "platform", "win32"):
            root = mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN)
            self.assertEqual(root, self.compact)
            stage = home / root.parent.relative_to(self.home) / "tmpabcdefgh/main"
            self.assertLess(len(str(stage / filename)), 260)
            self.assertNotEqual(root, mathlib_cache_path(self.home, "leanprover/lean4:v4.2.0"))
            for chain in ("custom", "other/lean4:v4.35.0", "leanprover/lean4:v4.35.0/../external"):
                self.assertEqual(
                    mathlib_cache_path(self.home, chain),
                    self.cache / sha256(chain.encode()).hexdigest() / "main",
                )
        with patch.object(sys, "platform", "darwin"):
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.legacy)

    def test_keep_previous_layout_until_a_successful_install(self):
        with patch.object(sys, "platform", "win32"):
            self.legacy.mkdir(parents=True)
            self.compact.parent.mkdir(parents=True)
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.legacy)
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN, install=True), self.compact)
            self.legacy.rmdir()
            old_pin = self.legacy.parent / MATHLIB_REVISION / "main"
            old_pin.mkdir(parents=True)
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.legacy)
            self.compact.mkdir()
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.compact)
            self.assertTrue(old_pin.is_dir())

    def test_copy_a_deep_module_and_prune_untracked_artifacts_in_staging(self):
        module = "Mathlib/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/IntegralRepresentation"
        artifact = Path(".lake/build/lib/lean") / (module + ".olean.private.hash")
        source = self.home / "source"
        target = self.home / ("nested-" + "x" * 96) / ".lake-export-abcdefgh/packages/mathlib"
        self.assertGreater(len(str(target / artifact)), 260)
        origin = Path(extended_path(source / artifact))
        origin.parent.mkdir(parents=True)
        origin.write_bytes(b"expected")
        origin.with_name("Other.olean").write_bytes(b"not a tracked module")
        try:
            with patch.object(packages, "git", return_value=module + ".lean\0") as git:
                packages.copy_artifacts(source, target)
            git.assert_called_once_with(target, "ls-files", "-z", "*.lean")
            copied = Path(extended_path(target / artifact))
            self.assertEqual(copied.read_bytes(), b"expected")
            self.assertFalse(copied.with_name("Other.olean").exists())
        finally:
            for root in (target, source):
                if Path(extended_path(root)).exists():
                    shutil.rmtree(extended_path(root))

    def test_failed_install_keeps_previous_checkout_and_removes_temporary_folder(self):
        self.legacy.mkdir(parents=True)
        marker = self.legacy / "keep"
        marker.write_bytes(b"old")

        def fail(folder, *args, **kwargs):
            self.assertEqual(folder.parent.parent, self.compact.parent)
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.legacy)
            raise RunError("fixture")

        with patch.object(sys, "platform", "win32"), patch.object(presets, "_lake", fail):
            with self.assertRaisesRegex(RunError, "fixture"):
                presets.dispatch(self.home, {"action": "install_mathlib"})
            self.assertEqual(mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN), self.legacy)
        self.assertEqual(marker.read_bytes(), b"old")
        self.assertFalse(self.compact.exists())
        self.assertFalse(list(self.compact.parent.glob("tmp*")))
