"""An imported delivery may read its receiver's pinned libraries, never run Lake."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import axiom_paths as paths
from tenon_runtime import protocol
from tenon_runtime.state import RunError


class PortableAxioms(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(paths._paths.cache_clear)
        self.addCleanup(paths._checkpoint.cache_clear)
        self.home = Path(tmp.name).resolve()
        self.root = self.home / "copy"
        self.root.mkdir()
        self.spec = protocol.DEFAULT_TOOLCHAIN
        self.preset = protocol.mathlib_cache_path(self.home, self.spec)
        self.preset.mkdir(parents=True)
        self.math = dict(name="mathlib", type="git", rev=protocol.MATHLIB_REVISION, url=protocol.MATHLIB_URL)
        self.base = dict(name="base", type="git", rev="2" * 40, url="https://example.invalid/base")
        self.pkgs = [self.math, self.base]
        for root in (self.root, self.preset):
            (root / "lean-toolchain").write_text(self.spec)
            (root / "lakefile.toml").write_text(
                '[[require]]\nname = "mathlib"\ngit = "{url}"\nrev = "{rev}"\n'.format(**self.math)
            )
        (self.root / "Main.lean").write_text("import Mathlib\n")
        (self.preset / "lake-manifest.json").write_text(json.dumps(dict(packages=self.pkgs)))
        self.packages = self.preset / ".lake/packages"
        for pkg in self.pkgs:
            checkout = self.packages / pkg["name"]
            (checkout / ".git").mkdir(parents=True)
            (checkout / ".git/HEAD").write_text(pkg["rev"])
        math = self.packages / "mathlib"
        (math / "Mathlib.lean").touch()
        (math / "lake-manifest.json").write_text(json.dumps(dict(packages=[self.base])))
        self.lib = math / ".lake/build/lib/lean"
        self.lib.mkdir(parents=True)
        self.obj = self.lib / "Mathlib.olean"
        self.obj.write_bytes(b"library")
        self.lock()

    def lock(self, packages=None, **fields):
        data = dict(packages=packages if packages is not None else self.pkgs, **fields)
        (self.root / "lake-manifest.json").write_text(json.dumps(data))
        self.snapshot = {p.name: paths.library._digest(p.read_bytes()) for p in self.root.iterdir()}

    def resolve(self):
        return paths._dependencies(self.root, copy_home=self.home, spec=self.spec, snapshot=self.snapshot)

    def test_only_a_matching_copy_uses_the_system_preset(self):
        with patch.object(paths.sandbox.subprocess, "Popen", side_effect=AssertionError):
            self.assertEqual(paths._dependencies(self.root), [])
            self.assertEqual(self.resolve(), [self.lib])
            self.assertFalse((self.root / ".lake").exists())
            self.lock([self.base])
            self.assertEqual(self.resolve(), [])
            self.lock([])
            self.assertEqual(self.resolve(), [])

    def test_refuse_changed_sources_pin_mismatches_and_unsupported_layouts(self):
        for file in ("lake-manifest.json", "lean-toolchain"):
            with self.subTest(file=file):
                path = self.root / file
                raw = path.read_bytes()
                path.write_bytes(raw + b" ")
                with self.assertRaises(RunError):
                    self.resolve()
                path.write_bytes(raw)
        for change in (dict(type="path"), dict(url="another"), dict(rev="3" * 40), dict(subDir="sub")):
            with self.subTest(change=change):
                self.lock([self.math, dict(self.base, **change)])
                with self.assertRaises(RunError):
                    self.resolve()
        for packages in ([self.math], self.pkgs + [self.math]):
            self.lock(packages)
            with self.assertRaises(RunError):
                self.resolve()
        for field in ("lakeDir", "packagesDir"):
            self.lock(**{field: "../other"})
            with self.assertRaises(RunError):
                self.resolve()

    def test_do_not_mix_partial_or_existing_local_packages(self):
        local = self.root / ".lake/packages/mathlib/.lake/build/lib/lean"
        local.mkdir(parents=True)
        with patch.object(paths.sandbox, "_dependencies", side_effect=AssertionError):
            with self.assertRaises(paths.sandbox._Unavailable):
                self.resolve()
            (local / "Mathlib.olean").write_bytes(b"local")
            self.assertEqual(self.resolve(), [local])

    def test_wrong_checkout_and_missing_preset_offer_recovery(self):
        self.obj.write_bytes(b"")
        with self.assertRaises(paths.sandbox._Unavailable) as empty:
            self.resolve()
        self.assertEqual(empty.exception.reason, "mathlib")
        self.obj.write_bytes(b"library")
        (self.packages / "base/.git/HEAD").write_text("4" * 40)
        with self.assertRaises(paths.sandbox._Unavailable) as wrong:
            self.resolve()
        self.assertEqual(wrong.exception.reason, "mathlib")
        self.obj.unlink()
        with self.assertRaises(paths.sandbox._Unavailable) as missing:
            self.resolve()
        self.assertEqual(missing.exception.reason, "mathlib")

    def test_missing_lock_never_loads_a_global_mathlib(self):
        self.lock([])
        task = paths._Trace(("copy",), True, self.home, "propext")
        with (
            patch.object(paths, "_manifest", return_value=self.snapshot),
            patch.object(paths.sandbox, "_check_version", side_effect=AssertionError),
        ):
            with self.assertRaisesRegex(paths.sandbox._Unavailable, "未锁定 Mathlib"):
                paths._read(self.root, [("Main", "goal", ["propext"])], self.home, self.spec, True, task)

    def test_never_follow_links(self):
        self.obj.unlink()
        try:
            self.obj.symlink_to(self.root / "Main.lean")
        except OSError as exc:
            self.skipTest(str(exc))
        with self.assertRaises(RunError):
            self.resolve()
        (self.root / ".lake").symlink_to(self.preset / ".lake", target_is_directory=True)
        with self.assertRaises(RunError):
            self.resolve()

    def test_compilation_and_probe_share_verified_roots_and_invalidate_on_changes(self):
        tool = self.home / "tool"
        (tool / "lib/lean").mkdir(parents=True)
        (tool / "bin").mkdir()
        (tool / "bin/lean").touch()
        entries = [dict(file="Main.lean", decl="goal", axioms=["propext"], content_hash="proof")]

        def read(rebuild):
            return paths.shortest(
                self.root, "rev", entries, "goal", "propext", rebuild=rebuild, copy_home=self.home
            )

        with (
            patch.object(paths, "_manifest", return_value=self.snapshot),
            patch.object(paths.sandbox, "_toolchain", return_value=tool),
            patch.object(paths.sandbox, "_check_version"),
            patch.object(paths.sandbox, "_compile") as compile,
            patch.object(
                paths.sandbox,
                "_isolated",
                return_value=(
                    '[[{"decl":"goal","module":"Main","via":"root"},'
                    '{"decl":"propext","module":"Init.Core","via":"proof"}]]'
                ),
            ) as probe,
        ):
            with self.assertRaises(paths.sandbox._Unavailable) as cold:
                read(None)
            self.assertEqual(cold.exception.reason, "cache")
            compile.assert_not_called()
            probe.assert_not_called()
            trace = read(True)
            self.assertEqual(trace[-1]["decl"], "propext")
            expected = [tool / "lib/lean", self.lib]
            self.assertEqual(compile.call_args.args[2], expected)
            self.assertEqual(probe.call_args.args[2][:-1], expected)
            self.assertEqual(read(None), trace)
            self.assertEqual(probe.call_count, 1)
            self.obj.write_bytes(b"replacement")
            with self.assertRaises(paths.sandbox._Unavailable):
                read(None)
            self.obj.unlink()
            with self.assertRaises(paths.sandbox._Unavailable) as missing:
                read(True)
            self.assertEqual(missing.exception.reason, "mathlib")
            self.assertEqual(compile.call_count, 1)
            self.assertFalse((self.root / ".lake").exists())
