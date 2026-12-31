"""Synthetic sources and cache files only. No Tenon run, external packages or Lean."""
from contextlib import nullcontext
import json
import os
from pathlib import Path
import shutil
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import builds, proof, protocol
from tenon_runtime.declarations import ProofError, StaleCandidate


def artifact(folder, name, content="output"):
    path = folder / ".lake/build/lib/lean" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.with_suffix(".trace").write_text('{"depHash":"inputs"}')
    path.with_suffix(".olean").write_text(content)


class Cache:
    workspaces = ["w"]
    cancel = None
    _locked = staticmethod(nullcontext)
    warm_committed = proof.ProofProject.warm_committed
    _inputs = proof.ProofProject._inputs
    commands = None

    def __init__(self, root):
        self.root = root
        self._built = set()
        self.commands = []

    def _workspace(self, _):
        return self.root

    def _child_environment(self):
        return {"PATH": "", "LEAN_SYSROOT": "sysroot"}

    def _snapshot(self, dest):
        shutil.copytree(self.root, dest)
        copy = Cache(dest)
        copy.commands = self.commands
        return copy

    def _run(self, *args, cwd, offline=False):
        assert cwd == self.root and offline
        self.commands.append(args)
        for mod in args[2:]:
            artifact(cwd, mod[1:])


class BuildGeneration(unittest.TestCase):
    def setUp(self):
        base = tempfile.TemporaryDirectory()
        self.addCleanup(base.cleanup)
        self.path = Path(base.name).resolve()
        self.root = self.path / "source"
        self.root.mkdir()
        (self.root / ".tenon").mkdir()
        (self.root / ".tenon/nodes.json").write_text("[]")
        (self.root / "lake-manifest.json").write_text("{}")
        (self.root / "lean-toolchain").write_text("tool")
        (self.root / "lakefile.toml").write_text("options")
        (self.root / "A.lean").write_text("A")
        self.cache = Cache(self.root)
        self.artifact = self.root / ".lake/build/lib/lean/A.olean"
        self.copy = self.path / "copy"

    def capture(self):
        g = builds.Generation(self.cache, "w", self.copy)
        g.build(lambda copy: artifact(copy.root, "A", "new"), required=["A"])
        return g

    def test_preheating_does_not_publish_across_path_roots(self):
        (self.root / "lake-manifest.json").write_text('{"packages":[{"type":"path","dir":"../local"}]}')
        with patch.object(builds, "cold_modules", side_effect=AssertionError):
            self.cache.warm_committed(None, None, None)
        self.assertEqual(self.cache.commands, [])
        self.assertFalse(self.artifact.exists())

    def test_five_additions_only_build_cold_once(self):
        nodes = []
        def add(name, kind="theorem", status="fully_verified"):
            nodes.append(SimpleNamespace(lean_file=name+".lean", status=status, kind=kind))
        add("A")
        add("Z", status="blocked")
        add("X", kind="blueprint")
        queue = SimpleNamespace(lean=lambda **kw: nullcontext())
        events = []
        with patch.object(builds.Store, "load", return_value=(None, nodes)):
            for name in "BCDEF":
                self.cache.warm_committed(queue, lambda k, **kw: events.append((k,kw)), lambda: None)
                add(name)
                (self.root / (name+".lean")).write_text(name)
                artifact(self.root, name)
                self.assertEqual(self.artifact.read_text(), "output")
        self.assertEqual(self.cache.commands, [("lake", "build", "+A")])
        self.assertEqual([k for k, _ in events], ["baseline_started", "baseline_ready"])
        self.assertEqual(events[1][1]["changed_oleans"], 1)
        self.assertEqual((self.root / ".tenon/nodes.json").read_text(), "[]")

    def test_full_tree_replaced(self):
        artifact(self.root, "A", "old")
        if not builds.supported(self.root):
            self.assertFalse(builds.supported(self.root))
            return
        artifact(self.root, "B")
        g = self.capture()
        g.publish(self.cache)
        self.assertEqual(self.artifact.read_text(), "new")
        self.assertEqual(self.artifact.with_name("B.olean").read_text(), "output")
        self.assertEqual((g.src / "lib/lean/A.olean").read_text(), "old")

    def test_input_drift_discards(self):
        for name in ["lean-toolchain", "A.lean", "lakefile.toml", "lake-manifest.json", "lakefile.lean"]:
            with self.subTest(name=name):
                file = self.root / name
                original = file.read_bytes() if file.exists() else b""
                g = self.capture()
                file.write_bytes(b'{ "packages": [] }')
                with self.assertRaises(StaleCandidate):
                    g.publish(self.cache)
                self.assertFalse(self.artifact.exists())
                file.write_bytes(original)
                shutil.rmtree(self.copy)

    def test_environment_changed(self):
        g = self.capture()
        self.cache._child_environment = lambda: {"PATH": "", "LEAN_SYSROOT": "new"}
        with self.assertRaises(StaleCandidate):
            g.publish(self.cache)

    def test_independent_new_output_kept(self):
        g = self.capture()
        artifact(self.root, "A", "live")
        with self.assertRaises(StaleCandidate):
            g.publish(self.cache)
        self.assertEqual(self.artifact.read_text(), "live")

    def test_tampered_output_discarded(self):
        g = self.capture()
        f = g.src / "lib/lean/A.olean"
        s = f.stat()
        t = f.with_suffix(".temp")
        t.write_text("bad")
        os.utime(t, ns=(s.st_atime_ns, s.st_mtime_ns))
        t.replace(f)
        with self.assertRaises(StaleCandidate):
            g.publish(self.cache)
        self.assertFalse(self.artifact.exists())

    def test_interrupted_build_unpublishable(self):
        g = builds.Generation(self.cache, "w", self.copy)
        def fail(copy):
            artifact(copy.root, "A")
            raise ProofError("stop")
        with self.assertRaises(ProofError):
            g.build(fail)
        with self.assertRaises(StaleCandidate):
            g.publish(self.cache)
        self.assertFalse(self.artifact.exists())

    def test_cancel_after_build(self):
        g = self.capture()
        self.cache.cancel = lambda: True
        with self.assertRaisesRegex(ProofError, "取消"):
            g.publish(self.cache)
        self.assertFalse(self.artifact.exists())

    def test_missing_olean(self):
        g = builds.Generation(self.cache, "w", self.copy)
        with self.assertRaises(ProofError):
            g.build(lambda copy: None, required=["A"])
        self.assertIsNone(g.output)

    def test_artifact_link_rejected(self):
        if os.name == "nt":
            return
        g = self.capture()
        (g.src / "link").symlink_to(self.root / "A.lean")
        with self.assertRaises(ProofError):
            g.publish(self.cache)

    def test_ambiguous_seeds_are_never_trusted(self):
        self.assertFalse(proof._same_seed_lock(b'{"x":1,"x":1}', b'{"x":1,"x":1}'))
class SeedSelection(unittest.TestCase):
    def test_restore(self):
        manifest = dict(name="Fixture", version="1", packages=[
            dict(name="mathlib", type="git", rev="a" * 40, url="https://example.invalid/sample"),
            dict(name="dep", type="git", rev="b" * 40, url="https://example.invalid/dep"),
        ])
        pretty = json.dumps(manifest, indent=2).encode()
        short = json.dumps(manifest, separators=(",", ":")).encode()
        for raw, config, tool, expected in [
            (pretty, b"C", b"T", True), (short, b"C", b"T", True),
            (pretty.replace(b"\n", b"\r\n"), b"C", b"T", True),
            (short.replace(b"a" * 40, b"b" * 40), b"C", b"T", False),
            (short.replace(b"/dep", b"/other"), b"C", b"T", False),
            (short, b"X", b"T", False), (short, b"C", b"Y", False),
            (json.dumps(dict(manifest, packages=manifest["packages"][::-1])).encode(), b"C", b"T", False),
            (json.dumps(dict(manifest, packages=manifest["packages"][:1])).encode(), b"C", b"T", False),
        ]:
            with self.subTest(expected=expected), tempfile.TemporaryDirectory() as tmp:
                base = Path(tmp).resolve()
                target, seed = base / "a", base / "b"
                for folder, lock, cfg, version in [(target, raw, config, tool), (seed, pretty, b"C", b"T")]:
                    folder.mkdir()
                    (folder / "lake-manifest.json").write_bytes(lock)
                    (folder / "lakefile.toml").write_bytes(cfg)
                    (folder / "lean-toolchain").write_bytes(version)
                verified = []

                def verify(folder, checked):
                    verified.append(folder)
                    yield "fixture", "fixture"

                client = SimpleNamespace(workspaces=["main"], _workspace=lambda _: target, _run=lambda *a, **kw: None)
                with (patch.object(protocol, "mathlib_environment", return_value=seed),
                      patch.object(proof, "copy_pinned_packages") as copy,
                      patch.object(proof, "_package_inputs", verify)):
                    proof.ProofProject.restore_packages(client, base)
                    self.assertEqual(copy.call_count, int(expected))
                    self.assertEqual(verified, [target])
                    self.assertEqual((target / "lake-manifest.json").read_bytes(), raw)

    def test_lock_tokens(self):
        for a, b in [(b'{"k":0,"k":1}', b'{"k":0, "k":1}'), (b'{"x":1 2}', b'{"x":12}'),
                     (b'{"m":NaN}', b'{"m": NaN}'), (b'{"t":true}', b'{"t":1}'),
                     (b'{"s":"a\\" b"}', b'{"s":"a\\"b"}'), (b'{"s":"a b"}', b'{"s":"ab"}')]:
            self.assertFalse(proof._same_seed_lock(a, b))
