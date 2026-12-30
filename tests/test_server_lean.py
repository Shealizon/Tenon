"""Offline server regressions with synthetic input. No project, Lean or model client."""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon import hot
from tenon_runtime import proof, protocol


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


# A worker with a new session creates a child in yet another session.
# In the cancellation case neither child responds to SIGTERM.
_FAKE = """
import os, pathlib, signal, subprocess, sys, time
signal.signal(signal.SIGTERM, signal.SIG_IGN)
level=int(sys.argv[1])
if level:
    subprocess.Popen([sys.executable,'-IB',__file__,str(level-1),sys.argv[2]],start_new_session=True)
pathlib.Path(str(level)+'.pid').write_text(str(os.getpid()))
if level == 2 and sys.argv[2] == 'exit':
    while not pathlib.Path('0.pid').exists():
        time.sleep(.01)
    sys.exit(0)
time.sleep(15)
"""


@unittest.skipUnless(sys.platform == "linux", "Linux subreaper")
class WorkerCleanup(unittest.TestCase):
    def test_drain(self):
        for mode in ("timeout", "exit"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp).resolve()
                f = root / "mock.py"
                f.write_text(_FAKE)
                sibling = subprocess.Popen([sys.executable, "-IB", "-c", "import time; time.sleep(15)"])
                editor = hot.Server(root / "none.lean", 2)
                try:
                    with patch.object(hot, "COMMAND", [sys.executable, "-IB", str(f), "2", mode]):
                        with self.assertRaises((OSError, TimeoutError)):
                            editor.start(root, stderr=subprocess.DEVNULL)
                    self.assertEqual(len(list(root.glob("*.pid"))), 3)
                    editor.close(force=True)
                    self.assertIsNone(sibling.poll())
                    for pidfile in root.glob("*.pid"):
                        with self.assertRaises(ProcessLookupError):
                            os.kill(int(pidfile.read_text()), 0)
                finally:
                    editor.close(force=True)
                    sibling.terminate()
                    sibling.wait(timeout=3)


if __name__ == "__main__":
    unittest.main()

