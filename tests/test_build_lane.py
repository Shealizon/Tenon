"""No supervisor or proof execution. Coordinate disposable compiler fixtures."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from pathlib import Path
import shutil
import tempfile
import threading
import unittest
from unittest.mock import patch

from tenon_runtime import builds
from tenon_runtime.declarations import ProofError, StaleCandidate
from tenon_runtime.parallel import ToolQueue
from tenon_runtime.proof import ProofProject


class Compiler(ProofProject):
    _locked = staticmethod(nullcontext)

    def __init__(self, root, callback):
        super().__init__(root, "plan.json", "a")
        self.workspaces = ["w"]
        self.targets["a"] = dict(workspace="w", header="import Foo", build=["Foo"])
        self.callback = callback

    def _definition_inputs(self, goal):
        return {}

    def _snapshot(self, dest):
        shutil.copytree(self.root, dest)
        copy = Compiler(dest, self.callback)
        copy._built.update(self._built)
        return copy

    def _run(self, *args, cwd):
        assert args == ("lake", "build", "+Foo")
        self.callback(cwd)
        output = cwd / ".lake/build/lib/lean"
        output.mkdir(parents=True, exist_ok=True)
        (output / "Foo.trace").write_text('{"depHash":"fresh"}')
        (output / "Foo.olean").write_bytes((cwd / "Foo.lean").read_bytes())


class BuildLane(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve() / "source"
        self.folder = self.root / "w"
        self.folder.mkdir(parents=True)
        (self.folder / "lake-manifest.json").write_text("{}")
        (self.folder / "Foo.lean").write_text("v1")
        self.artifact = self.folder / ".lake/build/lib/lean/Foo.olean"
        self.enter, self.release = threading.Event(), threading.Event()
        self.calls = []

        def compiler(cwd):
            self.calls.append(cwd)
            self.assertNotEqual(cwd, self.folder)
            self.enter.set()
            self.assertTrue(self.release.wait(4))

        self.project = Compiler(self.root, compiler)
        self.queue = ToolQueue(2)
        self.pool = ThreadPoolExecutor(max_workers=3)
        self.addCleanup(self.pool.shutdown, wait=True)
        self.addCleanup(self.release.set)
        guard = patch("tenon_runtime.proof._memory_pressure", return_value=(1, None))
        guard.start()
        self.addCleanup(guard.stop)

    def request(self):
        with self.project.preparing(self.queue, [{"goal": "a"}]):
            return self.project.build("a")

    def start(self):
        f = self.pool.submit(self.request)
        self.assertTrue(self.enter.wait(2))
        self.assertIsNone(self.queue.writer)
        self.assertEqual(self.queue.lean_snapshot()["active"], 1)
        self.assertFalse(self.artifact.exists())
        return f

    def test_join_without_occupying_writer_or_an_extra_slot(self):
        first = self.start()
        second = self.pool.submit(self.request)
        with self.queue.read():
            self.assertFalse(self.artifact.exists())
        with self.queue.commit():
            self.assertEqual(self.queue.lean_snapshot()["active"], 1)
            self.assertTrue(self.project._preparation.get() is None)
            (self.folder / ".tenon").mkdir()
            (self.folder / ".tenon/operations.jsonl").write_text("independent operation")
        self.release.set()
        r = first.result(3)
        self.assertEqual((r["build_mode"], r["discarded"]), ("private", 0))
        self.assertIn("writer_wait_ms", r["timing"])
        self.assertIsNone(second.result(3))
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(self.artifact.read_text(), "v1")
        self.assertEqual(self.queue.lean_snapshot()["active"], 0)
        self.assertFalse(list(self.root.parent.glob(".prepare-*")))

    def test_source_change_requires_new_generation(self):
        f = self.start()
        with self.queue.commit():
            (self.folder / "Foo.lean").write_text("v2")
        self.release.set()
        self.assertEqual(f.result(3)["discarded"], 1)
        self.assertEqual(len(self.calls), 2)
        self.assertEqual(self.artifact.read_text(), "v2")

    def test_changed_target_does_not_get_old_output(self):
        f = self.start()
        with self.queue.commit():
            self.project.targets["a"]["build"].append("Other")
        self.release.set()
        with self.assertRaises(StaleCandidate):
            f.result(3)
        self.assertFalse(self.project._built or self.artifact.exists())
        self.assertIsNone(self.queue.writer)

    def test_cancellation_releases_writer_and_discards(self):
        f = self.start()
        self.project.cancel = lambda: True
        self.release.set()
        with self.assertRaises(ProofError):
            f.result(3)
        self.assertFalse(self.project._built or self.artifact.exists())
        self.assertEqual(self.queue.lean_snapshot()["active"], 0)
        self.assertIsNone(self.queue.writer)

    def test_no_exchange_or_unpinned_dependency_is_serial(self):
        self.project.callback = self.calls.append
        with patch.object(builds, "supported", return_value=False):
            self.assertEqual(self.request()["build_mode"], "locked")
        self.project._built.clear()
        (self.folder / "lake-manifest.json").unlink()
        self.assertEqual(self.request()["build_mode"], "locked")
        self.assertEqual(self.calls, [self.folder, self.folder])

    def test_failed_compiler_and_twice_stale_leave_no_output(self):
        self.project.callback = lambda _: (_ for _ in ()).throw(ProofError("compile failed"))
        with self.assertRaises(ProofError):
            self.request()
        self.assertIsNone(self.queue.writer)

        def change(_):
            p = self.folder / "Foo.lean"
            p.write_text(p.read_text() + "+")

        self.project.callback = change
        with self.assertRaises(StaleCandidate):
            self.request()
        self.assertFalse(self.project._built or self.artifact.exists())
        self.assertEqual(self.queue.lean_snapshot()["active"], 0)
        self.assertFalse(list(self.root.parent.glob(".prepare-*")))
