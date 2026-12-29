"""Real in-memory editor checks on a common Lake workspace with a local package."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from threading import Barrier
from time import monotonic
import unittest
from unittest.mock import patch

from tenon.hot import Server
from tenon_runtime.lean import LeanError, LeanInputsChanged, LeanTools, _env
from tenon_runtime.parallel import ToolQueue
from tenon_runtime.proof import ProofProject
from tenon_runtime.session import DraftChanged, Session
from tenon_runtime.state import Journal


class SharedLeanTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        base = Path(folder.name).resolve()
        self.root, self.lib = base / "Main", base / "Common"
        for p in (self.root, self.lib):
            p.mkdir()
            (p / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            config = f'name = "{p.name}"\n[[lean_lib]]\nname = "{p.name}"\n'
            if p == self.root:
                config += '[[require]]\nname = "Common"\npath = "../Common"\n'
            (p / "lakefile.toml").write_text(config)
        (self.lib / "Common.lean").write_text("def Common.unitValue : Nat := 1\n")
        self.clients = [LeanTools(timeout=30) for _ in range(2)]
        for client in self.clients:
            self.addCleanup(client.close)

    def lake(self, *args):
        subprocess.run(
            ["lake", *args], cwd=self.root, env=_env(), capture_output=True, check=True, timeout=30
        )

    def test_shared_imports_and_independent_documents(self):
        self.lake("build", "+Common")
        compiled = self.lib / ".lake/build/lib/lean/Common.olean"
        before = compiled.stat().st_mtime_ns
        check, barrier, spans = Server.check, Barrier(2), []

        def observe(server, text, *, build_mode):
            self.assertEqual(build_mode, "never")
            barrier.wait(timeout=20)
            start = monotonic()
            result = check(server, text, build_mode=build_mode)
            spans.append((start, monotonic()))
            return result

        def run(i):
            # Identical URI demonstrates that the two in-memory versions cannot leak.
            return self.clients[i].check(
                self.root,
                "Main/Preview.lean",
                "import Common\nexample : Common.unitValue = 1 := by " + ("rfl", "exact unknownProof")[i],
            )

        with patch.object(Server, "check", observe), ThreadPoolExecutor(2) as pool:
            good, bad = pool.map(run, [0, 1])
        self.assertTrue(good["ok"], good)
        self.assertFalse(bad["ok"])
        self.assertIn("unknownProof", str(bad["diagnostics"]))
        self.assertLess(max(a for a, _ in spans), min(b for _, b in spans))
        self.assertEqual(compiled.stat().st_mtime_ns, before)
        self.assertTrue(run(0)["reused"])
        self.assertTrue(run(1)["reused"])
        self.assertFalse((self.root / "Main/Preview.lean").exists())

    def test_missing_import_only_builds_in_serialized_retry(self):
        self.lake("env", "lean", "--version")
        check, barrier, builds = Server.check, Barrier(2), []

        def observe(server, text, *, build_mode):
            start = monotonic()
            result = check(server, text, build_mode=build_mode)
            if build_mode == "never":
                barrier.wait(timeout=20)  # both opened before Common was compiled
            else:
                self.assertEqual(build_mode, "once")
                builds.append((start, monotonic()))
            return result

        def run(i):
            return self.clients[i].check(
                self.root, f"Main/Check{i}.lean", "import Common\nexample : Common.unitValue = 1 := by rfl"
            )

        with patch.object(Server, "check", observe), ThreadPoolExecutor(2) as pool:
            for result in pool.map(run, [0, 1]):
                self.assertTrue(result["ok"], result)
        self.assertEqual(len(builds), 2)
        self.assertLessEqual(builds[0][1], builds[1][0])
        self.assertTrue((self.lib / ".lake/build/lib/lean/Common.olean").is_file())

    def test_combined_preview_only_allows_registered_helpers(self):
        text = "import Init\ndef Main.unitValue : Nat := 1\nexample : Main.unitValue = 1 := by rfl"
        args = (self.root, "Main/Example.lean", text)
        client = self.clients[0]
        with self.assertRaises(LeanError):
            client.check(*args)
        with self.assertRaises(LeanError):
            client.check(*args, modules=[{"decl": "Main.unrelated"}])
        modules = [{"decl": "Main.unitValue"}]
        # The local package creates a non-empty manifest. Do not adopt those new
        # inputs during a check that started without a manifest.
        self.assertFalse((self.root / "lake-manifest.json").exists())
        with self.assertRaises(LeanInputsChanged):
            client.check(*args, modules=modules)
        manifest = json.loads((self.root / "lake-manifest.json").read_text())
        self.assertTrue(manifest["packages"])
        self.assertTrue(client.check(*args, modules=modules)["ok"])
        self.assertTrue(client.goals(*args, 3, 1, modules=modules)["reused"])
        self.assertFalse((self.root / "Main").exists())

    def worker(self):
        self.lake("env", "lean", "--version")
        plan = self.root.parent / "plan.json"
        plan.write_text(
            json.dumps(dict(root="unit", validation="lean", goals={"unit": dict(statement="one")}))
        )
        db = Journal.new(self.root.parent / "state")
        project = ProofProject.prepare(plan, db.project, workspaces=["Main"])
        db.init(project, plan, dict(max_agents=3, lean_timeout=30))
        with Session._internal(db, project, "director") as director:
            director.call(
                "proof.declare",
                task="unit",
                workspace="Main",
                file="Main/Test.lean",
                decl="Main.test",
                header="import Common\ntheorem Main.test : 1 = 1 := by",
            )
            job = director.call("task.assign", task="unit", agent="worker-1", instruction="test")
        worker = Session._internal(db, project, "worker-1", job)
        worker._queue = ToolQueue()
        return worker

    def test_publication_refreshes_the_preview_but_never_replays_an_edit(self):
        with self.worker() as worker:
            project, queue = worker._project, worker._queue
            old = project.base("unit")

            def publish(*args, **kwargs):
                with queue.commit(), (project.root / "Main/lakefile.toml").open("a") as f:
                    f.write("\n# changed while checking\n")
                raise LeanInputsChanged("stale")

            with patch.object(
                worker._lean,
                "goals",
                side_effect=[LeanInputsChanged("stale"), dict(goals=["goal"], ok=False)],
            ) as goals:
                self.assertEqual(worker.call("lean.goals")["goals"], ["goal"])
                self.assertEqual(goals.call_count, 2)
            with patch.object(worker._lean, "check", side_effect=publish) as check:
                with self.assertRaises(DraftChanged):
                    worker.call("proof.edit", revision=0, proof="rfl", check=True)
                check.assert_called_once()
            draft = worker.call("proof.read")
            self.assertEqual((draft["revision"], draft["proof"], draft["stale"]), (1, "rfl", True))
            self.assertIsNone(worker.call("lean.diagnostics")["result"])
            self.assertNotEqual(old, draft["base"])

            def check_once(*args, **kwargs):
                if kwargs["revision"][0] == draft["base"]:
                    publish()
                return dict(ok=True, diagnostics=[])

            with patch.object(worker._lean, "check", side_effect=check_once) as check:
                fresh = worker.call("lean.check", proof="skip")
            self.assertEqual(check.call_count, 2)
            self.assertEqual(fresh["base"], project.base("unit"))
            self.assertNotEqual(fresh["base"], draft["base"])
            self.assertIsNone(worker.call("lean.diagnostics")["result"])
            self.assertEqual(queue.active, 0)

    def test_runtime_keeps_heat_for_unrelated_edits_but_refreshes_local_imports(self):
        with self.worker() as worker:
            db = worker.db

            def lookup():
                return worker.call("lean.types", names=["Common.unitValue"])

            self.assertTrue(lookup()["ok"])
            (db.project / "Main/Other.lean").write_text("def other : Nat := 0\n")
            self.assertTrue(lookup()["reused"])
            with patch.object(worker._lean, "types", side_effect=LeanInputsChanged("stale")) as probe:
                with self.assertRaises(LeanInputsChanged):
                    lookup()
                self.assertEqual(probe.call_count, 2)
            worker.call("definition.create", decl="Main.unit", signature=": Nat", body="Common.unitValue")
            worker.call("proof.edit", proof="exact (rfl : Main.unit = 1)")
            self.assertTrue(worker.call("lean.check")["ok"])
            (db.project / "Main/Peer.lean").write_text("def peer : Nat := 42\n")
            self.assertTrue(worker.call("lean.check")["reused"])
            (db.project / "Common/Common.lean").write_text("def Common.unitValue : Nat := 2\n")
            self.assertFalse(lookup()["reused"])
            changed = worker.call("lean.check")
            self.assertFalse(changed["reused"])
            self.assertFalse(changed["ok"])
            self.assertFalse((db.project / "Main/Main/Test.lean").exists())
