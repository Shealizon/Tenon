"""End-to-end Lean checks on temporary projects. No model connection."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon.kernel_gate import verify
from tenon.store import Store
from tenon_runtime.delivery_tools import axiom_audit, dispatch, _path
from tenon_runtime.monitor_data import snapshot
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import delivery_request
from tenon_runtime.report import save_review
from tenon_runtime.runtime import Supervisor
from tenon_runtime.session import Session
from tenon_runtime.state import Halt, Journal, RunError


class DeliveryToolsTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()

    def completed(self, request=""):
        db = Journal.new(self.home)
        source = db.path / "input"
        prepare("nat", source)
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                plan="plan.json",
                owner="llm",
                request=request,
                codex="disabled",
                max_agents=4,
                max_turns=8,
                timeout=3,
                lean_timeout=60,
                attempts=2,
                fixed=list(project.targets),
            ),
        )
        db.frontier(project.next())
        with Session._internal(db, project, "owner") as actor:
            actor.call("scope.assign", items=[], assumptions="given", instruction="deliver")
        (job,) = db.assign([dict(agent="prover:nat", goal="nat", workspace="main", instruction="test")])
        project.submit("nat", "rfl")
        db.job(job, "accepted")
        db.state("completed")
        save_review(db)
        self.assertIsNone(snapshot(self.home, db.id)["integrity"])
        return db

    def test_preset_import_without_local_node_is_rebuilt_from_pinned_closure(self):
        from tenon_runtime import axiom_paths as paths
        from tenon_runtime import monitor_library as library

        root = self.home
        files = {"Main": "Main.lean", "Imported": "Imported.lean", "Unrelated": "Unrelated.lean"}
        for name, src in {
            "Main": "import Imported",
            "Imported": "import Init",
            "Unrelated": "import Init",
        }.items():
            (root / files[name]).write_text(src)
        snapshot = {file: library._digest((root / file).read_bytes()) for file in files.values()}
        targets = [("Main", "goal", ["propext"])]
        pinned = paths._closure(root, snapshot, files, targets)
        with patch.object(paths.sandbox, "_compile") as compile:
            paths._rebuild(root, root, [], pinned, targets)
            self.assertEqual([c.args[3] for c in compile.call_args_list], ["Imported", "Main"])
            compile.reset_mock()
            large = {**pinned, **{f"Extra{n}": "import Init" for n in range(7)}}
            with self.assertRaises(paths.sandbox._Unavailable) as ctx:
                paths._rebuild(root, root, [], large, targets)
            self.assertEqual(ctx.exception.reason, "cache")
            with paths._rebuilding, self.assertRaises(paths.sandbox._Unavailable) as busy:
                paths._rebuild(root, root, [], large, targets, rebuild=True)
            self.assertEqual(busy.exception.reason, "busy")
            compile.assert_not_called()
            paths._rebuild(root, root, [], large, targets, rebuild=True)
            self.assertEqual([c.args[3] for c in compile.call_args_list], ["Imported", "Main"])
        (root / files["Imported"]).write_text("axiom bad : False")
        with self.assertRaises(RunError):
            paths._closure(root, snapshot, files, targets)

    def test_real_audit_and_stale_source(self):
        db = self.completed()
        result = dispatch(self.home, dict(id=db.id, action="axioms"))
        self.assertEqual((result["checked"], result["total"], result["flagged"]), (1, 1, 0))
        self.assertTrue(result["items"][0]["verified"])
        tool = PilotTools(self.home, db.id, [], "Check the axioms")
        self.assertEqual(tool.lookup(dict(kind="axioms"))["checked"], 1)
        home = PilotTools(self.home, "", [], "Find a verified add-zero theorem")
        op = dict(kind="inspect_project", run=db.id, section="axioms", key="", query="", start=0)
        self.assertEqual(home.lookup(op)["result"]["checked"], 1)
        self.assertEqual(home.lookup(dict(op, section="delivery"))["result"]["accepted"], True)
        self.assertEqual(home.lookup(dict(op, section="overview"))["result"]["ready"], [])
        lean = home.lookup(dict(op, section="lean", key="nat", query="rfl"))["result"]
        self.assertEqual((lean["line"], lean["lines"][0].strip()), (2, "rfl"))
        self.assertEqual(home.project_sources[0]["kind"], "lean")
        search = dict(kind="find_verified", run="", query="addzero")
        (candidate,) = home.lookup(search)["candidates"]
        self.assertEqual((candidate["key"], candidate["decl"]), ("nat", "Demo.addZero"))
        self.assertEqual(home.lookup(dict(op, section="activity"))["result"]["unresolved_leaf_count"], 0)
        source = next((db.project / "main").glob("**/*.lean"))
        source.write_text("-- changed")
        self.assertEqual(home.lookup(search)["candidates"], [])
        with self.assertRaises(RunError):
            home.lookup(op)
        with self.assertRaises(RunError):
            axiom_audit(self.home, db.id)

    def test_owner_failure_has_no_missing_receipt_window(self):
        db = self.completed()
        proofs = {key: g["proof_status"] for key, g in snapshot(self.home, db.id)["goals"].items()}
        self.assertTrue(proofs)
        (db.path / "delivery.json").unlink()
        supervisor = Supervisor(db)
        supervisor._open()
        with (
            db.lock(),
            patch.object(supervisor, "_cycle", side_effect=Halt("completed", "Verified")),
            patch.object(supervisor.agents, "turn", side_effect=RunError("invalid_request")),
        ):
            supervisor.run()
        # Between final acceptance and the later checkpoint + report export.
        data = snapshot(self.home, db.id)
        self.assertEqual(data["state"], "completed")
        self.assertIsNone(data["integrity"])
        self.assertTrue(data["delivery"]["accepted"])
        self.assertFalse(data["delivery"].get("note"))
        self.assertEqual({key: g["proof_status"] for key, g in data["goals"].items()}, proofs)
        self.assertEqual(len(db.rows("SELECT 1 FROM events WHERE kind='delivery_note_skipped'")), 1)

    def test_retry_never_resumes_or_reverifies(self):
        db = self.completed()
        data = snapshot(self.home, db.id)
        args = dict(id=db.id, action="note", fingerprint=data["delivery"]["fingerprint"])
        before = (db.project / "main/.tenon/verifications.jsonl").read_bytes()
        with (
            patch.object(Supervisor, "run", side_effect=AssertionError),
            patch("tenon_runtime.runtime.Agents.turn", side_effect=RunError("connection")),
        ):
            with self.assertRaises(RunError):
                dispatch(self.home, args)
        data = snapshot(self.home, db.id)
        self.assertIsNone(data["integrity"])
        self.assertTrue(data["delivery"]["accepted"])
        db.begin_turn("owner", "chat", limited=False)
        db.thread("owner", "original")
        db.end_turn("owner", 1, True)
        with patch("tenon_runtime.runtime.Codex") as client:

            def reply(*args, **kwargs):
                self.assertIsNone(kwargs["thread_id"])
                self.assertTrue(kwargs["isolated"])
                client.call_args.kwargs["on_event"]("thread_started", {"thread_id": "fresh"})
                return "fresh", dict(message="Accepted")

            client.return_value.turn.side_effect = reply
            client.return_value.cwd = db.path / "sessions/reporter"
            self.assertTrue(dispatch(self.home, args)["ok"])
            with self.assertRaises(RunError):
                dispatch(self.home, args)
            self.assertEqual(client.return_value.turn.call_count, 1)
        self.assertEqual(db.info()["config"]["charged_turns"], 1)
        self.assertEqual(next(a["thread_id"] for a in db.agents() if a["name"] == "owner"), "original")
        self.assertEqual(snapshot(self.home, db.id)["delivery"]["note"], "Accepted")
        self.assertEqual((db.project / "main/.tenon/verifications.jsonl").read_bytes(), before)

    def test_optional_explanation_can_be_completed_without_revisiting_proof(self):
        db = self.completed("请解释 n < a 时的情形")
        receipt = snapshot(self.home, db.id)["delivery"]
        db.event(
            "delivery_note",
            "owner",
            text="已通过",
            counts=receipt["counts"],
            fingerprint=receipt["fingerprint"],
        )
        save_review(db)
        self.assertEqual(snapshot(self.home, db.id)["delivery"]["missing_explanations"], ["n<a"])
        args = dict(id=db.id, action="note", fingerprint=receipt["fingerprint"])
        with (
            patch.object(Supervisor, "run", side_effect=AssertionError),
            patch("tenon_runtime.runtime.Agents.turn", return_value=dict(message="n < a 时同理")) as turn,
        ):
            self.assertTrue(dispatch(self.home, args)["ok"])
            with self.assertRaises(RunError):
                dispatch(self.home, args)
            self.assertEqual(turn.call_count, 1)
        current = snapshot(self.home, db.id)["delivery"]
        self.assertEqual(current["missing_explanations"], [])
        self.assertEqual(current["fingerprint"], receipt["fingerprint"])
        self.assertTrue(current["accepted"])

    def test_custom_and_sorry_in_blocked_project(self):
        db = self.completed()
        root = db.project / "main"
        store = Store(root)
        source = root / "Demo/Main.lean"
        for pre, proof, expected in [
            ("axiom auxiliary (n : Nat) : n + 0 = n", "exact auxiliary n", "auxiliary"),
            ("", "sorry", "sorryAx"),
        ]:
            source.write_text(
                f"import Init\n{pre}\ntheorem Demo.addZero (n : Nat) : n + 0 = n := by {proof}\n"
            )
            verify(store)
            db.state("blocked")
            save_review(db)
            audit = axiom_audit(self.home, db.id)
            self.assertEqual(audit["flagged"], 1)
            self.assertEqual(audit["items"][0]["paths"], [["Demo.addZero", expected]])
            self.assertFalse(audit["items"][0]["verified"])
            if sys.platform == "darwin":
                trace = axiom_audit(self.home, db.id, goal="nat", axiom=expected)
                self.assertEqual([r["decl"] for r in trace["path"]], ["Demo.addZero", expected])
                self.assertEqual(trace["path"][-1]["via"], "proof")

    @unittest.skipUnless(sys.platform == "darwin", "macOS read-only Lean probe")
    def test_kernel_paths_cached_by_checked_revision(self):
        db = self.completed()
        root = db.project / "main"
        source = root / "Demo/Main.lean"
        source.write_text(
            "import Init\n"
            "theorem Demo.helper (n : Nat) : n + 0 = n := Classical.choice ⟨rfl⟩\n"
            "theorem Demo.addZero (n : Nat) : n + 0 = n := Demo.helper n\n"
        )
        verify(Store(root), incremental=True)
        db.state("blocked")
        save_review(db)
        report = axiom_audit(self.home, db.id)
        self.assertEqual(report["flagged"], 0)
        self.assertTrue(report["path_progress"])
        status = dict(id=db.id, action="axiom-status", goal="nat", fingerprint=report["fingerprint"])
        with patch("tenon_runtime.axiom_paths.progress", return_value={"phase": "prepare"}) as watch:
            self.assertEqual(dispatch(self.home, status), {"progress": {"phase": "prepare"}})
            watch.assert_called_once_with((self.home, db.id, "nat", report["fingerprint"]))
            dispatch(self.home, {k: v for k, v in status.items() if k != "goal"})
            watch.assert_called_with((self.home, db.id, None, report["fingerprint"]))
        stop = dict(status, action="axiom-cancel", check="this-check")
        with patch("tenon_runtime.axiom_paths.cancel", return_value=True) as cancel:
            for invalid in (dict(fingerprint="old"), dict(check=""), dict(goal=None), dict(rebuild=True)):
                with self.assertRaises(RunError):
                    dispatch(self.home, dict(stop, **invalid))
            cancel.assert_not_called()
            self.assertTrue(dispatch(self.home, stop)["ok"])
            cancel.assert_called_once_with((self.home, db.id, "nat", report["fingerprint"]), "this-check")
            cancel.return_value = False
            with self.assertRaisesRegex(RunError, "已结束"):
                dispatch(self.home, stop)
        for invalid in (dict(fingerprint="old"), dict(rebuild=True), dict(goal=1)):
            with self.assertRaises(RunError):
                dispatch(self.home, dict(status, **invalid))
        self.assertEqual(report["items"][0]["standard"], ["Classical.choice"])
        args = dict(id=db.id, action="axioms", goal="nat", axiom="Classical.choice")
        with self.assertRaises(RunError):
            dispatch(self.home, dict(args, fingerprint="old"))
        with self.assertRaises(RunError):
            dispatch(self.home, dict(args, axiom="forged"))
        for kwargs in (
            dict(rebuild=True),
            dict(rebuild=True, fingerprint="old"),
            dict(rebuild=1, fingerprint=report["fingerprint"]),
        ):
            with self.assertRaises(RunError):
                dispatch(self.home, dict(args, **kwargs))
        tracked = [
            root / ".tenon/verifications.jsonl",
            root / ".tenon/nodes.json",
            root / ".tenon/operations.jsonl",
            db.path / "delivery.json",
        ]
        before = [file.read_bytes() for file in tracked]
        result = dispatch(self.home, dict(args, fingerprint=report["fingerprint"]))
        self.assertEqual([file.read_bytes() for file in tracked], before)
        self.assertEqual(
            [(step["decl"], step["via"], step["source"]) for step in result["path"]],
            [
                ("Demo.addZero", "root", "project"),
                ("Demo.helper", "proof", "project"),
                ("Classical.choice", "proof", "lean"),
            ],
        )
        tool = PilotTools(self.home, db.id, [], "Inspect these axioms")
        home = PilotTools(self.home, "", [], "Read the project delivery")
        with patch("tenon_runtime.preset_audit._isolated", side_effect=AssertionError):
            with patch.dict(os.environ, ELAN_HOME=str(self.home / "missing")):
                self.assertTrue(axiom_audit(self.home, db.id)["items"][0]["verified"])
                missing = dispatch(self.home, args)
                self.assertEqual(missing["unavailable"], "toolchain")
                self.assertEqual(
                    missing["version"], (root / "lean-toolchain").read_text().strip().split(":v")[1]
                )
                self.assertNotIn("path", missing)
            with patch.object(sys, "platform", "unsupported"):
                unsupported = dispatch(self.home, args)
                self.assertEqual(unsupported["unavailable"], "sandbox")
                self.assertNotIn("path", unsupported)
            direct = tool.lookup(dict(kind="axiom_path", goal="nat", axiom="Classical.choice"))
            self.assertFalse(result["reused"])
            self.assertEqual(direct, dict(result, reused=True))
            via_home = home.lookup(
                dict(
                    kind="inspect_project",
                    section="axiom_path",
                    run=db.id,
                    key="nat",
                    query="Classical.choice",
                    start=0,
                )
            )
            self.assertEqual(via_home["result"]["path"], result["path"])
            for file in (root / "lean-toolchain", root / ".tenon/nodes.json"):
                old = file.read_bytes()
                file.write_bytes(old + b"\n")
                with self.assertRaises(RunError):
                    dispatch(self.home, args)
                file.write_bytes(old)
            source.write_text("-- changed after trace")
            with self.assertRaises(RunError):
                dispatch(self.home, args)

    @unittest.skipUnless(sys.platform == "darwin", "macOS read-only Lean probe")
    def test_path_after_restart_without_project_oleans(self):
        db = self.completed()
        root = db.project / "main"
        (root / "Demo/Main.lean").write_text(
            "import Init\ntheorem Demo.addZero (n : Nat) : n + 0 = n := Classical.choice ⟨rfl⟩\n"
        )
        verify(Store(root), incremental=True)
        db.state("blocked")
        save_review(db)
        fp = axiom_audit(self.home, db.id)["fingerprint"]
        args = dict(id=db.id, action="axioms", goal="nat", axiom="Classical.choice", fingerprint=fp)
        shutil.rmtree(root / ".lake")
        miss = dispatch(self.home, args)
        self.assertEqual((miss["unavailable"], miss["module_count"]), ("cache", 1))
        first = dispatch(self.home, dict(args, rebuild=True))
        self.assertFalse(first["reused"])
        # No warm LRU. A release-only change must not spawn a Lean process.
        cold = subprocess.check_output(
            [
                sys.executable,
                "-B",
                "-c",
                "import json, sys\n"
                "from pathlib import Path\n"
                "from unittest.mock import patch\n"
                "from tenon_runtime.delivery_tools import dispatch\n"
                "with patch('tenon_runtime.version.__version__', '99.0.0'), "
                "patch('tenon_runtime.preset_audit._isolated', side_effect=AssertionError):\n"
                "    print(json.dumps(dispatch(Path(sys.argv[1]), json.loads(sys.argv[2]))))",
                str(self.home),
                json.dumps(args),
            ],
            cwd=Path(__file__).resolve().parents[1],
        )
        self.assertEqual(json.loads(cold), dict(first, reused=True))
        self.assertFalse((root / ".lake").exists())
        with patch("tenon_runtime.axiom_paths._PROBE", "updated"):
            stale = dispatch(self.home, args)
            self.assertEqual((stale["unavailable"], stale["cache_reason"]), ("cache", "probe"))
        (record,) = (self.home / "cache/axiom-paths").glob("*.json")
        record.write_bytes(record.read_bytes().replace(b"Demo.addZero", b"Demo.modified"))
        self.assertEqual(dispatch(self.home, args)["cache_reason"], "damaged")
        record.unlink()
        self.assertEqual(dispatch(self.home, args)["unavailable"], "cache")

    def test_bounded_prompt_and_paths(self):
        prompt, _ = delivery_request(
            dict(
                items=[
                    dict(
                        goal="g",
                        status="proved",
                        statement="x" * 300,
                        evidence=dict(
                            file="long" * 999,
                            decl="Main.g",
                            calls=["first_step"],
                            mathlib_refs=["Nat.succ_lt_succ"],
                            dependencies=[dict(node="indirect_child")],
                        ),
                    )
                ]
                * 500,
                counts={"proved": 500},
                all_proved=True,
                all_answered=True,
                validation="lean",
            )
        )
        self.assertLess(len(prompt), 42000)
        self.assertNotIn("longlong", prompt)
        self.assertIn("first_step", prompt)
        self.assertIn("Nat.succ_lt_succ", prompt)
        self.assertNotIn("indirect_child", prompt)
        records = {
            "x": dict(decl="proof", calls=["y"]),
            "y": dict(decl="lemma", calls=["x"], axioms=["sorryAx"]),
        }
        self.assertEqual(_path(records, "x", "sorryAx"), ["proof", "lemma", "sorryAx"])
