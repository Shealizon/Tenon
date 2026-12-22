"""End-to-end Lean checks on temporary projects. No model connection."""

from pathlib import Path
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

    def completed(self):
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
                client.call_args.kwargs["on_event"]("thread_started", {"thread_id": "fresh"})
                return "fresh", dict(message="Accepted")

            client.return_value.turn.side_effect = reply
            client.return_value.cwd = db.path / "sessions/delivery-retry"
            self.assertTrue(dispatch(self.home, args)["ok"])
            with self.assertRaises(RunError):
                dispatch(self.home, args)
            self.assertEqual(client.return_value.turn.call_count, 1)
        self.assertEqual(db.info()["config"]["charged_turns"], 1)
        self.assertEqual(next(a["thread_id"] for a in db.agents() if a["name"] == "owner"), "original")
        self.assertEqual(snapshot(self.home, db.id)["delivery"]["note"], "Accepted")
        self.assertEqual((db.project / "main/.tenon/verifications.jsonl").read_bytes(), before)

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
        self.assertEqual(report["items"][0]["standard"], ["Classical.choice"])
        args = dict(id=db.id, action="axioms", goal="nat", axiom="Classical.choice")
        with self.assertRaises(RunError):
            dispatch(self.home, dict(args, fingerprint="old"))
        with self.assertRaises(RunError):
            dispatch(self.home, dict(args, axiom="forged"))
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
            direct = tool.lookup(dict(kind="axiom_path", goal="nat", axiom="Classical.choice"))
            self.assertEqual(direct, result)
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
            source.write_text("-- changed after trace")
            with self.assertRaises(RunError):
                dispatch(self.home, args)

    def test_bounded_prompt_and_paths(self):
        prompt, _ = delivery_request(
            dict(
                items=[dict(goal="g", status="proved", statement="x" * 300, evidence={"file": "long" * 999})]
                * 500,
                counts={"proved": 500},
                all_proved=True,
                all_answered=True,
                validation="lean",
            )
        )
        self.assertLess(len(prompt), 42000)
        self.assertNotIn("longlong", prompt)
        records = {
            "x": dict(decl="proof", calls=["y"]),
            "y": dict(decl="lemma", calls=["x"], axioms=["sorryAx"]),
        }
        self.assertEqual(_path(records, "x", "sorryAx"), ["proof", "lemma", "sorryAx"])
