"""Append-only batch and attribution checks. All bodies are opaque sentinels."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import ProofError, RunError, Session
from tenon_runtime.declarations import render, support_modules
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal


# Signatures emitted by the Director in the two-module trial, without solutions.
AUX = dict(
    file="Main/Twice.lean", decl="Main.twice", header="import Init\n\ndef Main.twice (n : Nat) : Nat :="
)
MAIN = dict(
    workspace="main",
    file="Main/TwiceGeSelf.lean",
    decl="Main.twice_ge_self",
    header="import Main.Twice\n\ntheorem Main.twice_ge_self (n : Nat) : Main.twice n ≥ n := by",
    modules=[AUX],
)
PARTS = [dict(decl=AUX["decl"], body="auxiliary_sentinel")]


class BundleTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tenon batch ")
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        db = self.db = Journal.new(self.home)
        source = new_input(db.path / "input", "Batch", None, None, "leanprover/lean4:v4.35.0")
        self.p = ProofProject.prepare(source, db.project)
        db.init(
            self.p,
            source,
            dict(
                plan="plan.json",
                max_agents=3,
                max_turns=10,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
            ),
        )
        db.frontier(self.p.next())
        self.director = Session._internal(db, self.p, "director")
        self.addCleanup(self.director.close)
        self.ws = db.project / "main"

    def start(self, name="worker-1"):
        if not self.p.targets:
            self.director.call("proof.declare", task="problem", **MAIN)
        job = self.director.call("task.assign", task="problem", agent=name, instruction="trial")
        session = Session._internal(self.db, self.p, name, job)
        self.addCleanup(session.close)
        return session

    def test_forbid_bad_headers_paths_and_out_of_order_modules(self):
        with self.assertRaises(ProofError):
            self.director.call("proof.read", task="problem")
        for aux in [
            dict(AUX, file="../Twice.lean"),
            dict(AUX, file="Other/Twice.lean"),
            dict(AUX, file=MAIN["file"]),
            dict(AUX, decl="Main.bad"),
            dict(AUX, header=AUX["header"] + " fake"),
            dict(AUX, header="import Main.TwiceGeSelf\n" + AUX["header"]),
            dict(AUX, header="import Main.Twice\n" + AUX["header"]),
            dict(AUX, proof="extra"),
        ]:
            with self.subTest(aux=aux), self.assertRaises(ProofError):
                support_modules(dict(MAIN, modules=[aux]))
        with self.assertRaises(ProofError):
            support_modules(dict(MAIN, header=MAIN["header"].replace("Main.Twice", "Init")))
        for parts in (
            [],
            PARTS * 2,
            [dict(PARTS[0], file="bad")],
            [dict(PARTS[0], decl=MAIN["decl"])],
            [dict(PARTS[0], body="")],
            [dict(PARTS[0], body="import Bad")],
            [dict(PARTS[0], body="sorry")],
        ):
            with self.subTest(parts=parts), self.assertRaises(ProofError):
                render(MAIN, "main_sentinel", parts, required=True)

    def test_preview_and_revision_are_read_only_until_commit(self):
        worker = self.start()
        view = worker.call("proof.read")
        self.assertEqual(view["revision"], 0)
        saved = worker.call("proof.edit", proof="main_sentinel", parts=PARTS, revision=0, base=view["base"])
        self.assertIn("auxiliary_sentinel", saved["text"])
        self.assertNotIn("import Main.Twice", saved["text"])
        self.assertEqual(saved["text"].splitlines()[saved["first_proof_line"] - 1].strip(), "main_sentinel")
        self.assertFalse((self.ws / AUX["file"]).exists())
        (self.ws / "Changed.lean").write_text("-- source changed")
        self.assertFalse(worker.call("proof.read")["stale"])
        (self.ws / "lean-toolchain").write_text("different version")
        self.assertTrue(worker.call("proof.read")["stale"])
        with self.assertRaises(RunError):
            worker.call("proof.submit", revision=saved["revision"])
        with self.assertRaises(RunError):
            worker.call("proof.edit", proof="new", parts=PARTS, base=view["base"])
        with self.assertRaises(RunError):
            worker.call("proof.submit", proof="new")
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='integration_started'"))

    def test_handoff_keeps_author_and_rollback_keeps_draft(self):
        first = self.start()
        saved = first.call("proof.edit", proof="main_sentinel", parts=PARTS)
        self.director.call("task.release", task="problem")
        second = self.start("worker-2")
        with self.assertRaises(RunError):
            first.call("proof.submit")
        before = self.p.plan.read_bytes()
        real = self.p._run
        cache = self.ws / ".lake/build/lib/lean/Main"
        ir = self.ws / ".lake/build/ir/Main"

        def fault(*args, **kwargs):
            if args[0] == "verify":  # One Lake build covers helpers and the main declaration.
                self.assertIn("--downstream", args)
                for file in (AUX["file"], MAIN["file"]):
                    self.assertTrue((self.ws / file).exists())
                self.assertTrue((self.ws / ".tenon/nodes.json").exists())
                for folder in (cache, ir):
                    folder.mkdir(parents=True, exist_ok=True)
                (cache / "Twice.olean").write_text("cached")
                (cache / "TwiceGeSelf.trace").write_text("cached")
                (ir / "Twice.c.hash").write_text("cached")
                (cache / "TwiceOld.olean").write_text("unrelated")
                raise ProofError("simulated build failure")
            return real(*args, **kwargs)

        with (
            patch.object(self.p, "_run", side_effect=fault),
            self.assertRaisesRegex(ProofError, "simulated build failure"),
        ):
            second.call("proof.submit", revision=saved["revision"], base=saved["base"])
        self.assertEqual(before, self.p.plan.read_bytes())
        self.assertEqual(second.call("proof.read"), saved)
        for path in (
            self.ws / AUX["file"],
            self.ws / MAIN["file"],
            self.ws / ".tenon",
            cache / "Twice.olean",
            cache / "TwiceGeSelf.trace",
            ir / "Twice.c.hash",
            self.db.project / ".proof-pending.json",
        ):
            self.assertFalse(path.exists(), path)
        self.assertEqual((cache / "TwiceOld.olean").read_text(), "unrelated")
        rows = self.db.rows("SELECT kind,data FROM events WHERE kind LIKE 'integrat%' ORDER BY id")
        self.assertEqual([r["kind"] for r in rows], ["integration_started", "integration_failed"])
        started, failed = [json.loads(r["data"]) for r in rows]
        self.assertEqual(started["call_id"], failed["call_id"])
        self.assertEqual(failed["files"], [AUX["file"], MAIN["file"]])
        self.assertEqual(failed["assigned_by"], "director")
        self.assertEqual(failed["author"], "worker-1")
        self.assertEqual(failed["submitter"], "worker-2")
        self.assertEqual(failed["actor"], "system:runtime")
        self.assertEqual(failed["verifier"], "system:verifier")

    def test_no_new_assignment_after_draining_a_rejected_submission(self):
        self.start()
        (job,) = self.db.pending()
        self.db.job(job, "delivered", result=dict(proof="invalid", message="failed", parts=[]))
        self.db.control("drain")
        supervisor = Supervisor(self.db)
        supervisor.project = self.p
        supervisor._submit(self.db.pending()[0], self.p.next())
        self.assertEqual(self.db.pending(), [])
        self.assertEqual(self.db.rows("SELECT state FROM jobs"), [{"state": "rejected"}])
        self.assertEqual(self.p.next()["ready"][0]["action"], "prove")

    def test_recover_transaction_receipt_without_running_prover(self):
        self.start()
        (job,) = self.db.pending()
        self.db.job(job, "applying")
        details = dict(
            job_id=job["id"],
            task=job["goal"],
            call_id="receipt",
            candidate="unchanged",
            actor="system:runtime",
            role="runtime",
        )
        self.db.event("integration_started", "system:runtime", **details)
        supervisor = Supervisor(self.db)
        supervisor.project = self.p
        observed = {"goals": {"problem": dict(state="done", proof="main#problem")}}
        with patch.object(self.p, "show", return_value=observed), patch.object(self.p, "submit") as submit:
            self.assertTrue(supervisor._recover_submission(self.db.pending()[0]))
            submit.assert_not_called()
        self.assertFalse(self.db.pending())
        (receipt,) = self.db.rows("SELECT data FROM events WHERE kind='integrated'")
        self.assertEqual(json.loads(receipt["data"]), dict(details, recovered=True))
