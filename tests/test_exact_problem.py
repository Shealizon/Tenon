"""Supplied interfaces use the ordinary Lean gate, with one optional auto handoff."""

import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime.declarations import exact_problem
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal

TEXT = """One goal.
```lean
import Init
def Main.next (n : Nat) : Nat := by
  exact n + 1
```
```lean
theorem Main.test (n : Nat) : Main.next n = n + 1
```
"""
PLAIN = TEXT.replace("def Main.next (n : Nat) : Nat := by\n  exact n + 1\n", "").replace(
    "Main.next n", "n + 1"
)


class ExactTests(unittest.TestCase):
    def test_named_arguments_in_a_given_statement_are_not_proof_bodies(self):
        header = "theorem Main.ident (n : Nat) : id (α := Nat) n = n := by"
        text = "```lean\nimport Init\n" + header + "\n```"
        target, _, _ = exact_problem(text, "main")
        self.assertTrue(target["header"].endswith(header))
        self.assertIsNone(exact_problem(text.replace(":= by", ":= by rfl"), "main"))

    def test_only_unambiguous(self):
        self.assertEqual(exact_problem(TEXT, "main")[2], {"given-Main.next": "exact n + 1"})
        self.assertEqual(exact_problem(PLAIN, "main")[1], [])
        with TemporaryDirectory() as folder:
            root = Path(folder)
            self.assertIsNone(exact_problem(TEXT, "main", root=root))
            (root / "lakefile.toml").write_text('[[lean_lib]]\nname = "Custom"\n')
            target, _, _ = exact_problem(TEXT, "main", root=root)
            self.assertTrue(target["file"].startswith("Custom/"))
        for bad in (
            TEXT + TEXT,
            TEXT.replace("Main.next n =", "n + 1 ="),
            TEXT.replace("  exact n + 1", "  sorry"),
            TEXT.replace("= n + 1", "= n + 1 := by rfl"),
            TEXT.replace("import Init", "axiom x : False"),
            TEXT.replace("theorem", "lemma Other : True\ntheorem"),
        ):
            self.assertIsNone(exact_problem(bad, "main"))

    @unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "requires Lean")
    def run_trial(self, text, strategy, handoff=False):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", text, None, None, "leanprover/lean4:v4.35.0")
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                management="layered",
                strategy=strategy,
                context_scope="branch",
                input="problem",
                request=text,
                max_agents=4,
                max_turns=24,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        s, calls = Supervisor(db), []

        def client(name, slot, proof, model):
            def turn(prompt, schema, *, thread_id, **options):
                db.thread(name, name, proof=proof)
                calls.append(name)
                if handoff == "split":
                    if not proof:
                        self.assertEqual(name, "manager:problem")
                        child = dict(
                            id="same",
                            statement="Self equality",
                            kind="claim",
                            source="",
                            decl="Main.same",
                            hint="reflexivity",
                            header="import Init\ntheorem Main.same (m : Nat) : m = m := by",
                        )
                        return name, dict(
                            message="split",
                            action=dict(
                                kind="route",
                                goal="problem",
                                workspace="main",
                                library="Main",
                                children=[child],
                                reuse=[],
                                via="specialize",
                                steps=["apply"],
                                reason="replace tentative lemma",
                                decl="",
                                header="",
                                instruction="apply same",
                            ),
                        )
                    if len(calls) == 1:
                        action = dict(
                            kind="claim.create",
                            decl="Main.trial",
                            signature=": True",
                            body="exact True.intro",
                        )
                    elif len(calls) == 2:
                        action = dict(kind="task.propose", message="split")
                    else:
                        if proof == "problem" and calls.count("prover:problem") == 3:
                            action = dict(kind="leanblock.reset")
                        else:
                            action = "rfl" if proof == "same" else "exact Main.same (n+1)"
                    return name, dict(message="candidate", proof=action)
                if not proof:
                    self.assertTrue(handoff)
                    return name, dict(
                        message="retry",
                        action=dict(
                            kind="dispatch", jobs=[dict(goal="problem", instruction="use reflexivity")]
                        ),
                    )
                self.assertEqual(proof, "problem")
                action = dict(kind="proof.read") if handoff and len(calls) <= 12 else "rfl"
                return name, dict(message="candidate", proof=action)

            return SimpleNamespace(turn=turn)

        with db.lock(), patch.object(s.agents, "_client", client):
            db.start()
            db.state("running")
            s.run()
        return db, calls

    def test_solo_given(self):
        db, calls = self.run_trial(TEXT, "solo")
        self.assertEqual(db.info()["state"], "completed", db.info().get("detail"))
        self.assertEqual(calls, ["prover:problem"])
        self.assertEqual(len(db.rows("SELECT * FROM jobs WHERE state='accepted'")), 2)

    def test_bad_input_is_not_replaced(self):
        db, calls = self.run_trial(TEXT.replace("exact n + 1", "exact True"), "auto")
        self.assertEqual(db.info()["state"], "paused")
        self.assertEqual(calls, [])

    def test_auto_handoff(self):
        db, calls = self.run_trial(PLAIN, "auto", True)
        self.assertEqual(db.info()["state"], "completed", db.info().get("detail"))
        self.assertEqual(len(db.rows("SELECT * FROM events WHERE kind='proof_handoff'")), 1)
        self.assertEqual(calls, ["prover:problem"] * 12 + ["manager:problem", "prover:problem"])

    def test_auto_split_preserves_old_bundle_only_in_previous_job(self):
        db, calls = self.run_trial(PLAIN, "auto", "split")
        self.assertEqual(db.info()["state"], "completed", db.info().get("detail"))
        old, new = db.rows("SELECT result FROM jobs WHERE goal='problem' ORDER BY id")
        self.assertEqual(json.loads(old["result"])["parts"][0]["decl"], "Main.trial")
        self.assertFalse(json.loads(new["result"]).get("modules"))
        self.assertEqual(calls.count("manager:problem"), 1)
