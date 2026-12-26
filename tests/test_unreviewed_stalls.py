"""The terminal reporter must not turn ordinary proof failures into product issues."""

from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import json
import unittest

from tenon_runtime import doctor, feedback
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.state import Journal


class UnreviewedTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.p = p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=15,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        p.route(
            "problem",
            "use lemma",
            [
                dict(
                    id="lemma",
                    statement="goal",
                    target=dict(
                        workspace="main",
                        file="Main/Lemma.lean",
                        decl="Main.answer",
                        header="import Init\ntheorem Main.answer : True := by",
                    ),
                )
            ],
            steps=[],
        )
        self.base = p.base("lemma")
        self.incident = dict(
            first_error=[2, 7],
            interface=hashlib.sha256((p.targets["lemma"]["header"].rstrip() + "\n").encode()).hexdigest(),
            error="unexpected token 'in'",
        )
        self.error = (
            "tenon lake failed (1)\nerror: unknown module `mathlib.TenonCore4d8cb99453d05e798652a83e`"
        )

    def reject(self, detail, **kw):
        (job,) = self.db.assign(
            [dict(agent="prover:lemma", goal="lemma", workspace="main", instruction="check")]
        )
        self.db.job(job, "rejected", detail, dict(base=self.base, **kw))

    def test_current_block_without_doctor_is_reported_once(self):
        self.reject(self.error)
        self.p.block("lemma", "cannot load")
        self.db.state("blocked")
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        with feedback._store(self.db.home) as store:
            self.assertIn("TenonCore", feedback._get(store, 1)["detail"])
        self.db.state("completed")
        self.assertEqual(doctor.collect_stalls(self.db), [])

    def test_paused_requires_repeated_failure_and_current_diagnostics(self):
        self.reject("handoff", outcome="handoff")
        self.db.state("paused")
        with self.db.connect(write=True) as conn:
            conn.execute("CREATE TABLE drafts(task TEXT, base TEXT, diagnostics TEXT, revision INTEGER)")
            conn.execute(
                "INSERT INTO drafts VALUES(?,?,?,1)",
                (
                    "lemma",
                    self.base,
                    json.dumps(
                        dict(
                            ok=False, task="lemma", revision=1, base=self.base, interface_error=self.incident
                        )
                    ),
                ),
            )
        self.assertEqual(doctor.collect_stalls(self.db), [])
        self.reject("handoff", outcome="handoff")
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        with feedback._store(self.db.home) as store:
            self.assertIn("unexpected token", feedback._get(store, 1)["detail"])
        (self.p._workspace("main") / "lean-toolchain").write_text("other")
        self.assertEqual(doctor.collect_stalls(self.db), [])

    def test_last_handoff_preserves_previous_compiler_evidence(self):
        self.reject(self.error)
        self.reject("please change the interface", outcome="handoff")
        self.db.state("blocked")
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        with feedback._store(self.db.home) as store:
            self.assertIn("#1", feedback._get(store, 1)["evidence"])

    def test_no_model_text_or_ordinary_tactic_error_or_duplicate(self):
        self.reject("unsolved goals")
        self.reject(self.error, outcome="handoff")
        self.db.state("blocked")
        self.assertEqual(doctor.collect_stalls(self.db), [])
        self.reject("unsolved goals")
        self.assertEqual(doctor.collect_stalls(self.db), [])
        self.reject("header failed", incident=dict(self.incident, interface="stale"))
        self.assertEqual(doctor.collect_stalls(self.db), [])
        self.reject("header failed", incident=self.incident)
        self.assertEqual(doctor.collect_stalls(self.db), [1])
        self.db.event("doctor_applied", "doctor:lemma", goal="lemma", decision="stop", fingerprint="test")
        self.assertEqual(doctor.collect_stalls(self.db), [2])
