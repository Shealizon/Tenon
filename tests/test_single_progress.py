"""Auto reviews a stalled single draft through the ordinary Manager issue path."""

import json
import unittest
from unittest.mock import patch

from tenon_runtime.lean import LeanTools
from tenon_runtime.proof_batch import SingleProgress
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import manager_context
from tenon_runtime.state import Journal, encode

if __package__:
    from . import test_runtime_conditional as conditional
else:
    import test_runtime_conditional as conditional


class ProgressTests(unittest.TestCase):
    def setUp(self):
        self.watch = SingleProgress(3)
        self.draft = dict(task="p", revision=1, base="a", first_proof_line=4)

    def check(self, line=4, message="error", count=1, size=0, **changes):
        errors = [dict(severity="error", line=line, message=message)] * count
        check = dict(self.draft, ok=False, diagnostics=errors)
        check.update(changes)
        return self.watch.review(self.draft, check, ("x" * size,), {})

    def test_earlier_handoff_only_for_errors_before_body(self):
        self.assertIsNone(self.check(3))
        self.assertIn("条件前提", self.check(3))
        for i in range(2):
            self.assertIsNone(self.check())
        self.assertIn("相同错误", self.check())

    def test_changed_inputs_unsaved_probe_and_transient_error_are_not_evidence(self):
        self.assertIsNone(self.check())
        self.draft["base"] = "b"
        self.assertIsNone(self.check())
        for _ in range(15):
            for change in [
                dict(revision=None),
                dict(revision=2),
                dict(base="x"),
                dict(task="other"),
                dict(diagnostics=[], error="LSP unavailable"),
            ]:
                self.assertIsNone(self.check(**change))
        self.assertIsNone(self.check())
        self.assertIsNone(self.check(ok=True, diagnostics=[]))
        self.assertIsNone(self.check())

    def test_progress_resets_without_stopping_large_or_long_repairs(self):
        for line in range(4, 19):
            for count in (3, 2, 1):
                self.assertIsNone(self.check(line=line, count=count, size=20000))

    def test_changing_diagnostic_without_progress(self):
        for size, limit in ((0, 12), (16000, 6)):
            self.watch = SingleProgress(3)
            for i in range(limit - 1):
                self.assertIsNone(self.check(message=str(i), size=size))
            self.assertIn("复核拆分", self.check(message="new", size=size))


class SingleHandoffTests(unittest.TestCase):
    def setUp(self):
        conditional.ConditionalRuntimeTests.setUp(self)
        (self.job,) = self.db.assign(
            [dict(goal="problem", workspace="main", agent="prover:problem", instruction="compose")]
        )

    def propose(self, actions, strategy="auto", fixed=()):
        with self.db.connect(write=True) as conn:
            config = json.loads(conn.execute("SELECT config FROM run").fetchone()[0])
            config.update(management="layered", strategy=strategy, fixed=fixed, context_scope="branch")
            conn.execute("UPDATE run SET config=?", (encode(config),))
        sup = Supervisor(self.db)
        sup.project = self.project
        responses = [dict(message="try", proof=act) for act in actions]
        header = dict(ok=False, diagnostics=[dict(severity="error", line=1, message="timeout")])
        with (
            patch.object(sup.agents, "turn", side_effect=responses) as turn,
            patch.object(LeanTools, "check", return_value=header),
        ):
            sup._propose(self.job)
        self.assertEqual(turn.call_count, len(actions))
        return sup

    def test_auto_diagnostics_handoff_survives_restart_without_approval(self):
        sup = self.propose(
            [
                dict(kind="proof.edit", check=True, proof="exact false"),
                *[dict(kind="proof.read")] * 13,
                dict(kind="lean.check"),
            ]
        )
        (job,) = self.db.pending()
        self.assertFalse(job["result"]["proof"])
        self.assertIn("timeout", job["detail"])
        sup._conditional(job, ["child"])
        db = Journal(self.db.path)
        restored = Supervisor(db)
        restored._open()
        self.assertFalse(db.pending() or db.conditions())
        (issue,) = manager_context(db, restored.project, "problem")["issues"]
        self.assertEqual(issue["source"], "problem")
        self.assertIn("条件前提", issue["detail"])
        self.assertEqual(
            db.rows("SELECT revision,proof FROM drafts"), [dict(revision=1, proof="exact false")]
        )
        (proposal,) = [e for e in db.events(limit=500) if e["kind"] == "proposal"]
        self.assertEqual(proposal["data"]["origin"], "automatic")
        self.assertFalse(db.rows("SELECT id FROM events WHERE kind='accepted'"))

    def test_fixed_and_manual_scopes_continue(self):
        for strategy, fixed in (("hierarchical", []), ("auto", ["problem"])):
            with self.subTest(strategy=strategy):
                self.propose(
                    [
                        dict(kind="proof.edit", check=True, proof="exact false"),
                        dict(kind="lean.check"),
                        "exact Main.seed",
                    ],
                    strategy,
                    fixed,
                )
                (job,) = self.db.pending()
                self.assertEqual(job["result"]["proof"], "exact Main.seed")
                self.db.job(job, "rejected", "new scope")
                (self.job,) = self.db.assign([self.job])
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='proposal'"))

    def test_resumed_read_loop_is_scoped_to_the_assignment(self):
        from tenon_runtime.flash import ProofReads

        def log(job, tool, *, origin="model", outcome="success"):
            self.db.event(
                "tool_call", job["agent"], tool=tool, job_id=job["id"], origin=origin, outcome=outcome
            )

        log(self.job, "file.read")
        log(self.job, "proof.edit")
        for _ in range(20):
            log(self.job, "lean.search")
        log(self.job, "proof.read", origin="automatic")
        log(self.job, "proof.edit", outcome="failed")
        self.assertEqual(ProofReads(history=ProofReads.pending(self.db)[self.job["id"]]).count, 20)
        sup = Supervisor(self.db)
        sup._open()
        with patch.object(sup.agents, "turn", return_value=dict(message="归约缺口", proof="")) as turn:
            sup._propose(self.job)
        self.assertNotIn("lean.search", str(turn.call_args.args[2][1]))
        (job,) = self.db.pending()
        self.assertIn("连续查阅 20", job["detail"])
        self.assertEqual(job["result"]["outcome"], "stalled")
        self.assertFalse(job["result"]["proof"])
        self.db.job(job, "rejected", "retry")
        (new_job,) = self.db.assign([self.job])
        log(new_job, "proof.read")
        self.assertEqual(set(ProofReads.pending(self.db)), {new_job["id"]})
        self.assertEqual(ProofReads(history=ProofReads.pending(self.db)[new_job["id"]]).count, 1)

    def test_standard_worker_keeps_prompt_until_warn_and_then_requires_progress(self):
        from tenon_runtime.flash import ProofReads
        from tenon_runtime.protocol import proof_request

        reads = ProofReads(compact=False)
        tools = [dict(name=k) for k in ("lean.search", "proof.edit", "task.propose", "proof.read")]
        req = proof_request(dict(task={}, target={}), self.job, "", "", tools=tools)
        for n in range(20):
            prompt, shape = reads.prepare(req)
            self.assertIs(shape, req[1])
            self.assertEqual(prompt == req[0], n < 12)
            reads.observe("file.read")
        shape = str(reads.prepare(req)[1])
        self.assertIn("task.propose", shape)
        self.assertIn("proof.edit", shape)
        self.assertNotIn("file.read", shape)
        reads.observe("proof.edit")
        self.assertEqual(reads.prepare(req), req)
