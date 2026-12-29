"""Policy and transaction boundaries for cross-Prover publication (no model or Lean)."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon.plan import Plan
from tenon_runtime.proof import ProofError, ProofProject, VerificationLimit
from tenon_runtime.proof_batch import publication
from tenon_runtime.runtime import Halt, Supervisor
from tenon_runtime.scheduling import Policy
from tenon_runtime.state import Journal


class PublicationPolicyTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        home = Path(tmp.name).resolve()
        db = self.db = Journal.new(home)
        source = home / "case"
        prepare("wide", source)
        project = self.project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                plan="plan.json",
                management="layered",
                strategy="hierarchical",
                max_agents=4,
                max_turns=10,
                attempts=2,
                lean_timeout=60,
                timeout=10,
                codex="disabled",
                fixed=list(project.targets),
            ),
        )
        s = self.s = Supervisor(db)
        s.project = project
        jobs = db.assign(
            [
                dict(goal=k, agent="prover:" + k, workspace="main", instruction=k)
                for k in list(project.targets)[:6]
            ]
        )
        for job in jobs:
            db.job(
                job,
                "delivered",
                result=dict(
                    proof="rfl",
                    base=project.base(job["goal"]),
                    parts=[],
                    premises=[],
                    revision=None,
                    message="ok",
                ),
            )
        self.jobs = db.pending()
        self.plan, self.report = project.frontier()

    def batch(self, jobs):
        return publication(jobs, [], self.plan, self.project.targets, self.report["ready"], 4)

    def test_never_wait_for_a_second_proof_or_bypass_special_cases(self):
        first, second, *_ = self.jobs
        self.assertFalse(self.batch([first]))
        self.assertEqual(self.batch(self.jobs), self.jobs[:4])
        self.assertFalse(self.batch([first, dict(second, state="applying")]))
        self.assertFalse(self.batch([first, dict(second, agent="prover:elsewhere")]))
        self.assertFalse(self.batch([first, dict(second, workspace="another")]))
        for k in ("parts", "modules", "reuse", "joint", "condition_key", "premises", "alternative"):
            with self.subTest(k=k):
                self.assertFalse(self.batch([first, dict(second, result={**second["result"], k: [1]})]))
        self.plan.validation = "reviewed"
        self.assertFalse(self.batch(self.jobs))

    def test_conflicting_file_or_implicit_import_stays_out(self):
        a, b = [self.project.targets[j["goal"]] for j in self.jobs[:2]]
        with patch.dict(a, file=b["file"]):
            self.assertFalse(self.batch(self.jobs[:2]))
        module = b["file"][:-5].replace("/", ".")
        with patch.dict(a, header=f"import {module}\n" + a["header"]):
            self.assertFalse(self.batch(self.jobs[:2]))

    def test_exact_missing_generated_module_is_isolated_without_losing_siblings(self):
        job = self.jobs[-1]
        path = self.project.targets[job["goal"]]["file"]
        module = path[:-5].replace("/", ".")
        windows = path.replace("/", "\\")
        for detail in (f"unknown module '{module}'", f".\\{windows}:2:3: Unknown identifier"):
            with self.subTest(detail=detail), patch.object(self.s, "_submit") as submit:
                self.s._isolate_ready(self.jobs, ProofError(f"warning: unrelated import\nerror: {detail}"))
                self.assertEqual(submit.call_args.args[0]["id"], job["id"])
                self.assertTrue(submit.call_args.kwargs["isolated"])
                self.assertEqual(self.db.pending(), self.jobs)

    def test_writer_reads_one_plan_and_caps_under_pressure(self):
        with (
            patch.object(self.s.queue, "lean_snapshot", return_value={"pressure": True}),
            patch.object(Plan, "load", wraps=Plan.load) as load,
            patch.object(self.s, "_verify_batch", return_value=True) as gate,
        ):
            self.assertTrue(self.s._integrate_ready(self.jobs))
        self.assertEqual(load.call_count, 1)
        self.assertEqual(gate.call_args.args, (self.jobs[:2], "ready"))

    def test_only_the_exact_saved_revision_can_be_batched(self):
        first = self.jobs[0]
        r = dict(first["result"], revision=1)
        self.db.job(first, "delivered", result=r)
        jobs = self.db.pending()
        with self.db.connect() as db:
            self.assertFalse(self.s._unchanged(db, jobs))
        with self.s._session(first["agent"], first) as session:
            session._save_draft(first["goal"], r["proof"], 0, base=r["base"])
        with self.db.connect(write=True) as db:
            self.assertTrue(self.s._unchanged(db, jobs))
            db.execute("UPDATE drafts SET parts='[1]'")
            self.assertFalse(self.s._unchanged(db, jobs))
            db.execute("UPDATE drafts SET parts='[]', blocks=?", (json.dumps({"modules": ["changed"]}),))
            self.assertFalse(self.s._unchanged(db, jobs))
            db.execute("UPDATE drafts SET blocks=NULL")
            db.execute("UPDATE drafts SET proof='changed'")
            self.assertFalse(self.s._unchanged(db, jobs))

    def test_changed_candidate_during_private_check_never_publishes(self):
        first = self.jobs[0]
        changed = dict(first["result"], proof="changed")

        def drift(queue, jobs, *, on_phase):
            with self.db.connect(write=True) as db:
                db.execute("UPDATE jobs SET result=? WHERE id=?", (json.dumps(changed), first["id"]))
            on_phase("publish")
            self.fail("accepted stale evidence")

        with patch.object(self.project, "staged_conditions", side_effect=drift):
            self.s._integrate_ready(self.jobs)
        self.assertEqual(self.db.pending()[0]["result"], changed)
        self.assertEqual({j["state"] for j in self.db.pending()}, {"delivered"})
        self.assertFalse(self.db.conditions() or self.s.failures)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind IN ('integrated','accepted')"))

    def test_timeout_bisects_without_spending_model_attempts(self):
        with (
            patch.object(self.s.queue, "lean_snapshot", return_value={"pressure": False}),
            patch.object(self.project, "staged_conditions", side_effect=VerificationLimit("timeout")) as gate,
            patch.object(self.project, "staged_submit", side_effect=VerificationLimit("timeout")),
            self.assertRaises(Halt) as stop,
        ):
            self.s._integrate_ready(self.jobs)
        self.assertEqual(stop.exception.state, "blocked")
        self.assertEqual([len(call.args[1]) for call in gate.call_args_list], [4, 2])
        self.assertEqual({j["state"] for j in self.db.pending()}, {"delivered"})
        self.assertFalse(self.db.conditions() or self.s.failures)
        self.assertFalse(
            self.db.rows("SELECT 1 FROM events WHERE kind IN ('model_request','accepted','rejected')")
        )

    def test_conditional_process_limit_preserves_candidate(self):
        job = self.jobs[0]
        ids = [self.jobs[1]["goal"]]
        with (
            patch.object(self.project, "premises", return_value=ids),
            patch.object(self.project, "check_conditional", side_effect=VerificationLimit("timeout")),
            self.assertRaises(Halt) as stop,
        ):
            self.s._conditional(job, ids)
        self.assertEqual(stop.exception.state, "blocked")
        saved = next(row for row in self.db.pending() if row["id"] == job["id"])
        self.assertEqual((saved["state"], saved["result"]), ("delivered", job["result"]))
        self.assertFalse(self.db.conditions() or self.s.failures)

    def test_single_limit_does_not_starve_a_sibling_or_repeat_before_resume(self):
        first, sibling, *unused = self.jobs
        for job in unused:
            self.db.job(job, "released")
        self.db.job(sibling, "assigned")
        # Force the sibling to *start* after the first verification, not in parallel.
        self.s.policy = Policy("direct", self.s.policy.slots)
        remaining = {first["goal"], sibling["goal"]}
        checks = []

        def frontier():
            ready = [t for t in self.report["ready"] if t["id"] in remaining]
            return self.plan, dict(self.report, ready=ready)

        def submit(queue, goal, proof, **kwargs):
            checks.append(goal)
            if len(checks) == 1:
                raise VerificationLimit("timeout")
            remaining.remove(goal)
            return frontier()[1]

        def deliver(job):
            self.assertEqual(job["id"], sibling["id"])
            self.assertEqual(checks, [first["goal"]])
            self.db.job(job, "delivered", result=sibling["result"])

        with (
            patch.object(ProofProject, "frontier", side_effect=frontier),
            patch.object(ProofProject, "staged_submit", side_effect=submit),
            patch.object(Supervisor, "_prove_job", side_effect=deliver) as worker,
        ):
            with self.assertRaises(Halt) as stop:
                self.s._advance()
            self.assertEqual(stop.exception.state, "paused")
            self.assertEqual(checks, [first["goal"], sibling["goal"]])
            (saved,) = self.db.pending()
            self.assertEqual(
                (saved["id"], saved["state"], saved["result"]), (first["id"], "delivered", first["result"])
            )
            (accepted,) = self.db.rows("SELECT id FROM jobs WHERE state='accepted'")
            self.assertEqual(accepted["id"], sibling["id"])
            (deferred,) = [e["data"] for e in self.db.events() if e["kind"] == "task_deferred"]
            self.assertEqual((deferred["goal"], deferred["category"]), (first["goal"], "verification_limit"))
            self.assertFalse(self.s.failures)
            resumed = Supervisor(Journal(self.db.path))
            resumed._open()
            resumed._advance()
        worker.assert_called_once()
        self.assertEqual(checks, [first["goal"], sibling["goal"], first["goal"]])
        self.assertFalse(self.db.pending())
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind IN ('model_request','rejected')"))

    def test_limit_on_a_watched_candidate_hidden_by_a_block_is_not_reentered(self):
        first, *unused = self.jobs
        for job in unused:
            self.db.job(job, "released")
        # A Doctor watch can still admit a delivered proof with a blocked caller.
        self.s.agents.pruned = {first["goal"]}
        with (
            patch.object(self.s, "_frontier", return_value=(self.plan, dict(self.report, ready=[]))),
            patch.object(self.s, "_watched_candidate", return_value=True),
            patch.object(
                self.project,
                "staged_submit",
                side_effect=[VerificationLimit("timeout"), AssertionError("re-entered hidden candidate")],
            ) as gate,
            self.assertRaises(Halt) as stop,
        ):
            self.s._advance()
        self.assertEqual(stop.exception.state, "paused")
        gate.assert_called_once()
        self.assertEqual(self.db.pending()[0]["result"], first["result"])

    def test_nested_lake_kill_is_distinct_from_proof_errors(self):
        with patch("tenon_runtime.proof.subprocess.Popen") as start:
            proc = start.return_value
            proc.returncode = 1
            for message, error in [
                ("lake build +Main.Proof exited -9\n", VerificationLimit),
                (
                    "libc++abi: terminating due to uncaught exception of type std::bad_alloc",
                    VerificationLimit,
                ),
                ("Main.lean:3:0: error: unknown identifier 'std::bad_alloc'", ProofError),
                ("lake build +Main.Proof exited 1\nMain.lean:5:2: error: type mismatch", ProofError),
            ]:
                proc.communicate.return_value = ("", message)
                with self.subTest(message=message), self.assertRaises(ProofError) as issue:
                    self.project._run("verify")
                self.assertIs(type(issue.exception), error)

    def test_nested_lean_resource_failure_precedes_caller_repair(self):
        failure = VerificationLimit('std::bad_alloc\nTENON_CALLER_FAILURE ["a"]', memory=True)
        with patch.object(self.project, "_run", side_effect=failure), self.assertRaises(VerificationLimit):
            self.project._audit("main", {"a": "example : True := trivial"}, False, 1)

    def test_failed_single_does_not_enlarge_next_batch(self):
        self.s._limits["main"] = 1
        with (
            patch.object(self.project, "staged_submit", side_effect=ProofError("bad proof")),
            patch.object(self.s, "_reject") as reject,
        ):
            self.s._integrate_ready(self.jobs)
        reject.assert_called_once()
        self.assertEqual(self.s._limits["main"], 1)
