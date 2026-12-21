"""Batch publication, kernel evidence and recovery in an offline Lean project."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.parallel import checkpoint_batch
from tenon_runtime.proof import (
    DependencyError,
    ProofError,
    ProofProject,
    _DownstreamLimit,
    _memory_pressure,
    condition_key,
)
from tenon_runtime.report import review
from tenon_runtime.protocol import new_input
from tenon_runtime.recovery import inspect_run
from tenon_runtime.runtime import Supervisor, Halt
from tenon_runtime.state import Journal


class PolicyTests(unittest.TestCase):
    def test_extra_slot_requires_two_recent_normal_samples(self):
        limit = _DownstreamLimit()
        with (
            patch("tenon_runtime.proof._memory_pressure") as pressure,
            patch("tenon_runtime.proof.time.monotonic") as clock,
        ):
            for t, level, expected in [
                (0, 1, False),
                (5, 1, True),
                (10, 2, False),
                (15, 1, False),
                (20, 1, True),
                (25, None, False),
                (30, 1, False),
                (50, 1, False),
                (55, 1, True),
                (60, 4, False),
                (65, 1, False),
                (70, 1, False),
            ]:
                clock.return_value = t
                pressure.return_value = level, None
                limit.sample()
                self.assertEqual(limit.stable, expected, t)

    def test_pressure_requires_new_swap_and_recovers_gradually(self):
        limit = _DownstreamLimit()
        with (
            patch("tenon_runtime.proof._memory_pressure") as pressure,
            patch("tenon_runtime.proof.time.monotonic") as clock,
        ):

            def observe(t, level, swapouts=None):
                pressure.return_value = level, swapouts
                clock.return_value = t
                limit.sample()
                return limit.workers

            self.assertEqual(observe(0, 2, 500), 3)
            self.assertEqual(observe(1, 2, 502), 3)
            self.assertEqual(pressure.call_count, 1)
            self.assertEqual(observe(30, 2, 500), 3)
            self.assertEqual(observe(35, 2, 501), 1)
            self.assertEqual(observe(40, 1), 1)
            self.assertEqual(observe(95, 1), 1)
            self.assertEqual(observe(100, 1), 2)
            self.assertEqual(observe(160, 1), 3)
            self.assertEqual(observe(165, 4), 1)
            self.assertEqual(observe(170, None), 3)

    @patch("tenon_runtime.proof.sys.platform", "darwin")
    def test_system_counters_are_optional(self):
        with patch(
            "tenon_runtime.proof.subprocess.check_output",
            side_effect=[b"2\n", b"Swapins: 4.\nSwapouts: 99.\n", b"2", b"", OSError(), b"???"],
        ):
            self.assertEqual(_memory_pressure(), (2, 99))
            for _ in range(3):
                self.assertEqual(_memory_pressure(), (None, None))
        with patch(
            "tenon_runtime.proof.subprocess.check_output",
            side_effect=[b"1", b"1", b"Swapouts: 121.", b"4", OSError()],
        ):
            self.assertEqual(_memory_pressure(), (1, None))
            self.assertEqual(_memory_pressure(sample_swap=True), (1, 121))
            self.assertEqual(_memory_pressure(sample_swap=True), (4, None))

    def test_closed_chain_and_unproved_sibling(self):
        pending = {"ancestor": ["left", "right"], "left": ["a"], "a": []}
        parents = {"left": ["ancestor"], "a": ["left"]}
        workspaces = dict.fromkeys(pending, "w")

        def schedule(**kw):
            return checkpoint_batch(pending, parents, workspaces, **kw)

        self.assertEqual(schedule(), (["a", "left"], [], ""))
        self.assertEqual(schedule(limit=1)[1:], (["a"], "limit"))
        self.assertEqual(schedule(boundaries={"left"})[1:], (["a", "left"], "scope"))
        self.assertEqual(schedule(flush=True)[1:], (["a", "left"], "idle"))
        parents["a"].append("other")
        self.assertEqual(schedule()[2], "shared")
        workspaces["a"] = "other"
        self.assertEqual(schedule()[0], ["a"])
        pending["a"] = ["left"]
        self.assertEqual(schedule(flush=True)[0], [])


class CheckpointTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        db = self.db = Journal.new(Path(directory.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        p = self.project = ProofProject.prepare(source, db.project)
        p.split("problem", "via mid", [dict(id="mid", statement="mid")])
        p.split("mid", "via leaf", [dict(id="leaf", statement="leaf", kind="leaf")])
        for goal, dep in [("leaf", "Init"), ("mid", "Main.leaf"), ("problem", "Main.mid")]:
            p.declare(
                goal,
                dict(
                    workspace="main",
                    file=f"Main/{goal}.lean",
                    decl=f"Main.{goal}",
                    header=f"import {dep}\ntheorem Main.{goal} : True := by",
                ),
            )
        db.init(
            p,
            source,
            dict(
                max_agents=4,
                max_turns=12,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=90,
                plan="plan.json",
            ),
        )
        self.s = Supervisor(db)
        self.s.project = p
        p.lean_queue = self.s.queue

    def park(self, goal, proof="assumption", *, legacy=False):
        db = self.db
        (job,) = db.assign([dict(goal=goal, workspace="main", agent="prover:" + goal, instruction="compose")])
        ids = self.project.premises(goal)
        db.job(job, "delivered", result=dict(message="candidate", proof=proof))
        if legacy:
            result = dict(
                message="candidate",
                proof=proof,
                premises=ids,
                condition_key=condition_key(self.project.targets, goal, ids),
            )
            db.job(job, "conditional", result=result, premises=ids)
        else:
            self.s._conditional(db.pending()[0], ids)

    def batch(self):
        return self.s._checkpoint(self.s._next(), self.db.conditions())

    def test_chain_above_a_fork_publishes_shared_premise_once(self):
        p = self.project

        def child(key, ty="True"):
            return dict(
                id=key,
                statement=key,
                target=dict(
                    workspace="main",
                    file=f"Main/{key}.lean",
                    decl=f"Main.{key}",
                    header=f"import Init\ntheorem Main.{key} : {ty} := by",
                ),
            )

        p.route("leaf", "combine", [child("lhs"), child("rhs", "True → True")], steps=[])
        p.route("lhs", "derive", [child("shared")], steps=[])
        p.route("rhs", "reuse", ["shared"], steps=[])
        p.route("shared", "seed", [child("seed")], steps=[])
        for goal, proof in [
            ("problem", "exact Main.mid"),
            ("mid", "exact Main.leaf"),
            ("leaf", "exact Main.rhs Main.lhs"),
            ("lhs", "exact Main.shared"),
            ("rhs", "exact fun _ => Main.shared"),
            ("shared", "exact Main.seed"),
        ]:
            self.park(goal, proof)
        self.assertFalse(self.batch()[0])
        p.submit("seed", "trivial")
        jobs, reason = self.batch()
        goals = [j["goal"] for j in jobs]
        self.assertEqual(goals[0], "shared")
        self.assertCountEqual(goals[1:3], ["lhs", "rhs"])
        self.assertEqual(goals[3:], ["leaf", "mid", "problem"])
        self.s._integrate_conditions(jobs, reason)
        stats = review(self.db)["checkpoints"]
        self.assertEqual((stats["attempts"], stats["published"], stats["goals"]), (1, 1, 6))
        self.assertFalse(self.db.conditions() or self.db.pending())
        self.assertEqual(p.accept()["state"], "done")
        ws, _ = Plan.load(p.plan)._resolve("main#problem")
        self.assertTrue({"lhs", "rhs", "shared", "seed"} <= set(ws.closure("problem", actual=True)))

    def test_chain_one_audit_and_independent_acceptance(self):
        self.park("problem")
        self.park("mid")
        self.assertEqual(len(self.db.conditions()), 2)
        self.assertEqual(self.batch()[0], [])
        self.project.submit("leaf", "trivial")
        jobs, _ = self.batch()
        self.assertEqual([j["goal"] for j in jobs], ["mid", "problem"])
        self.assertEqual(self.project.check()["state"], "waiting")
        self.assertFalse((self.db.project / "main/Main/mid.lean").exists())
        self.project._downstream.last = None
        with (
            patch("tenon_runtime.proof._memory_pressure", return_value=(4, None)),
            patch.object(ProofProject, "_verify", autospec=True, side_effect=ProofProject._verify) as verify,
        ):
            self.assertEqual(self.s._advance()["state"], "done")
            self.assertEqual(verify.call_count, 1)
            self.assertEqual(set(verify.call_args.args[2]), {"problem", "mid"})
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='model_request'"))
        self.assertFalse(self.db.conditions() or self.db.pending())
        (event,) = self.db.rows("SELECT data FROM events WHERE kind='checkpoint_verified'")
        self.assertEqual(json.loads(event["data"])["cores"], ["mid", "problem"])
        stats = review(self.db)["checkpoints"]
        self.assertEqual(stats["batches"][0]["downstream"], {"workers": 1, "pressure": 4})
        self.assertEqual(self.project._downstream.workers, 1)
        self.assertEqual(
            (stats["attempts"], stats["published"], stats["goals"], stats["parameterized"]), (1, 1, 2, 2)
        )
        p = ProofProject.open(self.db.project)
        self.assertEqual(p.accept()["state"], "done")
        plan = Plan.load(p.plan)
        ws, _ = plan._resolve("main#problem")
        self.assertTrue(
            {"leaf", "mid", "core:mid", "core:problem"} <= set(ws.closure("problem", actual=True))
        )
        (p.root / "main" / p.targets["mid"]["core"]["file"]).unlink()
        with self.assertRaisesRegex(ProofError, "missing or changed"):
            p.accept()

    def test_failed_parent_does_not_invalidate_sibling_or_child(self):
        self.park("problem", "exact False.elim missing", legacy=True)
        self.park("mid", "exact Main.leaf", legacy=True)
        self.project.submit("leaf", "trivial")
        self.s._integrate_conditions(*self.batch())
        self.assertEqual(self._states(), {"problem": "conditional", "mid": "accepted"})
        self.assertEqual(self.s._limits["main"], 1)
        resumed = Supervisor(self.db)
        resumed._open()
        self.assertEqual(resumed._limits["main"], 1)
        self.assertFalse((self.db.project / "main/Main/problem.lean").exists())
        self.assertEqual(Plan.load(self.project.plan).states["mid"], "done")
        self.s._integrate_conditions(*self.batch())
        self.assertEqual(self._states(), {"problem": "assigned", "mid": "accepted"})
        self.assertEqual(self.s.failures, {"problem": 1})

    def _states(self):
        return {r["goal"]: r["state"] for r in self.db.rows("SELECT goal,state FROM jobs ORDER BY id")}

    def test_caller_failure_preserves_candidates_and_never_reassigns(self):
        # An explicit custom caller must still be required, even on a correct proof.
        self.project.targets["mid"]["check"] = "import Main.mid\nexample : False := Main.mid\n"
        self.project._save()
        self.park("problem", "exact Main.mid", legacy=True)
        self.park("mid", "exact Main.leaf", legacy=True)
        self.project.submit("leaf", "trivial")
        with self.assertRaisesRegex(Halt, "下游调用失败"):
            self.s._integrate_conditions(*self.batch())
        self.assertEqual(self._states(), {"problem": "conditional", "mid": "conditional"})
        self.assertFalse(self.s.failures or self.db.pending())
        self.assertEqual(Plan.load(self.project.plan).states["mid"], "compose")
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='assigned'")), 2)
        self.assertFalse((self.db.project / "main/Main/mid.lean").exists())

    def test_stale_batch_and_interrupted_publication(self):
        self.park("problem", "exact Main.mid", legacy=True)
        self.park("mid", "exact Main.leaf", legacy=True)
        self.project.submit("leaf", "trivial")
        jobs, reason = self.batch()
        with patch.object(self.project, "_inputs", return_value={}):
            self.s._integrate_conditions(jobs, reason)
        self.assertEqual(len(self.db.conditions()), 2)
        with patch.object(ProofProject, "_inputs", side_effect=DependencyError("missing checkout")):
            with self.assertRaisesRegex(Halt, "missing checkout"):
                self.s._integrate_conditions(*self.batch())
        self.assertEqual(len(self.db.conditions()), 2)
        self.assertFalse(self.s.failures)
        self.assertFalse((self.db.project / "main/Main/mid.lean").exists())
        # Interrupt between the workspace transaction and SQL acknowledgement.
        with patch.object(self.db, "frontier", side_effect=RuntimeError("interrupted")):
            with self.s.queue.commit(), self.assertRaisesRegex(RuntimeError, "interrupted"):
                self.s._verify_batch(jobs, reason)
        self.assertEqual(len(self.db.pending()), 2)
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE jobs SET result='{' WHERE goal='mid'")
        with self.db.lock():
            health = inspect_run(self.db, repair=True)
        self.assertTrue(health["ok"], health)
        self.assertEqual(self._states(), {"mid": "accepted", "problem": "applying"})
        self.assertTrue(all(self.s._recover_submission(j) for j in self.db.pending()))
        self.assertEqual(self._states(), {"problem": "accepted", "mid": "accepted"})

    def test_interrupted_before_publish_with_missing_conditions_rechecks_body(self):
        self.park("mid", "exact Main.leaf", legacy=True)
        (job,) = self.db.conditions()
        result = job["result"]
        del result["premises"]
        self.db.job(job, "applying", result=result)
        self.s._submit(self.db.pending()[0], self.s._next())
        (pending,) = self.db.pending()
        self.assertEqual((pending["state"], pending["result"]["proof"]), ("delivered", "exact Main.leaf"))
        self.assertFalse(self.s.failures)
