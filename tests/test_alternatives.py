"""Competing answers, one assignment and the ordinary verification pipeline."""

import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from threading import Event
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime.codex import CodexCancelled
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.report import review
from tenon_runtime.runtime import SessionDeferred, Supervisor
from tenon_runtime.state import Journal, RunError, encode


HINT = dict(difficulty="high", priority="critical", alternatives=True, reason="try reflexivity")


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
class Alternatives(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "self equality", None, None, "leanprover/lean4:v4.35.0")
        self.project = project = ProofProject.prepare(source, db.project)
        project.declare(
            "problem",
            dict(
                workspace="main",
                file="Main/Same.lean",
                decl="Main.same",
                header="import Init\ntheorem Main.same : (0 : Nat) = 0 := by",
            ),
        )
        db.init(
            project,
            source,
            dict(
                management="layered",
                strategy="auto",
                context_scope="branch",
                mode="fast",
                max_agents=2,
                max_turns=12,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.job = dict(goal="problem", agent="prover:problem", workspace="main", instruction="try equality")

    def run_case(self, second, other="rfl", *, slow=False):
        db = self.db
        supervisor = Supervisor(db)
        turns, alternatives = [], []
        primary_running, backup_running = Event(), Event()
        explore = supervisor._explore

        def tracked(*args):
            future = explore(*args)
            if future is not None:
                alternatives.append(future)
            return future

        def client(name, slot, proof, model):
            def reply(prompt, schema, **options):
                db.thread(name, name, proof=proof)
                if proof:
                    turns.append(proof)
                    if len(turns) == 1:
                        action = dict(kind="proof.read")
                    elif len(turns) == 2:
                        primary_running.set()
                        self.assertEqual(len(alternatives), 1)
                        if slow:
                            self.assertTrue(backup_running.wait(5))
                        else:
                            alternatives[0].result(timeout=6)
                        action = second
                    else:
                        self.assertEqual(len(turns), 3)
                        action = "rfl"
                    return name, dict(message="primary", proof=action)
                if "action" in schema["properties"]:
                    self.assertFalse(turns)
                    item = dict(goal="problem", instruction="prove it", scheduling=HINT)
                    return name, dict(message="route", action=dict(kind="dispatch", jobs=[item]))
                self.assertEqual(set(schema["properties"]), {"proof", "message"})
                self.assertEqual(name, "manager:problem")
                self.assertTrue(primary_running.wait(5))
                self.assertEqual(len(supervisor.agents.active), 2)
                if slow:
                    backup_running.set()
                    self.assertTrue(options["cancel"].wait(6))
                    raise CodexCancelled("late")
                return name, dict(message="alternate", proof=other)

            return SimpleNamespace(turn=reply)

        with (
            db.lock(),
            patch.object(supervisor, "_explore", tracked),
            patch.object(supervisor.agents, "_client", client),
        ):
            db.start()
            db.state("running")
            supervisor.run()
        self.assertEqual(db.info()["state"], "completed", db.info()["detail"])
        self.assertEqual(db.rows("SELECT goal,state FROM jobs"), [dict(goal="problem", state="accepted")])
        self.assertEqual(len(alternatives), 1)
        alternatives[0].result(timeout=3)
        self.assertEqual(self.project.check()["state"], "done")
        events = db.events(limit=600)
        self.assertEqual(sum(e["kind"] == "verified" for e in events), 1)
        self.assertEqual(
            sum(e["kind"] == "model_request" and bool(e["data"].get("alternative_job")) for e in events), 1
        )
        return turns, [e["data"] for e in events if e["kind"] == "delivered"]

    def test_spare_proposal_is_previewed_then_verified(self):
        turns, deliveries = self.run_case(dict(kind="proof.read"))
        self.assertEqual(len(turns), 2)
        self.assertEqual(deliveries[0]["proposed_by"], "manager:problem")
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='drafts'"))
        perf = review(self.db)["performance"]
        self.assertEqual(perf["calls_by_mode"], dict(fast=4))
        self.assertEqual(
            (perf["alternative_calls"], perf["alternative_selected"], perf["alternative_accepted"]), (1, 1, 1)
        )

    def test_first_candidate_fails_lean_second_runs_without_reassignment(self):
        turns, deliveries = self.run_case("exact False.elim")
        self.assertEqual(len(turns), 2)
        self.assertEqual(len(deliveries), 2)
        self.assertTrue(deliveries[1]["previous_error"])
        self.assertEqual(deliveries[1]["proposed_by"], "manager:problem")

    def test_primary_closes_slow_backup_without_cancelling_publication(self):
        turns, deliveries = self.run_case("rfl", slow=True)
        self.assertEqual(len(turns), 2)
        self.assertEqual(len(deliveries), 1)
        self.assertNotIn("proposed_by", deliveries[0])
        self.assertTrue(self.db.rows("SELECT * FROM events WHERE kind='alternative_skipped'"))

    def test_bad_preview_does_not_replace_primary_draft(self):
        turns, deliveries = self.run_case(
            dict(kind="proof.edit", proof="rfl", check=False), "exact False.elim"
        )
        self.assertEqual(len(turns), 3)
        self.assertNotIn("proposed_by", deliveries[0])
        self.assertEqual(self.db.rows("SELECT proof FROM drafts")[0]["proof"], "rfl")

    def test_budget_reservation_owner_and_restart(self):
        db = self.db
        (job,) = db.assign([self.job])
        supervisor = Supervisor(db)
        name = "manager:problem"

        def request():
            return supervisor.agents.turn(name, "plan", ("body", {}), alternative=job["id"])

        with db.connect(write=True) as conn:
            config = json.loads(conn.execute("SELECT config FROM run").fetchone()[0])
            config["max_turns"] = 1
            conn.execute("UPDATE run SET config=?", (encode(config),))
        with self.assertRaises(RunError):
            request()
        self.assertFalse(db.rows("SELECT * FROM events WHERE kind='model_request'"))
        with db.connect(write=True) as conn:
            config["max_turns"] = 5
            conn.execute("UPDATE run SET config=?", (encode(config),))
        with patch.object(db, "has_messages", return_value=True), self.assertRaises(SessionDeferred):
            request()
        with patch.object(
            supervisor.agents, "_client", return_value=SimpleNamespace(turn=lambda *a, **k: (name, {}))
        ):
            request()
            supervisor = Supervisor(db)
            with self.assertRaises(RunError):
                request()
        self.assertEqual(db.info()["config"]["charged_turns"], 1)

    def test_changed_base_discards_backup_on_failure(self):
        (job,) = self.db.assign([self.job])
        supervisor = Supervisor(self.db)
        supervisor.project = self.project
        job["result"] = dict(proof="bogus", alternative=dict(proof="rfl", base="old-version"))
        supervisor._reject(job, "failure")
        self.assertFalse(self.db.rows("SELECT * FROM events WHERE kind='delivered'"))
