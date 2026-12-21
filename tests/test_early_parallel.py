"""Dynamic auto routes may prove a frozen premise while its parent is composing."""

import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from threading import Event
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal

if __package__:
    from .test_manager_definitions import interface, route
else:
    from test_manager_definitions import interface, route


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
class EarlyParallelTests(unittest.TestCase):
    def test_premise_published_during_parent_turn_is_a_real_import(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        db = Journal.new(Path(temp.name).resolve())
        source = new_input(
            db.path / "input", "Self equality of a successor", None, None, "leanprover/lean4:v4.35.0"
        )
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                management="layered",
                strategy="auto",
                mode="fast",
                context_scope="branch",
                max_agents=4,
                max_turns=12,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        parent_started, child_accepted = Event(), Event()
        publish = db.job

        def record(job, state, *args, **kwargs):
            publish(job, state, *args, **kwargs)
            if job["goal"] == "same" and state == "accepted":
                child_accepted.set()

        def client(name, slot, proof, model):
            def turn(prompt, schema, *, thread_id, **options):
                db.thread(name, name, proof=proof)
                payload = json.loads(prompt.splitlines()[-1])
                if not proof:
                    (goal,) = payload["contexts"]
                    if goal == "problem":
                        child = interface("same", "claim", "n = n", "Reflexivity on naturals")
                        action = route(
                            goal,
                            child,
                            "Apply reflexivity at the successor",
                            decl="Main.problem",
                            header="import Init\ntheorem Main.problem (n : Nat) : n + 1 = n + 1 := by",
                            instruction="Apply Main.same to n + 1",
                        )
                    else:
                        self.assertEqual(goal, "same")
                        action = dict(kind="dispatch", jobs=[dict(goal=goal, instruction="Use reflexivity")])
                    return name, dict(message="plan", action=action)
                # Use the committed journal state as a barrier, never a timing assumption.
                if proof == "problem":
                    self.assertEqual(payload["context"]["task"]["premises"], ["same"])
                    parent_started.set()
                    self.assertTrue(child_accepted.wait(60), "child should publish during the parent turn")
                    body = dict(kind="proof.try_submit", proof="exact Main.same (n + 1)")
                else:
                    self.assertEqual(proof, "same")
                    self.assertTrue(parent_started.wait(15), "parent and child must run concurrently")
                    body = "rfl"
                return name, dict(message="candidate", proof=body)

            return SimpleNamespace(turn=turn)

        with db.lock():
            db.start()
            supervisor = Supervisor(db)
            with patch.object(db, "job", record), patch.object(supervisor.agents, "_client", client):
                supervisor.run()
        info = db.info()
        self.assertEqual(info["state"], "completed", info["detail"])
        self.assertFalse(db.pending() or db.conditions())
        events = db.events(limit=500)
        self.assertIn(
            ("same", "problem"),
            [
                (e["data"].get("goal"), e["data"].get("early_parent"))
                for e in events
                if e["kind"] == "task_ready"
            ],
        )
        self.assertFalse(
            {e["kind"] for e in events}
            & {"conditional_checking", "conditional", "rejected", "invalid_action"}
        )
        self.assertEqual(
            db.rows("SELECT goal,state FROM jobs ORDER BY id"),
            [dict(goal="problem", state="accepted"), dict(goal="same", state="accepted")],
        )
        ws, _ = Plan.load(project.plan)._resolve("main#problem")
        self.assertIn("same", ws.closure("problem", actual=True))
        self.assertEqual(project.check()["state"], "done")
