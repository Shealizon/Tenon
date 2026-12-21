"""Exercise the real scheduler, database and Lean gate with an offline model peer."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.codex import _matches
from tenon_runtime.monitor_library import Library
from tenon_runtime.proof import ProofError, ProofProject, condition_key
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal


class ConditionalRuntimeTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = db = Journal.new(Path(tmp.name).resolve())
        source = new_input(db.path / "input", "parent", None, None, "leanprover/lean4:v4.35.0")
        self.project = p = ProofProject.prepare(source, db.project)
        p.split("problem", "use the child", [dict(id="child", kind="leaf", statement="child")])
        self.child = dict(
            workspace="main",
            file="Main/Seed.lean",
            decl="Main.seed",
            header="import Init\ntheorem Main.seed : (0 : Nat) = 0 := by",
        )
        p.declare("child", self.child)
        p.declare(
            "problem",
            dict(
                workspace="main",
                file="Main/Parent.lean",
                decl="Main.parent",
                header="import Main.Seed\ntheorem Main.parent : (0 : Nat) = 0 := by",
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
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.parent_turns = []

    def drive(self, *, first="exact Main.seed", child="rfl", pause=False, resume_parked=False):
        # Only the transport is mocked. Coordinate by committed state, not elapsed time.
        db = Journal(self.db.path)
        child_started, parked = Event(), Event()
        if resume_parked:
            self.assertEqual([j["goal"] for j in db.conditions()], ["problem"])
            parked.set()
        original = db.job

        def job(record, state, *args, **kwargs):
            original(record, state, *args, **kwargs)
            if state == "conditional":
                if pause:
                    db.control("pause")
                parked.set()

        def client(name, slot, proof, model):
            def reply(prompt, schema, *, thread_id, **options):
                db.thread(name, name, proof=proof)
                if not proof:
                    self.assertEqual(name, "director")
                    jobs = [dict(goal=k, instruction="use interfaces") for k in ("problem", "child")]
                    return name, dict(message="dispatch", action=dict(kind="dispatch", jobs=jobs))
                if proof == "child":
                    self.assertFalse(
                        _matches(
                            dict(message="candidate", proof=dict(kind="proof.try_submit", proof="rfl")),
                            schema,
                        )
                    )
                    child_started.set()
                    self.assertTrue(parked.wait(15), "parent should pass before child returns")
                    supervisor.control.checkpoint()
                    body = child
                else:
                    self.assertEqual(proof, "problem")
                    self.assertTrue(child_started.wait(15), "parent and child must run in parallel")
                    self.parent_turns.append((name, thread_id, json.loads(prompt.splitlines()[-1])))
                    body = first if len(self.parent_turns) == 1 else "exact Main.seed"
                    if isinstance(body, dict):
                        self.assertTrue(_matches(dict(message="candidate", proof=body), schema))
                        self.assertFalse(_matches(dict(message="forged", proof=dict(body, core={})), schema))
                return name, dict(message="candidate", proof=body)

            return SimpleNamespace(turn=reply)

        with db.lock():
            db.start()
            supervisor = Supervisor(db)
            with patch.object(db, "job", job), patch.object(supervisor.agents, "_client", client):
                supervisor.run()
        info = db.info()
        expected = "paused" if pause else ("completed" if child else "blocked")
        self.assertEqual(info["state"], expected, info["detail"])
        self.assertTrue(parked.is_set())
        if expected == "completed":
            self.assertFalse(db.pending() or db.conditions())
            evidence, _ = Plan.load(self.project.plan)._resolve("main#problem")
            self.assertIn("child", evidence.closure("problem", actual=True))
            self.assertEqual(self.project.check()["state"], "done")

    def test_exhausted_child_does_not_redispatch_a_parked_parent(self):
        self.drive(child="")
        self.assertEqual(len(self.db.conditions()), 1)
        self.assertEqual(
            self.db.rows("SELECT agent FROM events WHERE kind='model_request' AND agent='director'"),
            [dict(agent="director")],
        )
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='invalid_action'"))

    def test_try_submit_saves_then_audits_once_and_resumes_at_publication(self):
        with patch("tenon_runtime.lean.LeanTools.check", side_effect=AssertionError("unexpected LSP")):
            self.drive(first=dict(kind="proof.try_submit", proof="exact Main.seed"), pause=True)
            (parked,) = self.db.conditions()
            (saved,) = self.db.rows("SELECT revision,proof,base FROM drafts WHERE task='problem'")
            self.assertEqual(saved, {key: parked["result"][key] for key in saved})
            self.assertEqual(saved["revision"], 1)
            self.assertTrue(parked["result"]["condition_key"])
            events = [e for e in self.db.events() if e["data"].get("job") == parked["id"]]
            self.assertTrue(next(e for e in events if e["kind"] == "delivered")["data"]["try_submit"])
            audit = next(e for e in events if e["kind"] == "conditional")["data"]
            self.assertGreater(audit["lean_hold_ms"], 0)
            self.assertEqual(audit["lean_ahead"], 0)
            self.assertFalse(any(e["kind"] == "accepted" for e in events))
            self.drive(resume_parked=True)
        self.assertEqual(len(self.parent_turns), 1)
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='conditional_checking'")), 1)

    def test_try_submit_rejects_unused_premise_and_retries_original_thread(self):
        with patch("tenon_runtime.lean.LeanTools.check", side_effect=AssertionError("unexpected LSP")):
            self.drive(first=dict(kind="proof.try_submit", proof="rfl"))
        first, retry = self.parent_turns
        self.assertEqual(retry[:2], (first[0], first[0]))
        # The rejected text is identical to the current draft. It must
        # remain available verbatim once, alongside the failing diagnostic.
        self.assertEqual(retry[2]["context"]["draft"]["proof"], "rfl")
        self.assertFalse(retry[2]["previous"])
        self.assertTrue(retry[2]["diagnostics"])
        self.assertEqual(retry[2]["context"]["draft"]["revision"], 1)
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='rejected'")), 1)

    def test_child_commits_while_parent_is_composing_its_first_edit(self):
        self.child_commits_during("proof.edit")

    def test_try_submit_rechecks_with_real_import_if_child_was_published(self):
        self.child_commits_during("proof.try_submit")
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='conditional_checking'"))

    def child_commits_during(self, action):
        supervisor = Supervisor(self.db)
        supervisor.project = self.project
        (job,) = self.db.assign(
            [dict(agent="prover:problem", goal="problem", workspace="main", instruction="use the child")]
        )
        before = self.project.base("problem")
        steps = iter((action, "proof.read", "proof.submit") if action == "proof.edit" else (action,))

        def respond(name, task, request, **kwargs):
            step = next(steps)
            payload = json.loads(request[0].splitlines()[-1])
            if step == action:
                self.assertEqual(payload["context"]["task"]["premises"], ["child"])
                self.project.submit("child", "rfl")
                self.assertNotEqual(before, self.project.base("problem"))
                return dict(message="edit", proof=dict(kind=step, proof="exact Main.seed"))
            saved = payload["tool_result"]["result"]
            self.assertEqual(saved["base"], self.project.base("problem"))
            self.assertEqual(saved["revision"], 1)
            return dict(message=step, proof=dict(kind=step))

        with patch.object(supervisor.agents, "turn", side_effect=respond):
            supervisor._propose(job)
        self.assertTrue(supervisor._integrate_ready(self.db.pending()))
        self.assertEqual(self.project.check()["state"], "done")
        self.assertFalse(self.db.pending() or self.db.conditions())

    def test_delayed_child_pause_and_changed_signature_recheck_without_new_parent_turn(self):
        self.drive(pause=True)
        (parked,) = self.db.conditions()
        self.assertEqual(parked["result"]["premises"], ["child"])
        self.assertEqual([j["goal"] for j in self.db.pending()], ["child"])
        self.assertFalse((self.db.project / "main/Main/Parent.lean").exists())
        library = Library(self.db.path.parent.parent)
        block = next(b for b in library.read(self.db.id)["blocks"] if b["name"] == "Main.parent")
        self.assertEqual(block["status"], "conditional")
        self.assertIn("«Main.seed»", library.read(self.db.id, block["id"])["code"])
        self.assertEqual(self.project.check()["state"], "waiting")
        # Simulate replacing an unpublished child with a definitionally equal interface.
        p = self.project
        p.release_reservations({"child": p.targets["child"]})
        p.declare("child", dict(self.child, header="import Init\ntheorem Main.seed : Nat.zero = 0 := by"))
        self.assertNotEqual(condition_key(p.targets, "problem", ["child"]), parked["result"]["condition_key"])
        self.drive()
        self.assertEqual(len(self.parent_turns), 1)
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='conditional'")), 2)
        self.assertEqual(
            self.db.rows("SELECT goal FROM jobs WHERE state='accepted' ORDER BY goal"),
            [dict(goal="child"), dict(goal="problem")],
        )

    def test_real_import_failure_retries_only_original_parent_and_carries_diagnostic(self):
        # Legacy parked candidates have no core. A tactic that only works on
        # local assumptions must still receive the actual import diagnostic.
        with patch("tenon_runtime.conditional.prepare", return_value=None):
            self.drive(first="assumption")
        first, retry = self.parent_turns
        self.assertIsNone(first[1])
        self.assertEqual(retry[:2], (first[0], first[0]))
        self.assertEqual(retry[2]["previous"], "assumption")
        self.assertIn("assumption", retry[2]["diagnostics"])
        self.assertFalse(retry[2]["context"]["task"].get("premises"))
        self.assertEqual(
            self.db.rows("SELECT goal,state FROM jobs ORDER BY id"),
            [
                dict(goal="problem", state="rejected"),
                dict(goal="child", state="accepted"),
                dict(goal="problem", state="accepted"),
            ],
        )

    def test_only_a_verified_negation_retires_the_route_and_invalidates_the_parent(self):
        p, db = self.project, self.db
        p.release_reservations({"child": p.targets["child"]})
        p.declare("child", dict(self.child, header="import Init\ntheorem Main.seed : False := by"))
        supervisor = Supervisor(db)
        supervisor.project = p
        (job,) = db.assign(
            [dict(goal="problem", workspace="main", agent="prover:problem", instruction="use child")]
        )
        db.job(job, "delivered", result=dict(message="candidate", proof="exact Main.seed.elim"))
        supervisor._conditional(db.pending()[0], ["child"])
        self.assertEqual(len(db.conditions()), 1)
        p.refute("child", "check its negation")
        self.assertFalse(supervisor._refresh_conditions(supervisor._next(), db.conditions()))
        with self.assertRaises(ProofError):
            p.replan("problem", "premature", [])
        p.submit("child-refutation", "exact id")
        report = supervisor._next()
        self.assertEqual(report["refuted"], {"child": "child-refutation"})
        self.assertTrue(supervisor._refresh_conditions(report, db.conditions()))
        self.assertFalse(db.conditions() or db.pending())
        self.assertEqual(db.rows("SELECT state FROM jobs"), [dict(state="invalidated")])
        with supervisor._session("director:problem") as planner:
            planner.call("plan.replan", task="problem", via="prove directly", children=[])
        self.assertNotIn("import Main.Seed", p.targets["problem"]["header"])
        self.assertEqual(p.check()["state"], "prove")
        p.submit("problem", "rfl")
        self.assertEqual(p.check()["state"], "done")
