"""Exercise publication of independent candidates and parked parents with real Lean."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Halt, Journal


# Both branches use `seed`, so the proof has one shared leaf and a fork.
DAG = dict(
    lhs=[], seed=[], rhs=[], first=["lhs", "seed"], second=["seed", "rhs"], problem=["first", "second"]
)
PAIR = dict(lhs=[], rhs=[], problem=["lhs", "rhs"])


def prepare(home, edges, *, bad=None):
    db = Journal.new(home)
    source = new_input(db.path / "input", "joint publication", None, None, "leanprover/lean4:v4.35.0")
    plan = json.loads(source.read_text())
    for key, children in edges.items():
        plan["goals"][key] = (
            dict(statement=key, kind="claim", children=children, via="compose")
            if children
            else dict(statement=key, kind="leaf")
        )
    source.write_text(json.dumps(plan))
    p = ProofProject.prepare(source, db.project)
    for key, children in edges.items():
        imports = "".join(f"import Main.{child.title()}\n" for child in children) or "import Init\n"
        p.declare(
            key,
            dict(
                workspace="main",
                file=f"Main/{key.title()}.lean",
                decl=f"Main.{key}",
                header=imports + f"theorem Main.{key} : (0 : Nat) = 0 := by",
            ),
        )
    db.init(
        p,
        source,
        dict(
            plan="plan.json",
            max_agents=4,
            lean_slots=2,
            max_turns=12,
            attempts=2,
            codex="disabled",
            timeout=5,
            lean_timeout=120,
            management="layered",
            context_scope="branch",
            fixed=list(edges),
            strategy="hierarchical",
        ),
    )
    db.start()
    runner = Supervisor(db)
    runner._open()
    jobs = db.assign([dict(goal=k, agent=f"prover:{k}", workspace="main", instruction=k) for k in edges])
    p = runner.project
    for job in jobs:
        key = job["goal"]
        deps = edges[key]
        body = f"exact Eq.trans Main.{deps[0]} Main.{deps[1]}" if deps else "rfl"
        if key == bad:
            body = "exact noSuchPublicationLemma"
        db.job(
            job,
            "delivered",
            result=dict(
                proof=body, parts=[], message="candidate", base=p.base(key), premises=deps, revision=None
            ),
        )
    for job in db.pending():
        key = job["goal"]
        if edges[key]:
            runner._conditional(job, p.premises(key))
    return runner


class PublicationTests(unittest.TestCase):
    def start(self, edges=PAIR, *, bad=None):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        # Fix the pressure signal only for the assertions about batch membership.
        pressure = patch("tenon_runtime.proof._memory_pressure", return_value=(1, None))
        pressure.start()
        self.addCleanup(pressure.stop)
        s = prepare(Path(tmp.name).resolve(), edges, bad=bad)
        self.assertCountEqual([j["goal"] for j in s.db.conditions()], [k for k, v in edges.items() if v])
        return s

    def finish(self, s, edges):
        with s.db.lock(), patch.object(s.agents, "turn", side_effect=AssertionError("unexpected model turn")):
            with self.assertRaises(Halt) as stop:
                s._work()
        self.assertEqual(stop.exception.state, "completed", str(stop.exception))
        self.assertFalse(s.db.pending() or s.db.conditions())
        events = s.db.events(limit=1000)
        self.assertCountEqual([e["data"]["goal"] for e in events if e["kind"] == "accepted"], edges)
        self.assertEqual(sum(e["kind"] == "verified" for e in events), 1)
        evidence, _ = Plan.load(s.project.plan)._resolve("main#problem")
        self.assertTrue(set(edges) <= set(evidence.closure("problem", actual=True)))
        return events

    def test_shared_leaf_both_branches_and_root_publish_once(self):
        s = self.start(DAG)
        s._limits["main"] = 8
        events = self.finish(s, DAG)
        (batch,) = [e["data"] for e in events if e["kind"] == "checkpoint_verified"]
        self.assertEqual((batch["reason"], batch["outcome"]), ("ready", "success"))
        self.assertCountEqual(batch["goals"], DAG)
        for key, deps in DAG.items():
            for child in deps:
                self.assertLess(batch["goals"].index(child), batch["goals"].index(key))
        integrated = [e["data"] for e in events if e["kind"] == "integrated"]
        self.assertCountEqual([e["task"] for e in integrated], ["lhs", "seed", "rhs"])
        self.assertEqual({e["call_id"] for e in integrated}, {batch["call_id"]})

    def test_bad_leaf_does_not_demote_parked_proofs_or_reassign_its_siblings(self):
        s = self.start(DAG, bad="seed")
        db = s.db
        parked = {j["id"]: j["result"] for j in db.conditions()}
        good = {j["id"]: j["result"] for j in db.pending() if j["goal"] != "seed"}
        with patch.object(s.agents, "turn", side_effect=AssertionError("unexpected model turn")):
            self.assertTrue(s._integrate_ready(db.pending()))
        self.assertEqual(s.failures, {"seed": 1})
        self.assertEqual({j["id"]: j["result"] for j in db.conditions()}, parked)
        self.assertEqual({j["id"]: j["result"] for j in db.pending() if j["state"] == "delivered"}, good)
        self.assertFalse(db.rows("SELECT id FROM events WHERE kind IN ('accepted','integrated')"))
        self.assertFalse(any((db.project / "main/Main").glob("*.lean")))

    def test_lake_warning_on_good_leaf_does_not_mask_failure_on_second_leaf(self):
        s = self.start(bad="rhs")
        s._limits["main"] = 2
        # Mathlib import warnings mention *every* file, including the valid
        # older sibling. Keep real Lean for the isolated retry.
        failed = ProofError(
            "warning: Main/Lhs.lean: imports Mathlib\n"
            "warning: Main/Rhs.lean: imports Mathlib\n"
            "error: Main/Rhs.lean:3:8: unknown identifier\nerror: build failed"
        )
        with patch.object(s.project, "staged_conditions", side_effect=failed):
            self.assertTrue(s._integrate_ready(s.db.pending()))
        self.assertEqual(s.failures, {"rhs": 1})
        self.assertTrue(any(j["goal"] == "lhs" and j["state"] == "delivered" for j in s.db.pending()))
        self.assertFalse(s.db.rows("SELECT id FROM events WHERE kind IN ('accepted','integrated')"))

    def test_unlocated_error_does_not_grow_batch_after_a_good_isolated_retry(self):
        s = self.start(bad="rhs")
        s._limits["main"] = 2
        with patch.object(s.project, "staged_conditions", side_effect=ProofError("error: build failed")):
            self.assertTrue(s._integrate_ready(s.db.pending()))
        self.assertEqual(s._limits["main"], 1)
        self.assertFalse(s.failures)
        self.assertTrue(s._integrate_ready(s.db.pending()))
        self.assertEqual(s.failures, {"rhs": 1})

    def test_changed_inputs_abort_entire_publication(self):
        s = self.start()
        ws = s.db.project / "main"
        verify = ProofProject._verify

        def change(copy, *args, **kwargs):
            result = verify(copy, *args, **kwargs)
            with s.queue.commit(), (ws / "lakefile.toml").open("a") as stream:
                stream.write("\n# environment changed\n")
            return result

        with patch.object(ProofProject, "_verify", change):
            self.assertTrue(s._integrate_ready(s.db.pending()))
        self.assertFalse(any((ws / "Main").glob("*.lean")))
        self.assertFalse((ws / ".tenon").exists())
        self.assertFalse(s.failures)
        self.assertCountEqual([j["goal"] for j in s.db.pending()], ["lhs", "rhs"])
        self.assertEqual([j["goal"] for j in s.db.conditions()], ["problem"])
        self.assertFalse(s.db.rows("SELECT id FROM events WHERE kind IN ('accepted','integrated')"))

    def test_resume_before_commit_restores_the_mixed_batch(self):
        s = self.start()
        with patch.object(s.project, "staged_conditions", side_effect=Halt("paused", "before publish")):
            with self.assertRaises(Halt):
                s._integrate_ready(s.db.pending())
        self.assertFalse(any((s.db.project / "main/Main").glob("*.lean")))
        self.assertEqual([j["state"] for j in s.db.pending()], ["applying"] * len(PAIR))
        reopened = Supervisor(Journal(s.db.path))
        reopened._open()
        events = self.finish(reopened, PAIR)
        (batch,) = [
            e["data"]
            for e in events
            if e["kind"] == "checkpoint_verified" and e["data"]["outcome"] == "success"
        ]
        self.assertEqual(batch["reason"], "ready")
        self.assertCountEqual(batch["goals"], PAIR)
        self.assertEqual(sum(e["kind"] == "conditional_checking" for e in events), 1)

    def test_resume_between_joint_publication_and_ack(self):
        s = self.start()
        publish = s.project._publish

        def interrupt(*args, **kwargs):
            publish(*args, **kwargs)
            raise Halt("paused", "lost acknowledgement")

        with patch.object(s.project, "_publish", interrupt), self.assertRaises(Halt):
            s._integrate_ready(s.db.pending())
        self.assertEqual([j["state"] for j in s.db.pending()], ["applying"] * len(PAIR))
        reopened = Supervisor(Journal(s.db.path))
        reopened._open()
        with patch.object(ProofProject, "_publish", side_effect=AssertionError("duplicate publication")):
            events = self.finish(reopened, PAIR)
        self.assertCountEqual(
            [e["data"]["task"] for e in events if e["kind"] == "integrated"], ["lhs", "rhs"]
        )
