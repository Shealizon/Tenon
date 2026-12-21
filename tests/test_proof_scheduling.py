"""Exercise the real scheduler and Lean gate. The model transport is local."""

import json
import threading
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from tenon_runtime.cli import parser
from tenon_runtime.parallel import proof_family, proof_groups
from tenon_runtime.runtime import Supervisor

if __package__:
    from . import test_runtime_conditional as conditional
else:
    import test_runtime_conditional as conditional


class SchedulingTests(unittest.TestCase):
    def test_group_is_not_a_proof_dependency(self):
        goals = dict(
            index=dict(kind="group", children=["left", "other"]),
            left=dict(children=["source", "step"]),
            right=dict(children=["source"]),
            root=dict(children=["left", "sibling"]),
            source={},
            step={},
            other={},
            sibling={},
        )
        plan = SimpleNamespace(
            goals=goals,
            items=goals,
            detached=set(),
            premises=lambda k: goals[k].get("children", ()),
            parents=dict(left=["index", "root"], other=["index"], source=["left", "right"]),
        )
        related, preferred = proof_family(plan, "left")
        self.assertEqual(preferred, {"right", "step", "source"})
        self.assertEqual(related, preferred | {"sibling"})
        self.assertEqual(proof_family(plan, "other"), (set(), set()))
        self.assertEqual(proof_family(plan, "other", True)[0], goals.keys() - {"other"})

    def test_shared_inputs_first_but_all_branches_eligible(self):
        tasks = [
            dict(id=k, action="compose", children=["child"], premises=["child"]) for k in ("left", "right")
        ]
        tasks += [
            dict(id="child", action="prove", parents=["left", "right"]),
            dict(id="side", action="prove"),
            dict(id="manual", action="prove"),
        ]
        plan = SimpleNamespace(items={t["id"]: t for t in tasks}, parents={"child": ["left", "right"]})
        groups = proof_groups(tasks, {"left", "right", "child", "side"}, plan)
        self.assertEqual(set(groups), {"left", "right", "child", "side"})
        self.assertEqual({groups[k][0] for k in ("left", "right", "child")}, {"child"})
        self.assertLess(groups["child"][1], groups["side"][1])
        self.assertLess(groups["side"][1], groups["left"][1])

    def test_auto_default_and_explicit_strategies(self):
        args = ["start", "--problem", "test"]
        self.assertEqual(parser().parse_args(args).strategy, "auto")
        for mode in ("direct", "solo", "grouped", "hierarchical"):
            self.assertEqual(parser().parse_args(args + ["--strategy", mode]).strategy, mode)


class WorkloadTests(unittest.TestCase):
    setUp = conditional.ConditionalRuntimeTests.setUp

    def run_case(self, strategy):
        db = self.db
        config = dict(
            db.info()["config"],
            management="layered",
            fixed=list(self.project.targets),
            context_scope="branch",
            strategy=strategy,
        )
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (json.dumps(config),))
        supervisor = Supervisor(db)
        turns = []
        parent_started = threading.Event()

        def client(name, slot, proof, model):
            def reply(prompt, schema, *, thread_id, **options):
                turns.append((proof, thread_id))
                db.thread(name, thread_id or name, proof=proof)
                if proof == "problem":
                    parent_started.set()
                    premises = json.loads(prompt.splitlines()[-1])["context"]["task"].get("premises")
                    self.assertEqual(bool(premises), strategy == "hierarchical")
                elif strategy == "hierarchical":
                    self.assertTrue(parent_started.wait(10), "spare slot cannot wait for reuse")
                return name, dict(message="fixture", proof="rfl" if proof == "child" else "exact Main.seed")

            return SimpleNamespace(turn=reply)

        with db.lock(), patch.object(supervisor.agents, "_client", client):
            db.start()
            supervisor.run()
        self.assertEqual(db.info()["state"], "completed", db.info()["detail"])
        self.assertEqual(self.project.check()["state"], "done")
        events = [e["kind"] for e in db.events()]
        self.assertEqual(events.count("accepted"), 2)
        self.assertIn("verified", events)
        return turns, events

    def test_direct_uses_one_thread_and_waits_for_real_imports(self):
        turns, events = self.run_case("direct")
        self.assertEqual(turns, [("child", None), ("problem", "prover:child")])
        self.assertEqual(events.count("context_reused"), 1)
        self.assertLess(events.index("accepted"), events.index("context_reused"))
        self.assertNotIn("conditional", events)

    def test_parallel_composition_remains_available(self):
        turns, events = self.run_case("hierarchical")
        self.assertCountEqual(turns, [("child", None), ("problem", None)])
        self.assertNotIn("context_reused", events)
