"""Exercise the layered scheduler and the Lean gate with an offline model peer."""

from collections import defaultdict
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import management_log
from tenon_runtime.state import Journal


def interface(key, kind, signature, statement):
    keyword = "def" if kind == "definition" else "theorem"
    return dict(
        id=key,
        kind=kind,
        statement=statement,
        source="",
        decl="Main." + key,
        header=f"import Init\n{keyword} Main.{key} (n : Nat) : {signature} := by",
    )


def route(goal, child, step, **changes):
    action = dict(
        kind="route",
        goal=goal,
        workspace="main",
        library="Main",
        children=[child],
        via=step,
        steps=[step],
        reuse=[],
        decl="",
        header="",
        instruction="",
        reason="",
    )
    return dict(action, **changes)


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
class ManagerDefinitionsTests(unittest.TestCase):
    def test_recursive_definitions_before_conditional_parent(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        db = Journal.new(Path(temp.name).resolve())
        source = new_input(
            db.path / "input", "Self equality for the derived value", None, None, "leanprover/lean4:v4.35.0"
        )
        p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=16,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        threads = defaultdict(list)
        outputs = dict(
            seed="exact n + 1",
            value="exact Main.seed n",
            same="rfl",
            problem="exact Main.same (Main.value n)",
        )

        def plan(goal, ctx):
            if goal == "problem" and not ctx["task"].get("children"):
                value = interface("value", "definition", "Nat", "The derived successor")
                return route(goal, value, "Establish the value used in the theorem statement")
            if goal == "value" and not ctx["task"].get("children"):
                seed = interface("seed", "definition", "Nat", "The natural successor")
                return route(goal, seed, "Define the derived value using the seed")
            if goal == "problem" and not ctx.get("target"):
                same = interface("same", "claim", "n = n", "Reflexivity on naturals")
                return route(
                    goal,
                    same,
                    "Apply reflexivity to the derived value",
                    reuse=["value"],
                    reason="The definition is now available",
                    decl="Main.problem",
                    header="import Init\ntheorem Main.problem (n : Nat) : Main.value n = Main.value n := by",
                    instruction="Specialize Main.same at Main.value n",
                )
            return dict(kind="dispatch", jobs=[dict(goal=goal, instruction="Use the declared inputs")])

        def client(name, slot, proof, model):
            def turn(prompt, schema, *, thread_id, **options):
                db.thread(name, name, proof=proof)
                payload = json.loads(prompt.splitlines()[-1])
                if proof:
                    ctx = payload["context"]
                    if proof in ("seed", "value"):
                        self.assertEqual(ctx["target"]["kind"], "definition")
                        self.assertFalse(ctx["task"].get("premises"))
                    if proof == "problem":
                        self.assertEqual(ctx["task"]["premises"], ["same"])
                    return name, dict(message="candidate", proof=outputs[proof])
                (goal,) = payload["contexts"]
                self.assertEqual(name, "manager:" + goal)
                if goal == "same":
                    # The lower theorem opens only after its consumer has a checked proof.
                    self.assertEqual([j["goal"] for j in db.conditions()], ["problem"])
                ctx = payload["contexts"][goal]
                threads[goal].append((thread_id, ctx["manager"]["level"]))
                return name, dict(message="plan", action=plan(goal, ctx))

            return SimpleNamespace(turn=turn)

        with db.lock():
            db.start()
            supervisor = Supervisor(db)
            with patch.object(supervisor.agents, "_client", client):
                supervisor.run()
        info = db.info()
        self.assertEqual(info["state"], "completed", info["detail"])
        self.assertFalse(db.pending() or db.conditions())
        self.assertFalse(db.rows("SELECT data FROM events WHERE kind='invalid_action'"))
        self.assertEqual(threads["problem"][:2], [(None, 0), ("manager:problem", 0)])
        self.assertEqual(threads["value"][0], (None, 1))
        self.assertEqual(threads["seed"][0], (None, 2))
        scopes, issues = management_log(db)
        self.assertFalse(issues)
        self.assertEqual({k: scope["status"] for k, scope in scopes.items()}, {k: "done" for k in outputs})
        events = db.rows("SELECT kind,data FROM events WHERE kind IN ('accepted','conditional') ORDER BY id")
        self.assertEqual(
            [(e["kind"], json.loads(e["data"])["goal"]) for e in events],
            [
                ("accepted", "seed"),
                ("accepted", "value"),
                ("conditional", "problem"),
                ("accepted", "same"),
                ("accepted", "problem"),
            ],
        )
        final = Plan.load(p.plan)
        self.assertEqual(final.states["problem"], "done")
        ws, _ = final._resolve("main#problem")
        self.assertEqual(set(ws.closure("problem", actual=True)), set(outputs) | {"core:problem"})
        self.assertEqual({k for k in outputs if ws.nodes[k].kind == "definition"}, {"seed", "value"})
