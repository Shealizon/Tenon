"""Small local Lean fixtures for replacing a refuted premise. No model calls."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.proof import META, ProofError, ProofProject
from tenon_runtime.protocol import new_input


def target(name, ty="True", imports=()):
    prefix = "".join(f"import Main.{module}\n" for module in imports)
    return dict(
        workspace="main",
        file=f"Main/{name}.lean",
        decl=f"Main.{name}",
        header=f"{prefix}import Init\ntheorem Main.{name} : {ty} := by",
    )


class ReplanTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        source = new_input(
            root / "input", "requested items", None, None, "leanprover/lean4:v4.35.0", inventory=True
        )
        data = json.loads(source.read_text())
        data["goals"]["problem"].update(children=["left", "right"], via="deliver both")
        data["goals"].update(
            left=dict(statement="left", children=["bad", "good"], via="initial"),
            right=dict(statement="right", children=["bad"], via="shared"),
            good=dict(statement="keep", kind="leaf"),
            bad=dict(statement="reject", kind="leaf"),
        )
        source.write_text(json.dumps(data))
        self.p = p = ProofProject.prepare(source, root / "project", timeout=60)
        p.declare("bad", target("bad", "False"))
        p.declare("good", target("good"))
        p.declare("left", target("left", "True ∧ True", ("bad", "good")))
        p.declare("right", target("right", imports=("bad",)))
        p.refute("bad", "test")

    def test_unverified_or_injected_history_cannot_retire_a_goal(self):
        p = self.p
        self.assertEqual(p.refutations(), {})
        with self.assertRaises(ProofError):
            p.replan("left", "drop", [])
        plan = Plan.load(p.plan)
        with self.assertRaises(ValueError):
            plan.change(
                "left",
                "extend",
                dict(
                    via="inject",
                    children=[dict(id="extra", statement="extra", retired={"bad": "bad-refutation"})],
                ),
            )
        plan.goals["left"]["retired"] = {"bad": "bad-refutation"}
        with self.assertRaises(ValueError):
            Plan(p.plan, plan.data)

    def test_a_shared_delivery_item_is_never_removed_from_the_inventory(self):
        p = self.p
        Plan.load(p.plan).change(
            "problem", "extend", dict(via="also requested directly", children=["bad"])
        ).save()
        p.submit("bad-refutation", "exact id")
        p.replan("left", "keep the valid input", [])
        p.replan("right", "direct", [])
        with self.assertRaises(ProofError):
            p.replan("problem", "drop the refuted deliverable", [])
        self.assertEqual(p.show()["goals"]["problem"]["children"], ["left", "right", "bad"])
        self.assertEqual([item["id"] for item in p.next()["blocked"]], ["bad"])

    def test_shared_false_premise_replaced_one_route_at_a_time(self):
        p = self.p
        p.submit("bad-refutation", "exact id")
        pair = {"bad": "bad-refutation"}
        self.assertEqual(p.refutations(), pair)
        self.assertEqual(
            {t["id"] for t in p.next(early=True)["ready"] if t["action"] == "replan"}, {"left", "right"}
        )
        with patch.dict(p.targets["bad-refutation"], decl="Main.impostor"):
            self.assertFalse(p.refutations())
        path = p.plan.parent / "main" / p.targets["bad-refutation"]["file"]
        original = path.read_bytes()
        path.write_bytes(original + b"\n-- changed after verification\n")
        self.assertFalse(p.refutations())
        with self.assertRaises(ProofError):
            p.replan("left", "stale evidence", [])
        path.write_bytes(original)
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        for bad in (["bad"], ["bad-refutation"], [dict(id="x", statement="x", proof="main#good")]):
            with self.assertRaises(ProofError):
                p.replan("left", "invalid", bad)
        with patch.object(p, "_save", side_effect=OSError("interrupted")), self.assertRaises(OSError):
            p.replan("right", "retry", [])
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))

        p.replan("left", "use another premise", ["good", dict(id="fresh", statement="new", kind="leaf")])
        plan = Plan.load(p.plan)
        self.assertEqual(plan.goals["left"]["children"], ["good", "fresh"])
        self.assertEqual(plan.goals["left"]["retired"], pair)
        with self.assertRaises(ValueError):
            plan.change("bad", "resume")
        with self.assertRaises(ValueError):
            plan.change("bad-refutation", "bind", "main#bad-refutation")
        self.assertEqual(plan.goals["right"]["children"], ["bad"])
        self.assertIn("import Main.bad", p.targets["right"]["header"])
        self.assertNotIn("Main.bad", p.targets["left"]["check"])
        p = ProofProject.open(p.root)
        p.declare("fresh", target("fresh"))
        self.assertEqual(
            p.targets["left"]["header"], target("left", "True ∧ True", ("fresh", "good"))["header"]
        )
        self.assertEqual(p.refutations(), pair)
        p.replan("right", "direct", [])
        self.assertEqual(p.targets["right"]["header"], target("right")["header"])
        self.assertEqual(Plan.load(p.plan).goals["right"]["kind"], "leaf")
        with self.assertRaises(ProofError):
            p.replan("left", "drop other inputs", [])

        p.submit("good", "exact True.intro")
        p.submit("fresh", "exact True.intro")
        p.submit("left", "exact ⟨Main.good, Main.fresh⟩")
        p.submit("right", "exact True.intro")
        self.assertEqual(p.accept()["state"], "done")
        plan = Plan.load(p.plan)
        self.assertEqual(plan.states["bad"], "blocked")
        self.assertEqual(plan.states["bad-refutation"], "done")
        self.assertEqual(plan.goals["problem"]["children"], ["left", "right"])
        self.assertEqual(set(p.show()["goals"]), {"problem", "left", "right", "good", "fresh"})
