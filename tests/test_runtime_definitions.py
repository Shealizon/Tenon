"""Independent definition tasks share the plan, writer and real Lean gate."""

import json
from pathlib import Path
import shutil
import tempfile
import unittest

from cases.prepare import small_workspace
from tenon.plan import Plan
from tenon.store import Store
from tenon_runtime.declarations import (
    ProofError,
    conditional_source,
    conditional_supported,
    dynamic_target,
    negative_target,
    signature_refs,
)
from tenon_runtime.lean import LeanTools
from tenon_runtime.proof import ProofProject, UnusedInputs


def target(name, head, imports="Init"):
    return dict(
        workspace="main",
        decl=f"Main.{name}",
        file=f"Main/{name}.lean",
        header="".join(f"import {m}\n" for m in imports.split()) + head + " := by",
    )


class DefinitionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        small_workspace(root / "main", "Main")
        (root / "plan.json").write_text(
            json.dumps(dict(root="root", validation="lean", goals=dict(root=dict(statement="self equality"))))
        )
        self.p = ProofProject(root, "plan.json", "root")
        self.p.workspaces = ["main"]
        self.p._save()
        self.p.split(
            "root",
            "apply reflexivity to the shared value",
            [
                dict(id="value", kind="definition", statement="shared value"),
                dict(id="same", kind="leaf", statement="reflexivity for naturals"),
            ],
        )
        self.same = target("same", "theorem Main.same (n : Nat) : n = n")
        self.value = target("value", "def Main.value : Prop")

    def test_unready_sibling_is_not_silently_assumed_or_inferred_from_comments(self):
        p = self.p
        self.assertEqual(
            signature_refs("import Main.value\n/- Main.x -/\ntheorem Main.same : _root_.Main.y := by"),
            {"Main.y"},
        )
        p.declare("value", self.value)
        with self.assertRaisesRegex(ProofError, "尚未完成的定义 value"):
            p.declare("same", target("same", "theorem Main.same : Main.value"))
        self.assertNotIn("same", p.targets)
        self.assertNotIn("same", ProofProject.open(p.root).targets)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_shared_definition_repaired_on_both_sides_before_negation(self):
        p = self.p
        p.declare("value", self.value)
        p.submit("value", "exact False")
        original = target("same", "theorem Main.same : Main.value")
        p.declare("same", original)
        self.assertIn("import Main.value", p.targets["same"]["header"])
        p.refute("same", "check the opposite")
        other = "same-refutation"
        self.assertIn("import Main.value", p.targets[other]["header"])
        # Reopen a historical pair whose declarations both omit the module.
        p.targets["same"] = dynamic_target(original)
        p.targets[other] = dict(negative_target(p.targets["same"]), refutes="same")
        p._save()
        p = ProofProject.open(p.root)
        before = p.base(other)
        self.assertEqual(p.repair_imports(other), ["Main.value"])
        self.assertNotEqual(before, p.base(other))
        self.assertEqual(p.repair_imports("same"), [])
        self.assertEqual(p.targets[other], dict(negative_target(p.targets["same"]), refutes="same"))
        self.assertFalse(p.refutations())
        p.submit(other, "exact id")
        self.assertIn("same", p.refutations())

    def test_definitions_are_not_propositions_or_placeholders(self):
        p = self.p
        self.assertEqual(p.context("value")["task"]["kind"], "definition")
        self.assertFalse(conditional_supported(self.same, [self.value]))
        self.assertFalse(conditional_supported(self.value, [self.same]))
        with self.assertRaises(ProofError):
            conditional_source(self.same, [self.value], "rfl", audit=True)
        with self.assertRaises(ProofError):
            negative_target(self.value)
        with self.assertRaises(ProofError):
            p.declare("same", self.value)
        with self.assertRaises(ProofError):
            p.declare("value", self.same)
        with self.assertRaises(ProofError):
            dynamic_target(dict(self.same, kind="definition"))
        for header in (
            "def Main.value",
            "def Main.value (n : Nat)",
            "private def Main.value : Nat",
            "def Main.value : Nat := 1\ndef Main.extra : Nat",
        ):
            with self.subTest(header=header), self.assertRaises(ProofError):
                dynamic_target(target("value", header))
        p.declare("value", self.value)
        self.assertEqual(p.targets["value"]["kind"], "definition")
        self.assertEqual(p.context("value")["target"]["kind"], "definition")
        with self.assertRaises(ProofError):
            p.refute("value", "cannot disprove a definition")
        plan = Plan.load(p.plan)
        self.assertEqual(
            plan.draft("value", "main#value", "Main/Value.lean", "Main.value")["kind"], "definition"
        )
        with self.assertRaises(ValueError):
            plan.draft("same", "main#same", "Main/Same.lean", "Main.same", kind="definition")

    def test_shared_definition_gates_only_the_interfaces_that_import_it(self):
        p = self.p
        p.declare("same", self.same)
        p.route(
            "root",
            "compose two steps",
            [
                "same",
                dict(
                    id="other",
                    statement="equality after increment",
                    target=target("other", "theorem Main.other (n : Nat) : n + 1 = n + 1"),
                ),
            ],
            target=target("root", "theorem Main.root (n : Nat) : n = n ∧ n + 1 = n + 1"),
            steps=["apply both facts"],
            reason="use separate interfaces",
        )
        self.assertEqual(p.premises("root"), ["same", "other"])
        p.route(
            "same",
            "use a shared identity",
            [
                dict(
                    id="identity",
                    kind="definition",
                    statement="the identity on naturals",
                    target=target("identity", "def Main.identity (n : Nat) : Nat"),
                )
            ],
            steps=["unfold the identity"],
        )
        self.assertEqual(p.premises("root"), [])
        p.route("other", "reuse the identity", ["identity"], steps=["specialize"])
        p = ProofProject.open(p.root)
        self.assertEqual(p.route_info("identity")["affected"], ["same", "other", "root"])
        for key in ("same", "other"):
            self.assertIn("import Main.identity", p.targets[key]["header"])
        ready = p.next(early=True)["ready"]
        self.assertEqual([(t["id"], t["kind"]) for t in ready], [("identity", "definition")])

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_nested_noncomputable_definition_is_a_real_import_for_early_composition(self):
        p = self.p
        p.split(
            "value",
            "specialize the generic choice",
            [dict(id="pick", kind="definition", statement="choice on nonempty types")],
        )
        p.declare("pick", target("pick", "noncomputable def Main.pick {α : Type} (h : Nonempty α) : α"))
        p.declare("same", self.same)
        self.assertEqual(p.premises("value"), [])
        self.assertEqual(p.premises("root"), [])
        with self.assertRaises(ProofError):
            p.submit("pick", "exact 0")
        self.assertFalse((p.root / "main/Main/pick.lean").exists())
        p.submit("pick", "exact Classical.choice h")
        p.declare("value", target("value", "noncomputable def Main.value (n : Nat) : Nat", "Main.pick"))
        self.assertEqual(p.premises("root"), [])
        proof = "exact Main.pick (α := Nat) ⟨n⟩"
        tools = LeanTools(timeout=45)
        try:
            result = tools.check(p.root / "main", p.targets["value"]["file"], p.draft_text("value", proof))
            self.assertTrue(result["ok"], result)
        finally:
            tools.close()
        with self.assertRaises(UnusedInputs) as rejected:
            p.submit("value", "exact n")
        self.assertEqual(rejected.exception.inputs, ["main#pick"])
        self.assertNotIn("proof", p.load_plan().goals["value"])
        p.submit("value", proof)
        p.declare(
            "root",
            target(
                "root", "theorem Main.root (n : Nat) : Main.value n = Main.value n", "Main.same Main.value"
            ),
        )
        body = "exact Main.same (Main.value n)"
        self.assertEqual(p.premises("root"), ["same"])
        src = p.provisional("root", ["same"], body)
        self.assertIn("import Main.value", src)
        self.assertNotIn("import Main.same", src)
        self.assertNotIn("«Main.value»", src)
        p.check_conditional("root", ["same"], body)
        p = ProofProject.open(p.root)
        p.submit("same", "rfl")
        p.submit("root", body)
        self.assertEqual(p.accept()["state"], "done")
        store = Store(p.root / "main")
        kinds = {node.id: node.kind for node in store.load()[1]}
        self.assertEqual(kinds, dict(pick="definition", value="definition", same="theorem", root="theorem"))
        latest = {row["node_id"]: row for row in store.records("verifications")}
        self.assertEqual(latest["value"]["direct_refs"], ["pick"])
        self.assertEqual(latest["root"]["direct_refs"], ["same", "value"])
        self.assertTrue(all(r["passed"] and not r["has_sorry"] for r in latest.values()))
