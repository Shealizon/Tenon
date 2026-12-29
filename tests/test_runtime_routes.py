"""Manager route changes in a fresh project, without model calls."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime.proof import META, ProofError, ProofProject, condition_key
from tenon_runtime.protocol import new_input


def target(name, ty="True"):
    return dict(
        workspace="main",
        file=f"Main/{name}.lean",
        decl=f"Main.{name}",
        header=f"import Init\ntheorem Main.{name} : {ty} := by",
    )


def child(name):
    return dict(id=name, statement=name, target=target(name))


class RouteTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        source = new_input(root / "input", "two results", None, None, "leanprover/lean4:v4.35.0")
        self.p = ProofProject.prepare(source, root / "project", timeout=60)
        self.p.route(
            "problem",
            "pair",
            [child("left"), child("right")],
            steps=["first result", "second result"],
            target=target("root", "True ∧ True"),
        )

    def test_route_records_only_explicit_sibling_definitions_in_new_claim_types(self):
        p = self.p
        value = dict(target("value"), header="import Init\ndef Main.value : Prop := by")
        dep = dict(child("value"), kind="definition", target=value)
        p.route(
            "left",
            "use shared definition",
            [dict(child("result"), target=target("result", "Main.value")), dep, child("unrelated")],
            steps=[],
        )
        plan = Plan.load(p.plan)
        self.assertEqual(list(plan.premises("result")), ["value"])
        self.assertFalse(list(plan.premises("unrelated")))
        self.assertIn("import Main.value", p.targets["result"]["header"])
        self.assertNotIn("import Main.value", p.targets["unrelated"]["header"])
        self.assertFalse(p.premises("result"))
        self.assertFalse(p.premises("left"))
        other = dict(child("second"), kind="claim", target=target("second", "Main.value"))
        with self.assertRaisesRegex(ProofError, "尚未完成的定义"):
            p.route("right", "unlisted definition", [other], steps=[])
        self.assertNotIn("second", p.targets)
        p.route("right", "explicit reuse", [other, "value"], steps=[])
        self.assertEqual(list(Plan.load(p.plan).premises("second")), ["value"])
        self.assertNotIn("children", other)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_definition_body_inputs_bind_to_the_child_and_do_not_leak_to_its_parent(self):
        def definition(name, *uses):
            spec = dict(target(name), header=f"import Init\ndef Main.{name} : Nat := by")
            return dict(child(name), kind="definition", target=spec, uses=list(uses))

        p = self.p
        p.route("left", "prepare", [definition("base")], steps=[])
        p.route("right", "compose", [definition("outer", "inner"), definition("inner", "base")], steps=[])
        plan = Plan.load(p.plan)
        self.assertEqual(list(plan.premises("inner")), ["base"])
        self.assertEqual(list(plan.premises("outer")), ["inner"])
        self.assertEqual(list(plan.premises("right")), ["outer", "inner"])
        self.assertIn("import Main.base", p.targets["inner"]["header"])
        self.assertNotIn("import Main.base", p.targets["right"]["header"])
        self.assertIn("import Main.inner", p.targets["outer"]["header"])
        self.assertFalse(p.premises("outer"))
        self.assertFalse(p.premises("inner"))

    def test_child_inputs_reject_cycles_and_nondefinitions_atomically(self):
        p = self.p
        value = dict(
            child("value"),
            kind="definition",
            target=dict(target("value"), header="import Init\ndef Main.value : Nat := by"),
        )
        other = dict(
            child("other"),
            kind="definition",
            uses=["value"],
            target=dict(target("other"), header="import Init\ndef Main.other : Nat := by"),
        )
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        for bad in (
            "other",
            ["other", "other"],
            ["left"],
            ["right"],
            ["value"],
            ["missing"],
            ["other"],
            [None],
        ):
            with self.subTest(uses=bad), self.assertRaises(ProofError):
                p.route("left", "invalid", [dict(value, uses=bad), other], steps=[])
            self.assertEqual((p.plan.read_bytes(), (p.root / META).read_bytes()), before)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_child_can_explicitly_use_a_published_claim_without_giving_it_to_parent(self):
        p = self.p
        lemma = dict(child("caller"), kind="claim", uses=["right"])
        with self.assertRaisesRegex(ProofError, "已核验定理"):
            p.route("left", "premature", [lemma], steps=[])
        self.assertNotIn("caller", p.targets)
        p.submit("right", "trivial")
        before = (p.plan.read_bytes(), (p.root / META).read_bytes())
        definition = dict(
            lemma,
            kind="definition",
            target=dict(target("caller"), header="import Init\ndef Main.caller : Prop := by"),
        )
        with self.assertRaises(ProofError):
            p.route("left", "a definition cannot consume a theorem", [definition], steps=[])
        self.assertEqual((p.plan.read_bytes(), (p.root / META).read_bytes()), before)
        p.route("left", "delegate", [lemma], steps=[])
        self.assertEqual(list(p.load_plan().premises("caller")), ["right"])
        self.assertEqual(list(p.load_plan().premises("left")), ["caller"])
        self.assertIn("import Main.right", p.targets["caller"]["header"])
        self.assertNotIn("import Main.right", p.targets["left"]["header"])
        p.submit("caller", "exact Main.right")
        p.submit("left", "exact Main.caller")
        self.assertEqual(p.load_plan().states["left"], "done")

    def test_reuse_rechecks_blocked_sibling_before_registering_new_edges(self):
        p = self.p
        self.assertNotEqual(p.load_plan().states["right"], "blocked")
        p.block("right", "mismatched interface")
        original = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "right 已受阻"):
            p.route("left", "stale reuse", ["right"], steps=[])
        self.assertEqual(original, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        self.assertNotIn("import Main.right", p.targets["left"]["header"])
        p.resume("right")
        p.route("left", "conditional route", ["right"], steps=[])
        self.assertIn("right", p.load_plan().premises("left"))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_remove_redundant_edge_only_after_an_actual_verified_consumer(self):
        p = self.p
        p.route("left", "reuse", [child("shared")], steps=[])
        p.submit("shared", "trivial")
        source = p.root / "main/Main/shared.lean"
        before = source.read_bytes()
        with self.assertRaisesRegex(ProofError, "保留已绑定"):
            p.route("left", "change", [child("new")], steps=[], reason="otherwise orphaned")
        p.submit("right", "exact Main.shared", reuse=["Main.shared"])
        self.assertFalse(list(p.load_plan().premises("right")))
        p.route("left", "change", [child("nextStep")], steps=[], reason="used by the other branch")
        plan = p.load_plan()
        self.assertEqual(source.read_bytes(), before)
        self.assertEqual(plan.items["shared"]["proof"], "main#shared")
        self.assertIn("shared", plan.projects["main"].closure("right", actual=True))
        self.assertNotIn("import Main.shared", p.targets["left"]["header"])

    def test_narrow_completed_split_keeps_history_and_requires_real_calls(self):
        p = self.p
        p.route("left", "split", [child("needed"), child("unused")], steps=[])
        p.submit("needed", "trivial")
        p.submit("unused", "trivial")
        old = p.load_plan().items["unused"]
        body = p.root / "main/Main/unused.lean"
        previous = body.read_bytes()
        with self.assertRaisesRegex(ProofError, "路线变更原因"):
            p.route("left", "adjust", ["needed"], steps=[])
        change = p.route("left", "adjust", ["needed"], steps=[], reason="only needed is used")
        self.assertEqual(change["detached"], ["unused"])
        plan = p.load_plan()
        self.assertEqual(plan.items["unused"], old)
        self.assertEqual(body.read_bytes(), previous)
        self.assertEqual(plan.items["left"]["routes"][-1]["children"], ["needed", "unused"])
        self.assertNotIn("import Main.unused", p.targets["left"]["header"])
        from tenon_runtime.proof import UnusedInputs

        with self.assertRaises(UnusedInputs) as raised:
            p.submit("left", "trivial")
        self.assertEqual(raised.exception.inputs, ["main#needed"])
        p.submit("left", "exact Main.needed")
        self.assertEqual(p.load_plan().states["left"], "done")

    def test_replan_can_release_a_verified_shared_input_without_orphaning_it(self):
        p = self.p
        p.route("left", "reuse", ["right"], steps=[])
        p.submit("right", "trivial")
        source = p.root / "main/Main/right.lean"
        before = (source.read_bytes(), p.load_plan().items["right"])
        self.assertIn("import Main.right", p.targets["left"]["header"])
        p.route("left", "independent", [], steps=[], reason="incompatible signature")
        plan = p.load_plan()
        self.assertEqual(plan.items["left"]["routes"][-1]["children"], ["right"])
        self.assertEqual(plan.states["right"], "done")
        self.assertEqual((source.read_bytes(), plan.items["right"]), before)
        self.assertNotIn("import Main.right", p.targets["left"]["header"])

    def test_replan_must_retain_shared_inputs_named_in_the_callers_type(self):
        p = self.p
        p.route(
            "left",
            "introduce a caller",
            [dict(child("caller"), target=target("caller", "Main.right = Main.right"))],
            steps=[],
        )
        p.route("caller", "reuse", ["right"], steps=[])
        p.submit("right", "trivial")
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "保留.*right"):
            p.route("caller", "omit", [], steps=[], reason="still used in the type")
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))

    def test_route_reports_all_missing_verified_dependencies_without_mutation(self):
        p = self.p
        p.submit("left", "trivial")
        p.submit("right", "trivial")
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "left、right"):
            p.route("problem", "direct", [], steps=[], reason="omit both")
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_fixed_child_decomposes_after_parent_preview_and_reuses_shared_goal(self):
        p = self.p
        self.assertEqual(p.premises("problem"), ["left", "right"])
        proof = "exact ⟨Main.left, Main.right⟩"
        p.check_conditional("problem", ["left", "right"], proof)
        original = condition_key(p.targets, "problem", ["left", "right"])
        p.route("left", "use common", [child("common")], steps=["call common"])
        p.route("right", "reuse", ["common"], steps=["call common"])
        self.assertEqual(set(p.route_info("common")["affected"]), {"left", "right", "problem"})
        stay = p.targets["right"].copy(), p.targets["problem"].copy()
        change = p.route("left", "fresh", [child("fresh")], steps=["call fresh"], reason="new approach")
        self.assertEqual(change["version"], 2)
        self.assertEqual(
            change["routes"],
            [
                dict(
                    version=1,
                    via="use common",
                    steps=["call common"],
                    children=["common"],
                    reason="new approach",
                )
            ],
        )
        self.assertEqual(change["removed"], ["common"])
        self.assertEqual(change["detached"], [])
        self.assertEqual(change["descendants"], ["fresh"])
        self.assertEqual(change["affected"], ["problem"])
        p = ProofProject.open(p.root)
        self.assertEqual(p.route_info("left")["steps"], ["call fresh"])
        self.assertEqual(p.route_info("common")["affected"], ["right", "problem"])
        self.assertEqual(stay, (p.targets["right"], p.targets["problem"]))
        self.assertIn("import Main.fresh", p.targets["left"]["header"])
        self.assertNotIn("Main.common", p.targets["left"]["header"])
        self.assertEqual(original, condition_key(p.targets, "problem", ["left", "right"]))
        p.check_conditional("problem", ["left", "right"], proof)
        p.submit("common", "exact True.intro")
        p.submit("fresh", "exact True.intro")
        with self.assertRaises(ProofError):
            p.route("left", "drop verified", [], steps=[], reason="bypass")
        p.submit("left", "exact Main.fresh")
        self.assertEqual(p.premises("problem"), ["right"])
        preview = p.provisional("problem", ["right"], proof)
        self.assertIn("import Main.left", preview)
        self.assertNotIn("«Main.left»", preview)
        self.assertIn("«Main.right»", preview)
        p.check_conditional("problem", ["right"], proof)
        p.submit("right", "exact Main.common")
        p.submit("problem", proof)
        self.assertEqual(p.accept()["state"], "done")

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_deeper_definition_is_imported_before_parent_preview(self):
        p = self.p
        p.route(
            "problem",
            "specialize",
            [dict(child("special"), target=target("special", "Main.value")), "right"],
            steps=["use special"],
            reason="new interface",
        )
        value = dict(target("value"), header="import Init\ndef Main.value : Prop := by")
        p.route(
            "special",
            "unfold",
            [dict(id="value", kind="definition", statement="value", target=value)],
            steps=["unfold value"],
        )
        self.assertEqual(p.premises("problem"), [])
        p.submit("value", "exact True")
        self.assertEqual(p.premises("problem"), ["special", "right"])
        proof = "exact ⟨Main.special, Main.right⟩"
        code = p.provisional("problem", ["special", "right"], proof, audit=True)
        self.assertIn("import Main.value", code)
        self.assertNotIn("import Main.special", code)
        p.check_conditional("problem", ["special", "right"], proof)

    def test_legacy_split_and_declare_and_detaching_a_whole_branch(self):
        p = self.p
        p.split("left", "use intermediate", [dict(id="middle", statement="intermediate")])
        p.declare("middle", target("middle"))
        self.assertIn("import Main.middle", p.targets["left"]["header"])
        p.route("middle", "use nested", [child("nested"), "right"], steps=[])
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "nested"):
            p.route("left", "direct", [], steps=["close"], reason="abandon branch", protected={"nested"})
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        change = p.route("left", "direct", [], steps=["close"], reason="abandon branch", protected={"right"})
        self.assertEqual(change["removed"], ["middle"])
        self.assertEqual(change["detached"], ["middle", "nested"])
        self.assertNotIn("Main.middle", p.targets["left"]["header"])
        self.assertEqual(set(p.show()["goals"]), {"left", "right", "problem"})
        self.assertEqual(p.route_info("right")["affected"], ["problem"])
        plan = Plan.load(p.plan)
        self.assertIn("nested", plan.goals)
        self.assertEqual(plan.detached, {"middle", "nested"})
        with self.assertRaises(ValueError):
            plan.change("middle", "block", "old task")
        with self.assertRaises(ProofError):
            p.route("middle", "stale", [], steps=[], reason="stale")

    def test_every_invalid_batch_rolls_back_all_three_views(self):
        p = self.p

        def views():
            return p.plan.read_bytes(), (p.root / META).read_bytes(), dict(p.targets)

        before = views()
        for args in (
            dict(children=["problem"]),
            dict(children=[dict(child("x"), proof="main#y")]),
            dict(children=[child("x"), dict(child("y"), target=target("x"))]),
            dict(children=[child("x")], target=target("left", "False")),
            dict(children=[dict(child("x"), kind="definition")]),
            dict(children=[dict(child("x"), kind="group")]),
        ):
            with self.subTest(args=args), self.assertRaises(ProofError):
                p.route("left", "invalid", steps=[], **args)
            self.assertEqual(views(), before)
        with patch.object(p, "_save", side_effect=OSError("interrupted")), self.assertRaises(OSError):
            p.route("left", "interrupted", [child("new")], steps=[])
        self.assertEqual(views(), before)
        with self.assertRaises(ProofError):
            p.route("problem", "no reason", ["right"], steps=[])
        self.assertEqual(views(), before)
