"""Frozen declaration checks, preview diagnostics and old planning imports."""

from pathlib import Path
import shutil
import tempfile
import unittest

from tenon_runtime.declarations import (
    ProofError,
    block_file,
    check_signature,
    conditional_location,
    conditional_source,
    conditional_supported,
    dynamic_target,
    generated_caller,
    module_imports,
    module_name,
    with_notation_scopes,
)
from tenon_runtime.proof import META, ProofProject, preview_imports
from tenon_runtime.protocol import new_input


def claim(name, signature=": True", imports="Init"):
    prefix = "".join(f"import {m}\n" for m in imports.split())
    return dict(
        workspace="main",
        file=f"Main/{name}.lean",
        decl=f"Main.{name}",
        header=f"{prefix}theorem Main.{name} {signature} := by",
    )


def locate(text, token):
    pos = text.index(token)
    return text.count("\n", 0, pos) + 1, pos - text.rfind("\n", 0, pos)


class PreviewTests(unittest.TestCase):
    def test_notation_scopes_keep_the_statement_and_custom_callers(self):
        signature = "(f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) (x : ℝ≥0∞) : x = x"
        target = dynamic_target(claim("smooth", signature, "Mathlib"))
        updated = with_notation_scopes(target)
        self.assertIn("open scoped ContDiff ENNReal\n", updated["header"])
        self.assertTrue(updated["header"].endswith("theorem Main.smooth " + signature + " := by"))
        self.assertTrue(generated_caller(updated))
        self.assertIs(with_notation_scopes(updated), updated)
        custom = dict(target, check=target["check"] + "\n#check Main.smooth")
        self.assertIs(with_notation_scopes(custom), custom)

    def test_neighborhood_notation_in_narrow_mathlib_import(self):
        sig = "(f : ℕ → ℝ) : Tendsto f atTop (𝓝 0)"
        target = dynamic_target(claim("limit", sig, "Mathlib.MeasureTheory.Integral.DominatedConvergence"))
        updated = with_notation_scopes(target)
        for field in ("header", "check"):
            self.assertIn("open Filter\nopen scoped Topology\n", updated[field])
            self.assertIn("Tendsto f atTop (𝓝 0)", updated[field])
        self.assertIs(with_notation_scopes(updated), updated)
        custom = dict(target, check=target["check"] + "\n#check Main.limit")
        self.assertIs(with_notation_scopes(custom), custom)

    def test_generated_pseudometrizable_binder_uses_its_mathlib_namespace(self):
        sig = "{E : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E] : True"
        target = dynamic_target(claim("space", sig, "Mathlib"))
        updated = with_notation_scopes(target)
        self.assertIn("[TopologicalSpace.PseudoMetrizableSpace E]", updated["header"])
        self.assertTrue(generated_caller(updated))
        self.assertIs(with_notation_scopes(updated), updated)

    def test_only_generated_dependent_instances_and_no_extra_hypotheses(self):
        sig = "{E : Type*} [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] : 𝓝 (0:E) = 𝓝 0"
        target = dynamic_target(claim("borel", sig, "Mathlib"))
        updated = with_notation_scopes(target)
        self.assertIn(
            sig.replace("[BorelSpace E] [NormedAddCommGroup E]", "[NormedAddCommGroup E] [BorelSpace E]"),
            updated["header"],
        )
        self.assertTrue(generated_caller(updated))
        self.assertFalse(conditional_supported(target, [updated]))
        self.assertIs(with_notation_scopes(updated), updated)
        for prior in ("[TopologicalSpace E]", "[top : TopologicalSpace E]"):
            with self.subTest(prior=prior):
                original = sig.replace("[MeasurableSpace E]", f"{prior} [MeasurableSpace E]")
                explicit = dynamic_target(claim("borel", original, "Mathlib"))
                self.assertIn(original, with_notation_scopes(explicit)["header"])

    def test_admitted_proof_is_not_an_interface_error(self):
        from tenon_runtime.session import _interface_error

        error = dict(severity="error", message="declaration uses `sorry`", line=2)
        result = _interface_error(None, "x", {}, [], "", 3, dict(diagnostics=[error]))
        self.assertIsNone(result)

    def test_trace_lean_position_through_multiline_binders_and_quantifiers(self):
        root = claim("result", ": True ∧ False", "Main.one Main.two")
        first = claim("one", "(x : Nat) : x = x")
        second = claim(
            "two", "{α : Type} \n   [Inhabited α]\n   : ∃ ṽ : α,\n    ṽ = default", "Init Main.missing"
        )
        args = root, [first, second]
        text = conditional_source(*args, "skip")
        for token, item in [
            ("True ∧ False", root),
            ("x = x", first),
            ("Inhabited", second),
            ("ṽ :", second),
            ("ṽ = default", second),
        ]:
            loc = conditional_location(*args, *locate(text, token))
            self.assertEqual(loc["decl"], item["decl"])
            self.assertEqual((loc["source_line"], loc["source_column"]), locate(item["header"], token))
            self.assertIn(token, loc["excerpt"])
        self.assertEqual(
            conditional_location(*args, 1, 1, module="Main.missing")["imported_by"], ["Main.two"]
        )
        self.assertEqual(conditional_location(*args, 1, 1, expected="stale"), {})
        self.assertEqual(conditional_location(*args, *locate(text, "skip")), {})
        self.assertEqual(conditional_location(root, [], 3, 1)["decl"], "Main.result")

    def test_filter_old_project_imports_only(self):
        targets = dict(
            result=claim("result", imports="Main.child"),
            other=claim("other"),
            child=claim("child", imports="Init Main.old Main.other Main.value Main.done Ext"),
            old=claim("old"),
            value=dict(claim("value"), kind="definition"),
            done=claim("done"),
        )
        goals = {key: {} for key in targets}
        goals["result"]["children"] = ["child"]
        goals["done"]["proof"] = "main#done"
        args = preview_imports(targets, goals, "result")
        self.assertEqual(args["omitted"], {"Main.child", "Main.old", "Main.other"})
        text = conditional_source(targets["result"], [targets["child"]], "exact Main.child", **args)
        self.assertEqual(module_imports(text), {"Init", "Main.value", "Main.done", "Ext"})
        targets["child"] = claim("child", ": Main.old = Main.old", "Main.old")
        self.assertNotIn("Main.old", preview_imports(targets, goals, "result")["omitted"])

    def test_quoted_identifiers_and_delimiters_in_strings(self):
        check_signature(claim("one", '(«ṽ» : String) : «ṽ» = "Ṽ("'))
        check_signature(claim("nested", "(h : ∀ n : Nat, n = n) : ∃ f : Nat → Nat, ∀ n, f n = n"))

    def test_proof_constant_in_another_type_requires_the_real_import(self):
        root = claim("result", ": Main.one = Main.one", "Main.one")
        self.assertFalse(conditional_supported(root, [claim("one")]))


class RegistrationTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name).resolve()
        source = new_input(root / "input", "parent", None, None, "leanprover/lean4:v4.35.0")
        self.p = ProofProject.prepare(source, root / "project")

    @staticmethod
    def block(name, imports="Init", library="main"):
        return dict(claim(name, imports=imports), file=block_file(library, "Main." + name))

    def test_basic_template_removes_only_the_unavailable_umbrella_import(self):
        p = self.p
        target = self.block("result", "Main.even Mathlib", "Main")
        signature = "(n k : Nat) : 2 ∣ n * (n + (2*k + 1))"
        target["header"] = target["header"].replace(": True", signature)
        p.declare("problem", target)
        fixed = p.targets["problem"]
        self.assertIn(signature, fixed["header"])
        self.assertTrue(generated_caller(fixed))
        for field in ("header", "check"):
            self.assertIn("Main.even", module_imports(fixed[field]))
            self.assertNotIn("Mathlib", module_imports(fixed[field]))
        self.assertFalse(p.repair_interfaces())

    def test_basic_repair_never_changes_binders_or_reinterprets_an_unknown_type(self):
        p = self.p
        for ty in ("(n : ℕ) : n = n", "(n : Scalar) : n = n", "(n : Nat) : n = k", ": Real.sqrt 2 > 0"):
            target = self.block("result", "Main.even Mathlib", "Main")
            target["header"] = target["header"].replace(": True", ty)
            with self.subTest(ty=ty), self.assertRaisesRegex(ProofError, "未配置 Mathlib"):
                p.declare("problem", target)
            self.assertFalse(ProofProject.open(p.root).targets)
        p.targets["problem"] = dynamic_target(target)
        p._save()
        before = (p.root / META).read_bytes()
        self.assertFalse(p.repair_interfaces())
        self.assertEqual((p.root / META).read_bytes(), before)

    def test_mathlib_import_survives_custom_workspace_or_caller_and_fixed_target(self):
        p = self.p
        root = p.root / "main"
        target = dynamic_target(self.block("result", "Main.even Mathlib", "Main"))
        p.targets["problem"] = target
        p._save()
        self.assertFalse(p.repair_interfaces(fixed={"problem"}))
        for name, text in [
            ("lake-manifest.json", '{"packages":[{"name":"mathlib"}]}'),
            ("lakefile.lean", "-- custom"),
            ("Mathlib.lean", "import Init"),
        ]:
            with self.subTest(name=name):
                (root / name).write_text(text)
                self.assertFalse(p.repair_interfaces())
                (root / name).unlink()
        p.targets["problem"] = dict(target, check=target["check"] + "\n#check Main.result")
        p._save()
        self.assertFalse(p.repair_interfaces())
        p.targets["problem"] = target
        p._save()
        self.assertIn("problem", p.repair_interfaces())
        self.assertFalse(p.repair_interfaces())

    def test_basic_preset_does_not_silently_drop_a_specific_mathlib_module(self):
        p = self.p
        target = self.block("result", "Main.even Mathlib.Data.Nat.Basic", "Main")
        for imports in ({}, {"files": {}, "public": {}}):
            p.imports = imports
            with self.assertRaisesRegex(ProofError, "未配置 Mathlib"):
                p.declare("problem", target)
            self.assertFalse(ProofProject.open(p.root).targets)

    def test_route_corrects_search_scopes_and_generated_callers(self):
        from tenon_runtime import conditional

        (self.p.root / "main/lake-manifest.json").write_text('{"packages":[{"name":"mathlib"}]}')
        child = self.block("child", library="mathlib")
        parent = self.block("parent", module_name(child["file"]) + " Mathlib.External", "project")
        self.p.route(
            "problem",
            "use child",
            [dict(id="child", statement="child", target=child)],
            steps=[],
            target=parent,
        )
        for target in self.p.targets.values():
            self.assertEqual(target["file"], block_file("Main", target["decl"]))
            self.assertTrue(generated_caller(target))
        parent, child = self.p.targets["problem"], self.p.targets["child"]
        for field in ("header", "check"):
            self.assertIn("import " + module_name(child["file"]), parent[field])
            self.assertIn("import Mathlib.External", parent[field])
        core = conditional.prepare(parent, [child], "exact Main.child")
        self.assertTrue(core.part["file"].startswith("Main/TenonCore"))
        self.assertFalse(self.p.repair_interfaces())

    def test_old_checkpoint_corrects_only_unpublished_generated_interfaces(self):
        p = self.p
        p.split("problem", "use child", [dict(id="child", kind="leaf", statement="child")])
        child = dynamic_target(self.block("child", library="mathlib"))
        parent = dynamic_target(self.block("parent", module_name(child["file"]), "Main"))
        p.targets = dict(problem=parent, child=child)
        p._save()
        self.assertFalse(p.repair_interfaces(fixed={"child"}))
        self.assertFalse(p.repair_interfaces(fixed={"problem"}))
        self.assertEqual(set(p.repair_interfaces()), {"problem", "child"})
        restored = ProofProject.open(p.root)
        self.assertFalse(restored.repair_interfaces())
        self.assertEqual(restored.targets["child"], dynamic_target(self.block("child", library="Main")))
        self.assertTrue(generated_caller(restored.targets["problem"]))
        self.assertNotIn("mathlib.Block", restored.targets["problem"]["header"])

    def test_multiple_libraries_require_an_actual_library_name(self):
        with (self.p.root / "main/lakefile.toml").open("a") as config:
            config.write('\n[[lean_lib]]\nname = "Second"\n')
        with self.assertRaisesRegex(ProofError, "Main、Second"):
            self.p.declare("problem", self.block("parent", library="project"))
        self.assertEqual(ProofProject.open(self.p.root).targets, {})
        target = self.block("parent", library="Second")
        self.p.declare("problem", target)
        self.assertEqual(self.p.targets["problem"], dynamic_target(target))

    def test_no_rewrite_of_custom_caller_or_custom_root(self):
        target = dynamic_target(self.block("custom", library="External"))
        self.p.targets["problem"] = dict(target, check=target["check"] + "\n-- manual example")
        self.p._save()
        self.assertFalse(self.p.repair_interfaces())
        with (self.p.root / "main/lakefile.toml").open("a") as config:
            config.write('roots = ["External"]\n')
        self.p.targets["problem"] = target
        self.p._save()
        self.assertFalse(self.p.repair_interfaces())

    @staticmethod
    def typed(name, ty="(n : Nat) : n + 0 = n", imports="Init"):
        return dict(claim(name, ty, imports), file=block_file("Main", "Main." + name))

    def test_repeated_child_type_renamed_and_wrapped_on_two_lines_rejects_whole_route(self):
        p = self.p
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        duplicate = self.typed("again", "(n : Nat)\n  : n + 0 = n")
        with self.assertRaisesRegex(ProofError, "again.*problem.*类型相同"):
            p.route(
                "problem",
                "prove through another name",
                [dict(id="again", statement="new text", target=duplicate)],
                steps=[],
                target=self.typed("root"),
            )
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        self.assertEqual(p.targets, {})

    def test_delayed_declare_detects_transitive_repetition_but_allows_equivalent_reduction(self):
        p = self.p
        middle = self.typed("middle", "(n : Nat) : n + 0 = 0 + n")
        p.route(
            "problem",
            "reduce",
            [dict(id="mid", statement="middle", target=middle)],
            steps=[],
            target=self.typed("root"),
        )
        p.split("mid", "split", [dict(id="leaf", statement="lemma")])
        with self.assertRaisesRegex(ProofError, "leaf.*problem.*类型相同"):
            p.declare("leaf", self.typed("again"))
        self.assertNotIn("leaf", p.targets)
        p.declare("leaf", self.typed("flipped", "(n : Nat) : n = n + 0"))
        self.assertIn("leaf", p.targets)

    def test_repeated_legacy_type_is_detectable_and_can_be_split_without_changing_the_parent(self):
        p = self.p
        p.split("problem", "old", [dict(id="child", statement="child")])
        p.declare("child", self.typed("child"))
        parent = self.typed("parent", imports="Init " + module_name(p.targets["child"]["file"]))
        with self.assertRaisesRegex(ProofError, "child.*problem"):
            p.declare("problem", parent)
        p.targets["problem"] = dynamic_target(parent)  # Simulate the old metadata.
        p._save()
        p.block("child", "waiting for parent")
        plan = p.load_plan()
        self.assertEqual(p.repeated_ancestors(plan, ["child"]), {"child": "problem"})
        for key in ("problem", "child"):
            self.assertFalse(p.repeated_ancestors(plan, ["child"], fixed={key}))
        p.resume("child")
        step = self.typed("step", "(n : Nat) : 0 + n = n")
        p.route("child", "new approach", [dict(id="step", statement="step", target=step)], steps=[])
        self.assertEqual(p.targets["problem"], dynamic_target(parent))
        self.assertIn("step", p.targets)

    def test_stalled_leaf_cannot_be_renamed_but_a_new_hypothesis_is_allowed(self):
        p = self.p
        p.split(
            "problem", "try", [dict(id="first", statement="first"), dict(id="again", statement="new name")]
        )
        p.declare("first", self.typed("first"))
        p.block("first", "missing a hypothesis")
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "again.*first.*missing a hypothesis"):
            p.declare("again", self.typed("again"))
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        p.declare("again", self.typed("again", "(n : Nat) (h : n = 0) : n + 0 = n"))

    def test_stalled_negation_cannot_be_retried_by_dropping_ae_and_a_hypothesis(self):
        p = self.p
        p.split("problem", "try", [dict(id="first", statement="first")])
        p.declare("first", self.typed("first", "(n : Nat) (h : 0 < n) : ∀ᵐ x : Nat, x = n"))
        p.refute("first", "check")
        p.block("first-refutation", "no counterexample")
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        with self.assertRaisesRegex(ProofError, "again.*first.*不代表已证伪"):
            p.route(
                "problem",
                "different branch",
                [
                    dict(
                        id="again",
                        statement="pointwise",
                        target=self.typed("again", "(n : Nat) : ∀ x : Nat, x = n"),
                    )
                ],
                target=self.typed("root"),
                reason="retry",
                steps=[],
            )
        self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        self.assertNotIn("again", p.targets)

    def test_generated_library_case_is_repaired_without_rewriting_external_modules(self):
        p = self.p
        child = self.block("child")
        parent = self.block("result", f"Init {module_name(child['file'])} main.External")
        p.route(
            "problem",
            "use child",
            [dict(id="child", statement="child", target=child)],
            steps=[],
            target=parent,
        )
        for t in p.targets.values():
            self.assertEqual(t["file"], block_file("Main", t["decl"]))
            self.assertTrue(generated_caller(t))
            for field in ("header", "check"):
                self.assertNotIn("import main.Block", t[field])
        self.assertIn("import main.External", p.targets["problem"]["header"])
        self.assertIn(module_name(p.targets["child"]["file"]), module_imports(p.targets["problem"]["header"]))
        self.assertFalse(p.repair_interfaces())

    def test_no_case_guess_for_multiple_libraries_or_a_non_generated_file(self):
        p = self.p
        p.split("problem", "use lemma", [dict(id="child", kind="leaf", statement="child")])
        custom = dict(claim("child"), file="main/Block1234567890abcdef.lean")
        p.declare("child", custom)
        self.assertEqual(p.targets["child"], dynamic_target(custom))
        with (p.root / "main/lakefile.toml").open("a") as f:
            f.write('\n[[lean_lib]]\nname = "main"\n')
        target = self.block("result")
        target["header"] = "import main.Block1234567890abcdef\n" + target["header"]
        p.declare("problem", target)
        self.assertEqual(p.targets["problem"], dynamic_target(target))
        self.assertFalse(p.repair_interfaces())

    def test_restart_preserves_detached_interfaces(self):
        p = self.p
        p.route("problem", "old", [dict(id="old", statement="old", target=self.block("old"))], steps=[])
        p.route(
            "problem",
            "new",
            [dict(id="fresh", statement="fresh", target=self.block("fresh"))],
            steps=[],
            reason="new approach",
        )
        for key in ("old", "fresh"):
            p.targets[key] = dynamic_target(self.block(key))
        p._save()
        self.assertEqual(set(p.repair_interfaces()), {"fresh"})
        self.assertEqual(p.targets["old"], dynamic_target(self.block("old")))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_resume_repairs_unpublished_blocks_before_real_downstream_verification(self):
        p = self.p
        p.split("problem", "use lemma", [dict(id="child", kind="leaf", statement="child")])
        child = self.block("child")
        p.declare("child", child)
        self.assertTrue(p.targets["child"]["file"].startswith("Main/"))
        # Simulate restoring a historical interface without touching existing proofs.
        p.targets["child"] = dynamic_target(child)
        p.targets["problem"] = dynamic_target(self.block("result", f"Init {module_name(child['file'])}"))
        p._save()
        p = ProofProject.open(p.root)
        before = {k: p.base(k) for k in p.targets}
        self.assertFalse(p.repair_interfaces(fixed=set(p.targets)))
        self.assertEqual(set(p.repair_interfaces()), set(before))
        p = ProofProject.open(p.root)
        for key in before:
            self.assertNotEqual(p.base(key), before[key])
            self.assertTrue(generated_caller(p.targets[key]))
        self.assertFalse(p.repair_interfaces())
        p.submit("child", "exact True.intro")
        published = dict(p.targets["child"])
        self.assertFalse(p.repair_interfaces())
        self.assertEqual(p.targets["child"], published)
        p.submit("problem", "exact Main.child")
        self.assertEqual(p.accept()["state"], "done")

    def test_invalid_batch_is_rejected_before_the_decl_is_frozen(self):
        p = self.p
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        for bad, token in [
            (claim("bad", ": ∃ ṽ : Nat, ṽ = ṽ"), "ṽ"),
            (claim("bad", ": (∀ s : Nat, s = s"), "括号未闭合"),
            (claim("bad", "(n : Nat) (f : Fin n → Nat), ∃ m : Nat, m = n"), "需要冒号"),
            (claim("bad", imports="Main.Blockbad012345678901"), "未登记"),
        ]:
            with self.subTest(token=token), self.assertRaisesRegex(ProofError, token):
                p.route(
                    "problem",
                    "use lemma",
                    [dict(id="bad", statement="test", target=bad)],
                    steps=[],
                    target=claim("result"),
                )
            self.assertFalse(p.targets)
            self.assertEqual(before, (p.plan.read_bytes(), (p.root / META).read_bytes()))
        with self.assertRaisesRegex(ProofError, "Ṽ"):
            p.declare("problem", claim("bad", "(Ṽ : Nat) : True"))
        p.declare("problem", claim("good", "(«Ṽ» : Nat) : True"))

    def test_orphaned_sources_remain_hints_never_proof_evidence(self):
        p = self.p
        p.declare("problem", claim("result", ": Main.value"))
        path = block_file("Main", "Main.value")
        file = p.root / "main" / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("def Main.value : Prop := True\n")
        error = "Unknown identifier `Main.value" + chr(96)
        self.assertIn(path, p.local_interface_hint("problem", error))
        self.assertNotIn("Block", p.targets["problem"]["header"])
        self.assertFalse(p.checked_modules("main"))
        file.write_text("def Main.other : Prop := True\n")
        self.assertFalse(p.local_interface_hint("problem", error))

    def test_definition_inputs_cannot_be_silently_masked_as_stale_claims(self):
        p = self.p
        value = dict(claim("value"), header="import Init\ndef Main.value : Prop := by")
        children = [
            dict(id="child", statement="child"),
            dict(id="value", kind="definition", statement="value", target=value),
        ]
        p.route("problem", "use value", children, steps=[], target=claim("result"))
        self.assertFalse(p.premises("problem"))
        with self.assertRaisesRegex(ProofError, "尚未完成的定义"):
            p.declare("child", claim("child", imports="Init Main.value"))
        p.route("child", "define value first", ["value"], steps=[], target=claim("child", ": Main.value"))
        self.assertIn("Main.value", module_imports(p.targets["child"]["header"]))
        self.assertFalse(p.premises("problem"))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_detached_import_is_removed_from_caller_and_real_audited_overlay(self):
        p = self.p
        p.route(
            "problem",
            "old",
            [dict(id="old", statement="old", target=claim("old"))],
            steps=[],
            target=claim("result"),
        )
        p.route(
            "problem",
            "new",
            [dict(id="fresh", statement="fresh", target=claim("fresh", imports="Init Main.old"))],
            steps=[],
            reason="new interface",
        )
        for key in ("header", "check"):
            self.assertNotIn("Main.old", p.targets["fresh"][key])
        self.assertIn("Main.fresh", p.targets["problem"]["header"])
        p.check_conditional("problem", ["fresh"], "exact Main.fresh")
        with self.assertRaisesRegex(ProofError, "未实际引用条件"):
            p.check_conditional("problem", ["fresh"], "exact True.intro")
        self.assertFalse(p.checked_modules("main"))


class RecoveryNotationTests(unittest.TestCase):
    def test_legacy_binder_and_downstream_match(self):
        x = dynamic_target(claim("s", "(n : ℕ) : ∑ i in Finset.range n, i = n", "Mathlib"))
        y = with_notation_scopes(x)
        for k in ("header", "check"):
            self.assertIn("∑ i ∈ Finset.range n", y[k])
        self.assertIs(with_notation_scopes(y), y)
        custom = dict(x, check=x["check"] + "\n#check Main.s")
        self.assertIs(with_notation_scopes(custom), custom)

    def test_conditional_probability_preserves_hypotheses(self):
        sig = "(μ : Measure Ω) [IsFiniteMeasure μ] (h : Pairwise (Disjoint on A)) : μ[B | A i] = 0"
        x = dynamic_target(claim("p", sig, "Mathlib.Probability.ConditionalProbability"))
        y = with_notation_scopes(x)
        for k in ("header", "check"):
            self.assertIn("open scoped ProbabilityTheory", y[k])
            self.assertIn("open Function MeasureTheory", y[k])
        self.assertIn(sig, y["header"])
        self.assertIs(with_notation_scopes(y), y)
