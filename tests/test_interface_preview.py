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
    module_imports,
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

    def test_invalid_batch_is_rejected_before_the_decl_is_frozen(self):
        p = self.p
        before = p.plan.read_bytes(), (p.root / META).read_bytes()
        for bad, token in [
            (claim("bad", ": ∃ ṽ : Nat, ṽ = ṽ"), "ṽ"),
            (claim("bad", ": (∀ s : Nat, s = s"), "括号未闭合"),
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
