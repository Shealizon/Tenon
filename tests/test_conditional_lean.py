"""Exercise the temporary parameterized theorem, with a real Lean kernel."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from tenon_runtime.declarations import ProofError, conditional_source, conditional_supported
from tenon_runtime.lean import LeanTools, _env


def claim(name, signature, *, imports="Init", context=""):
    prefix = "".join(f"import {m}\n" for m in imports.split())
    return dict(
        workspace="main",
        file=f"Main/{name}.lean",
        decl="Main." + name,
        header=f"{prefix}{context}theorem {'Main.' if not context else ''}{name} {signature} := by",
    )


class ConditionalTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (self.root / "lakefile.toml").write_text('name = "Main"\n[[lean_lib]]\nname = "Main"\n')
        self.x = claim("one", "(n : Nat) : n = n", imports="Main.Pending Init")
        self.y = claim("two", "{α : Type} [Inhabited α] (x : α) : x = x")
        self.parent = claim("both", "(n : Nat) : n = n", imports="Main.one Main.two")

    def check(self, source, error=None):
        run = subprocess.run(
            ["lean", "--stdin"],
            input=source,
            text=True,
            timeout=30,
            cwd=self.root,
            env=dict(_env(), LEAN_PATH=str(self.root)),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if error:
            self.assertNotEqual(run.returncode, 0, run.stdout)
            self.assertIn(error, run.stdout)
            self.assertNotIn("TENON_CONDITIONAL_OK", run.stdout)
        else:
            self.assertEqual(run.returncode, 0, run.stdout)
            self.assertIn("TENON_CONDITIONAL_OK", run.stdout)

    def test_parameterized_overlay_keeps_background_and_skips_unpublished_modules(self):
        args = self.parent, [self.x, self.y], "exact Eq.trans (Main.one n) (@Main.two Nat _ n) -- Main.one"
        self.assertTrue(conditional_supported(None, args[1]))
        self.assertTrue(conditional_supported(*args[:2]))
        src = conditional_source(*args, omitted={"Main.Pending"})
        self.assertEqual(src.count("import Init"), 1)
        self.assertNotIn("import Main.", src)
        self.assertIn("-- Main.one", src)
        self.assertNotIn("run_cmd", src)
        tools = LeanTools(timeout=30)
        self.addCleanup(tools.close)
        result = tools.check(self.root, self.parent["file"], src)
        self.assertTrue(result["ok"], result)
        self.assertFalse((self.root / self.parent["file"]).exists())
        self.check(conditional_source(*args, omitted={"Main.Pending"}, audit=True))
        strict = dict(self.y, header=self.y["header"].replace("{α : Type}", "⦃α : Type⦄"))
        self.check(
            conditional_source(self.parent, [self.x, strict], args[2], omitted={"Main.Pending"}, audit=True)
        )
        self.assertIn("import Main.one", self.parent["header"])

    def test_use_is_checked_in_lean_not_by_identifier_or_comment(self):
        self.check(
            conditional_source(
                self.parent,
                [self.x, self.y],
                "exact Main.one n -- Main.two",
                omitted={"Main.Pending"},
                audit=True,
            ),
            "未实际引用条件 Main.two",
        )
        prop = claim("fact", ": False", context="namespace Main\n")
        parent = claim("conclusion", ": False", context="namespace Main\n")
        self.check(conditional_source(parent, [prop], "assumption", audit=True))

    def test_aligned_flash_body_still_needs_actual_premise_use(self):
        from tenon_runtime.flash import align_tactics

        premise = claim("fact", ": True")
        parent = claim("test", ": ∀ _ : Nat, True")

        def source(term):
            return conditional_source(
                parent, [premise], align_tactics(f"intro n\n  exact {term}"), audit=True
            )

        self.check(source("Main.fact"))
        self.check(source("True.intro"), "未实际引用条件 Main.fact")
        self.check(source("(fun _ : True => True.intro) Main.fact"), "未实际引用条件 Main.fact")
        self.check(source("(fun h : True => h) Main.fact"))
        self.check(source("(And.intro Main.fact True.intro).2"), "未实际引用条件 Main.fact")
        self.check(source("(And.intro Main.fact True.intro).1"))

    def test_scoped_modules_keep_shared_section_and_background(self):
        def module(name, imports, scope):
            return dict(
                workspace="main",
                file="Main/" + name + ".lean",
                decl="Main." + name,
                header=f"""module
public import {imports}
@[expose] public section
variable {{α : Type}} [Inhabited α]
local notation "X" => (α → Nat)
open {scope}
theorem Main.{name} (x : X) : x default = x default := by""",
            )

        goal = module("parent", "Main.mid", "Nat")
        dep = module("mid", "Main.leaf", "List")
        args = dict(omitted={"Main.leaf"}, background={"Init"}, audit=True)
        self.assertTrue(conditional_supported(goal, [dep]))
        code = conditional_source(goal, [dep], "exact Main.mid x", **args)
        self.assertNotIn("import Main.", code)
        self.assertIn("import Init", code)
        self.check(code)
        self.check(conditional_source(goal, [dep], "rfl", **args), "未实际引用条件 Main.mid")
        incompatible = dict(dep, header=dep["header"].replace("Inhabited", "Nonempty"))
        self.assertFalse(conditional_supported(goal, [incompatible]))

    def test_forbidden_transitive_axiom_and_non_proposition(self):
        (self.root / "Base.lean").write_text("axiom invalid : False\ntheorem derived : False := invalid\n")
        subprocess.run(
            ["lean", "-o", "Base.olean", "Base.lean"], env=_env(), cwd=self.root, check=True, timeout=30
        )
        prop = claim("fact", ": True")
        parent = claim("conclusion", ": True ∧ False", imports="Base")
        self.check(
            conditional_source(parent, [prop], "exact ⟨Main.fact, derived⟩", audit=True),
            "未许可的公理 invalid",
        )
        value = claim("value", ": Nat")
        parent = claim("conclusion", ": Nonempty Nat")
        self.check(conditional_source(parent, [value], "exact ⟨Main.value⟩", audit=True), "不是命题")

    def test_defer_unsupported_signatures_and_reject_holes(self):
        var = dict(self.x, header="variable (x : Nat)\ntheorem Main.one : x = x := by")
        for items in [[], [self.x, self.x], [self.parent], [var], [dict(self.x, modules=[{}])]]:
            self.assertFalse(conditional_supported(self.parent, items))
        for proof in ("", "sorry", "admit", "exact sorryAx _ false"):
            with self.assertRaises(ProofError):
                conditional_source(self.parent, [self.x, self.y], proof, audit=True)

    def test_polymorphic_premise_needs_authoritative_import(self):
        sig = "{X : Type _} (x : X) : x = x"
        dep, parent = claim("poly", sig), claim("usePoly", sig, imports="Main.poly Init")
        tactic = "exact Main.poly x"
        self.assertFalse(conditional_supported(None, [dep]))
        self.assertFalse(conditional_supported(parent, [dep]))
        self.assertFalse(conditional_supported(parent, [claim("sorted", sig.replace("Type", "Sort"))]))
        self.assertTrue(conditional_supported(parent, [claim("mono", sig.replace("Type _", "Type"))]))
        self.check(conditional_source(parent, [dep], tactic, audit=True), "type mismatch")
        # Same caller with its real import. No placeholders or substituted proof.
        (self.root / "Main").mkdir()
        (self.root / dep["file"]).write_text(dep["header"] + "\n  rfl\n")
        env = dict(_env(), LEAN_PATH=str(self.root))
        subprocess.run(
            ["lean", "-o", "Main/poly.olean", dep["file"]], cwd=self.root, env=env, check=True, timeout=30
        )
        subprocess.run(
            ["lean", "--stdin"],
            input=parent["header"] + "\n  " + tactic,
            text=True,
            cwd=self.root,
            env=env,
            check=True,
            timeout=30,
        )
