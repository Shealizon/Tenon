"""Exercise the importable parameterized theorem with a pinned local Lean."""

from pathlib import Path
import subprocess
import tempfile
import unittest

from tenon_runtime import conditional
from tenon_runtime.declarations import ProofError, dynamic_target, render
from tenon_runtime.lean import _env


def claim(name, sig, imports, *, namespace=False):
    prefix = "".join(f"import {m}\n" for m in imports)
    decl = "Main." + name
    header = f"namespace Main\ntheorem {name}" if namespace else "theorem " + decl
    return dynamic_target(
        dict(file=f"Main/{name}.lean", workspace="main", decl=decl, header=f"{prefix}{header} {sig} := by")
    )


def write(root, sources):
    for file, source in sources.items():
        (root / file).parent.mkdir(parents=True, exist_ok=True)
        (root / file).write_text(source)


def run(*args, cwd):
    result = subprocess.run(
        args, text=True, cwd=cwd, env=_env(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60
    )
    if result.returncode:
        raise ProofError(result.stdout)
    return result


class CoreTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.cache = self.workspace("live")
        self.stage = self.workspace("precheck")
        self.final = self.workspace("publish")

    def workspace(self, name):
        path = self.root / name
        write(
            path,
            {
                "lean-toolchain": "leanprover/lean4:v4.35.0\n",
                "lakefile.toml": 'name = "Main"\n[[lean_lib]]\nname = "Main"\n',
            },
        )
        return path

    def build(self, core):
        return conditional.build(self.stage, core, run, cache_folder=self.cache)

    def test_real_lake_reuse_and_explicit_wrapper(self):
        sig = "{α : Type} [Inhabited α] (x : α) : x = x"
        a = claim("a", sig, ["Init"], namespace=True)
        b = claim("b", sig, ["Main.a"], namespace=True)
        body = "exact Main.a x"
        core = conditional.prepare(b, [a], body)
        receipt = self.build(core)
        self.assertIn("bundle", receipt)
        self.assertFalse((self.cache / core.part["file"]).exists())
        self.assertFalse((self.cache / ".lake/build").exists())
        # Publishing a child can add implementation imports without changing its type.
        new = dict(a, header="import Main.Base\n" + a["header"], modules=[{"decl": "Main.extra"}])
        wrapped, sources = conditional.restore(self.final, b, [new], body, receipt, cache_folder=self.cache)
        self.assertEqual(wrapped["core"], core.part)
        self.assertNotIn("import Main.Base", sources[core.part["file"]])
        self.assertIn("@_root_.Main.a α inferInstance x", sources[b["file"]])
        self.assertNotIn(body, sources[b["file"]])
        write(self.final, sources)
        write(self.final, {**render(a, "rfl"), "Main/Base.lean": "def Main.extra := 42\n"})
        result = run("lake", "build", "+Main.b", cwd=self.final)
        self.assertIn("Replayed " + core.part["decl"], result.stdout)
        self.assertIn("Built Main.b", result.stdout)

    def test_lake_recompiles_after_a_definition_changed(self):
        a = claim("a", ": True", ["Init"])
        b = claim("b", ": Main.n = 0 ∧ True", ["Main.Base", "Main.a"])
        body = "exact ⟨rfl, Main.a⟩"
        write(self.stage, {"Main/Base.lean": "def Main.n : Nat := 0\n"})
        receipt = self.build(conditional.prepare(b, [a], body))
        _, sources = conditional.restore(self.final, b, [a], body, receipt, cache_folder=self.cache)
        write(self.final, {**sources, **render(a, "trivial"), "Main/Base.lean": "def Main.n : Nat := 1\n"})
        with self.assertRaisesRegex(ProofError, "Main.TenonCore"):
            run("lake", "build", "+Main.b", cwd=self.final)

    def test_input_diagnostics_separate_imports_and_body_without_storing_text(self):
        def check(source):
            timing = {}

            def accept(*args, **kwargs):
                return subprocess.CompletedProcess(args, 0, "TENON_CONDITIONAL_OK")

            conditional.check_stdin(self.stage, source, accept, timing=timing)
            return timing["conditional_input"]

        base = check("import Init\n-- private body")
        edit = check("import Init\n/-\nimport Main.Hidden\n-/\n-- another body")
        extra = check("import Init\nimport Main.A\n-- private body")
        self.assertNotIn("private", str(base))
        self.assertEqual(base["imports"], edit["imports"])
        self.assertNotEqual(base["source"], edit["source"])
        self.assertNotEqual(base["imports"], extra["imports"])
        self.assertEqual(base, check("import Init\n-- private body"))

    def test_mismatch_and_corrupted_artifacts(self):
        a = claim("a", ": True", ["Init"])
        b = claim("b", ": True", ["Main.a"])
        body = "assumption"
        core = conditional.prepare(b, [a], body)
        receipt = self.build(core)
        for changed, newbody, record in (
            (claim("a", ": False", ["Init"]), body, receipt),
            (a, "exact Main.a", receipt),
            (a, body, dict(receipt, imports=["Init\naxiom forged : False"])),
        ):
            self.assertIsNone(
                conditional.restore(self.final, b, [changed], newbody, record, cache_folder=self.cache)
            )
        cached = self.cache / ".lake/tenon-core" / receipt["bundle"]
        next(cached.rglob("*.olean")).write_bytes(b"not a Lean artifact")
        _, sources = conditional.restore(self.final, b, [a], body, receipt, cache_folder=self.cache)
        self.assertFalse(list(self.final.rglob("*.olean")))
        write(self.final, {**sources, **render(a, "trivial")})
        result = run("lake", "build", "+Main.b", cwd=self.final)
        self.assertIn("Built " + core.part["decl"], result.stdout)

    def test_unused_premise_fails_before_publishing_and_unusual_headers_defer(self):
        a = claim("a", ": True", ["Init"])
        b = claim("b", ": True", ["Main.a"])
        for sig in ("(_ : Nat) : True", "(h : True) (h : True) : True"):
            self.assertIsNone(conditional.prepare(claim("b", sig, ["Main.a"]), [a], "assumption"))
        with self.assertRaisesRegex(ProofError, "未实际引用条件"):
            self.build(conditional.prepare(b, [a], "trivial -- Main.a"))
        self.assertFalse((self.cache / ".lake/tenon-core").exists())
