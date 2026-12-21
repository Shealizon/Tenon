"""Independent checks of generated Lean callers, including persisted templates."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from tenon.models import Node, Workspace
from tenon.store import Store
from tenon_runtime.declarations import caller_source, dynamic_target, negative_target


SIG = "(x y : Nat) (hx : x > 0) (hy : y > 0) (h : x < y) : True"
LEGACY = f"import Main\nimport Init\nexample {SIG} := by\n  apply Main.test <;> assumption\n"


def target():
    return dynamic_target(
        dict(
            workspace="main",
            file="Main.lean",
            decl="Main.test",
            header=f"import Init\ntheorem Main.test {SIG} := by",
        )
    )


class CallerTests(unittest.TestCase):
    def test_exact_legacy_template_only(self):
        new = target()
        old = dict(new, check=LEGACY, header="import Main.Child\n" + new["header"])
        self.assertEqual(caller_source(old), new["check"])
        self.assertEqual(old["check"], LEGACY)
        self.assertNotIn("import Main.Child", caller_source(old))
        for custom in (
            LEGACY + "example : True := trivial\n",
            LEGACY.replace("import Init", "open Nat"),
            LEGACY.replace("> 0", "> 1"),
            LEGACY.replace("apply Main.test", "apply Main.test 3"),
        ):
            self.assertEqual(caller_source(dict(new, check=custom)), custom)
        # Refutation recovery compares the entire frozen target, including check.
        refuted = negative_target(new)
        self.assertIn("apply Main.test_refutation <;> assumption", refuted["check"])
        self.assertIn("exact @Main.test_refutation", caller_source(refuted))

    @unittest.skipUnless(shutil.which("lean"), "requires Lean")
    def test_ambiguous_assumptions_and_section_variables(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            first = target()
            section = dynamic_target(
                dict(
                    workspace="main",
                    file="Main.lean",
                    decl="Main.general",
                    header="import Init\nnamespace Main\nvariable (α : Type)\n"
                    "theorem general (x : α) : x = x := by",
                )
            )
            (root / "Main.lean").write_text(
                first["header"]
                + " trivial\n"
                + section["header"].removeprefix("import Init\n")
                + " rfl\nend Main\n"
            )
            opts = dict(
                cwd=temp,
                env=dict(os.environ, LEAN_PATH=temp),
                timeout=60,
                text=True,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            compile_result = subprocess.run(["lean", "-o", "Main.olean", "Main.lean"], **opts)
            self.assertEqual(compile_result.returncode, 0, compile_result.stdout)
            for check, passed in (
                (LEGACY, False),
                (first["check"], True),
                (section["check"], True),
                (first["check"].replace("True", "False"), False),
            ):
                proc = subprocess.run(["lean", "--stdin"], input=check, **opts)
                self.assertEqual(proc.returncode == 0, passed, proc.stdout)
                if check == LEGACY:
                    self.assertIn("assumption", proc.stdout)

    @unittest.skipUnless(shutil.which("lake"), "requires Lake")
    def test_only_caller_failure_has_marker(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            (root / "lakefile.toml").write_text('name = "Main"\n[[lean_lib]]\nname = "Main"\n')
            source = root / "Main.lean"
            source.write_text(target()["header"] + " trivial\n")
            Store(root).init(
                Workspace("gate", "gate", ".", "test"),
                [Node("test", "theorem", "test", None, [], "True", "Main.lean", "Main.test")],
            )
            for valid in (True, False):
                if not valid:
                    source.write_text(target()["header"] + " sorry\n")
                run = subprocess.run(
                    [sys.executable, "-B", "-m", "tenon", "verify", temp, "--brief", "--downstream"],
                    input=json.dumps({"test": LEGACY}),
                    text=True,
                    capture_output=True,
                    timeout=90,
                )
                self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
                self.assertIn("test downstream", run.stderr)
                marker = 'TENON_CALLER_FAILURE ["test"]'
                self.assertEqual(run.stderr.rstrip().endswith(marker), valid, run.stderr)
