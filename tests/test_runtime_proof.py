"""Round-local, synthetic Tenon fixtures. No external agent or network needed."""

import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from tenon_runtime.proof import NoWorkspace, ProofError, ProofProject, dynamic_target, source_header


class ProofTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.root = self.home / "round 1"
        self.root.mkdir()
        self.plan = self.root / "plan.json"
        self.data = {
            "root": "paper",
            "validation": "lean",
            "goals": {
                "paper": {
                    "statement": "集合",
                    "kind": "group",
                    "children": ["big", "independent"],
                    "via": "按章验收",
                },
                "big": {"statement": "主目标", "children": ["first", "second"], "via": "由两项推出"},
                "first": {"statement": "第一项", "kind": "leaf"},
                "second": {"statement": "第二项", "kind": "leaf"},
                "independent": {"statement": "其他分支", "kind": "leaf"},
            },
        }
        self.plan.write_text(json.dumps(self.data), encoding="utf-8")
        self.project = ProofProject(self.root, "plan.json", "big")

    def test_frontier_is_scoped_but_not_truncated(self):
        report = self.project.next()
        self.assertEqual([t["id"] for t in report["ready"]], ["first", "second"])
        self.assertEqual(report["ready"][0]["return_to"]["via"], "由两项推出")
        stale = {"worker": {"workspace": "P", "goals": ["independent"]}}
        self.assertFalse(self.project.next(stale, "worker")["ready"])
        self.assertEqual(self.project.check()["state"], "waiting")

    def test_scoped_plan_api_matches_cli_through_block_and_resume(self):
        p = self.project
        original = self.plan.read_bytes()
        for action in ("initial", "block", "resume"):
            if action == "block":
                p.block("first", "checking")
            elif action == "resume":
                p.resume("first")
            for cmd, method in (("show", p.show), ("next", p.next), ("check", p.check)):
                with self.subTest(action=action, command=cmd):
                    flags = ["--all"] if cmd == "next" else []
                    result = p._run(
                        "plan",
                        cmd,
                        self.plan,
                        "--goal",
                        p.goal,
                        "--json",
                        *flags,
                        allowed=(0, 1) if cmd == "check" else (0,),
                    )
                    self.assertEqual(method(), json.loads(result.stdout))
        self.assertEqual(json.loads(self.plan.read_bytes()), json.loads(original))
        with self.assertRaises(ProofError):
            p.block("independent", "outside scope")

    def test_slow_reader_receives_full_input_across_poll_timeouts(self):
        # Wait past the first cancellation poll before consuming more than a pipe buffer.
        self.project.timeout = 5
        data = "∀ n : Nat, n ≤ n\n" * 16384
        child = "import sys,time; time.sleep(0.5); sys.stdout.buffer.write(sys.stdin.buffer.read())"
        result = self.project._run(sys.executable, "-B", "-c", child, cwd=self.root, data=data)
        self.assertEqual(result.stdout, data)

    def test_input_does_not_prevent_cancellation(self):
        polls = iter([False, False, True])
        self.project.cancel = lambda: next(polls)
        self.project.timeout = 3
        with self.assertRaisesRegex(ProofError, "cancelled"):
            self.project._run(
                sys.executable, "-B", "-c", "import time; time.sleep(10)", cwd=self.root, data="x" * 262144
            )

    def test_invalid_input_is_not_incomplete(self):
        self.plan.write_text("{}", encoding="utf-8")
        with self.assertRaises(ProofError):
            self.project.check()

    def test_plan_is_inside_workspace(self):
        (self.root / "link").symlink_to(self.home, target_is_directory=True)
        for name in ("../other", "link/file", self.plan):
            with self.subTest(name=name), self.assertRaises(ProofError):
                ProofProject(self.root, name, "big")

    def test_context_keeps_task_kind(self):
        full = ProofProject(self.root, "plan.json", "paper")
        for goal, kind in (("paper", "group"), ("big", "claim"), ("first", "leaf")):
            with self.subTest(goal=goal):
                self.assertEqual(full.context(goal)["task"]["kind"], kind)

    def test_plan_requires_unambiguous_workspace(self):
        dest = self.home / "new"
        with self.assertRaises(NoWorkspace):
            ProofProject.prepare(self.plan, dest)
        self.fixture()
        archive = self.root / "old"
        archive.mkdir()
        (archive / "lakefile.toml").write_text('name = "Other"\n')
        (archive / "Solution.lean").write_text("old answer")
        with self.assertRaisesRegex(ProofError, "--workspace"):
            ProofProject.prepare(self.plan, dest)
        explicit = ProofProject.prepare(self.plan, dest, workspaces=["main"])
        template = ProofProject.prepare(self.root, self.home / "template")
        for project in (explicit, template):
            self.assertEqual(project.workspaces, ["main"])
            self.assertFalse((project.root / "old").exists())

    def test_only_bound_workspaces_and_transitive_local_imports(self):
        main = self.fixture()
        for name in ("support", "core", "base", "unrelated"):
            path = self.root / name
            path.mkdir()
            (path / "lakefile.toml").write_text(f'name = "{name}"\n')
        (main / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"type": "path", "dir": "../support", "name": "Support"}]})
        )
        (self.root / "support/lakefile.toml").write_text(
            'name="Support"\n[[require]]\nname="Core"\npath="../core"\n'
        )
        (self.root / "core/lakefile.toml").unlink()
        (self.root / "core/lakefile.lean").write_text('require Base from ".." / "base"\n')
        # The plan references main, without any external proof-process history.
        node = self.project._run(
            "plan",
            "draft",
            self.plan,
            "first",
            "main#first",
            "--init-workspace",
            "Main",
            "--file",
            self.target["file"],
            "--decl",
            self.target["decl"],
        )
        self.project._run("tree", main, "--add", "-", data=node.stdout)
        self.project._run("plan", "bind", self.plan, "first", "main#first")
        copy = ProofProject.prepare(self.plan, self.home / "copy")
        self.assertEqual(copy.workspaces, ["base", "core", "main", "support"])
        self.assertFalse((copy.root / "unrelated").exists())
        self.assertEqual((copy.root / "main/.tenon/operations.jsonl").read_bytes(), b"")
        self.assertTrue((main / ".tenon/operations.jsonl").read_bytes())

    def test_outside_dependencies_and_unrelated_nested_project(self):
        main = self.fixture()
        old = main / "archive"
        old.mkdir()
        (old / "lakefile.lean").write_text("package archive\n")
        (old / "Old.lean").write_text("private")
        p = ProofProject.prepare(self.root, self.home / "new")
        self.assertFalse((p.root / "main/archive").exists())
        (main / "lakefile.toml").write_text('[[require]]\npath = "../../outside"\n')
        with self.assertRaises(ProofError):
            ProofProject.prepare(self.root, self.home / "escaped")

    def test_dynamic_header_is_one_claim(self):
        self.fixture()
        good = dict(self.target, header="import Init\nnamespace Main\nlemma refl : True := by")
        self.assertEqual(dynamic_target(good)["suffix"], "end Main")
        named = "theorem Main.refl (n : Nat) : id (α := Nat) n = n"
        self.assertEqual(source_header(named + " := hiddenProof", "Main.refl"), named)
        self.assertEqual(
            dynamic_target(dict(self.target, header=named + " := by"))["header"], named + " := by"
        )
        for header in (
            named + " := hiddenProof := by",
            "theorem Main.refl (n := Nat) := by",
            "theorem Main.refl : let x := True; x := by",
            "import Init\ntheorem Other.refl : True := by",
            "theorem Main.refl : True := by trivial\nlemma next : True := by",
            "theorem Main.refl : True := by trivial\nexample : True := by",
            "theorem Main.refl : True := by trivial\n  := by",
            "import Init\ndef escape := 42\ntheorem Main.refl : True := by",
            "theorem Main.refl := by",
        ):
            with self.subTest(header=header), self.assertRaises(ProofError):
                dynamic_target(dict(self.target, header=header))

    def test_signature_refs_skip_long_bare_identifiers(self):
        from tenon_runtime.declarations import signature_refs

        head = "theorem Main.t ("
        tail = " : Nat) : _root_.A.b' = B.c.d -- Hidden.name"
        header = head + "x" * (200000 - len(head + tail)) + tail
        self.assertEqual(signature_refs(header), {"A.b'", "B.c.d"})

    def test_interface_stops_before_inline_body_and_next_declaration(self):
        source = (
            "theorem step (n : Nat) : n = n := hiddenOldAnswer\n"
            "theorem next : True := by\n  exact previousProof\n"
        )
        self.assertEqual(source_header(source, "A.step"), "theorem step (n : Nat) : n = n")
        self.assertIsNone(source_header(source + source, "A.step"))
        self.assertIsNone(source_header("theorem step : True\n" + source.splitlines()[1], "step"))

    def test_interface_allows_line_initial_absolute_value_in_type(self):
        source = (
            "theorem Main.bound (x : ℝ) :\n"
            "    |x| ≤ 1 := hiddenOldAnswer\n"
        )
        self.assertEqual(
            source_header(source, "Main.bound"),
            "theorem Main.bound (x : ℝ) :\n    |x| ≤ 1",
        )

    def test_interface_still_rejects_equation_declarations_without_assignment(self):
        source = "def Main.f : Nat\n  | 0 => 0\n  | n + 1 => n\n"
        self.assertIsNone(source_header(source, "Main.f"))

    def fixture(self):
        # A deliberately unrelated toy claim. The real case templates contain
        # no answer-bearing source, and never consume this test fixture.
        main = self.root / "main"
        main.mkdir()
        (main / "lakefile.toml").write_text('name = "Main"\n[[lean_lib]]\nname = "Main"\n')
        (main / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        self.target = dict(
            workspace="main",
            file="Main/Lemma.lean",
            decl="Main.refl",
            header="import Init\ntheorem Main.refl (n : Nat) : n = n := by",
            check="import Main.Lemma\nexample : (3 : Nat) = 3 := Main.refl 3",
        )
        self.data["goals"]["first"]["statement"] = "自然数等于自身"
        self.plan.write_text(json.dumps(self.data))
        self.template = self.root / "case.json"
        spec = dict(goal="first", plan="plan.json", targets={"first": self.target})
        self.template.write_text(json.dumps(spec))
        return main

    def test_fresh_round_excludes_old_state_and_hides_caller(self):
        main = self.fixture()
        for name in [".git", ".tenon", ".lake/build"]:
            folder = main / name
            folder.mkdir(parents=True)
            (folder / "Old.lean").write_text("prior answer")
        (main / "Support.lean").write_text("import Init\n")
        p = ProofProject.prepare(self.root, self.home / "new")
        self.assertEqual(list((p.root / "main").rglob("*.lean")), [p.root / "main/Support.lean"])
        self.assertNotIn("check", p.context("first")["target"])
        self.assertNotIn("Main.refl 3", json.dumps(p.context("first")))
        with self.assertRaises(ProofError):
            ProofProject.prepare(self.root, p.root)
        with self.assertRaises(ProofError):
            p.declare("first", self.target)
        self.assertEqual(ProofProject.open(p.root).next(), p.next())

    def test_bad_case_binding_and_missing_actual_caller(self):
        self.fixture()
        spec = json.loads(self.template.read_text())
        spec["targets"]["first"]["check"] = "import Init\nexample : True := trivial"
        self.template.write_text(json.dumps(spec))
        with self.assertRaisesRegex(ProofError, "invoking"):
            ProofProject.prepare(self.root, self.home / "new")
        self.data["goals"]["first"]["proof"] = "main#old"
        self.plan.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(ProofError, "pre-bound"):
            ProofProject.prepare(self.root, self.home / "new")

    def test_interrupt_recovers_only_round(self):
        self.fixture()
        p = ProofProject.prepare(self.root, self.home / "new")
        before = self.plan.read_bytes()
        file = p.root / "main/Main/Lemma.lean"
        # Leave a pending transaction as if the process vanished.
        with p._transaction("main", file):
            file.parent.mkdir()
            file.write_text("aborted")
            p.plan.write_text("{}")
            pending = (p.root / ".proof-pending.json").read_bytes()
            with self.assertRaises(ProofError):
                ProofProject.open(p.root)
        (p.root / ".proof-pending.json").write_bytes(pending)
        recovered = ProofProject.open(p.root)
        self.assertEqual(recovered.plan.read_bytes(), before)
        self.assertFalse(file.exists())
        self.assertEqual(recovered.check()["state"], "prove")

    def test_stop_and_reject_directives_before_compilation(self):
        self.fixture()
        p = ProofProject.prepare(self.root, self.home / "new")
        for body in ("#eval 1", "unsafe", "run_tac foo", "  exact sorry", "rfl\ntheorem X : True"):
            with self.subTest(body=body), self.assertRaises(ProofError):
                p.submit("first", body)
        self.assertFalse((p.root / "main/.tenon").exists())
        p.cancel = lambda: True
        with self.assertRaisesRegex(ProofError, "cancelled"):
            p.next()

    @unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "requires Lean")
    def test_real_lean_failure_retry_and_reopen(self):
        self.fixture()
        p = ProofProject.prepare(self.plan, self.home / "new", goal="first")
        self.assertFalse(p.context("first")["target"])
        self.target.pop("check")
        p.declare("first", self.target)
        with self.assertRaises(ProofError):
            p.submit("first", "exact Nat.succ")
        self.assertFalse((p.root / "main/.tenon").exists())
        self.assertEqual(p.plan.read_bytes(), self.plan.read_bytes())
        self.assertEqual(p.submit("first", "rfl")["state"], "done")
        self.assertTrue(p.context("first")["existing"])
        with self.assertRaises(ProofError):
            p.submit("first", "rfl")
        self.assertEqual(ProofProject.open(p.root).accept()["state"], "done")
        self.assertFalse((self.root / "main/.tenon").exists())
