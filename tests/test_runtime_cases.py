"""Template and dependency isolation tests. No Lean, model or network calls."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cases.prepare import ROOT, prepare
from tenon_runtime.packages import export_packages, git
from tenon_runtime.proof import ProofProject


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


class CaseTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()
        self.out = self.home / "unused input"

    def check_template(self, name):
        case = read(self.out / "case.json")
        plan = read(self.out / case["plan"])
        self.assertEqual((case["goal"], plan["root"], plan["validation"]), (name, name, "lean"))
        self.assertEqual(set(plan["goals"]), set(case["targets"]))
        reserved = {".tenon", ".git", ".lake", "docs", "__pycache__"}
        for path in self.out.rglob("*"):
            self.assertFalse(path.is_symlink())
            self.assertNotIn(path.name, reserved)
        paths = set()
        for key, target in case["targets"].items():
            goal = plan["goals"][key]
            self.assertFalse(set(goal) & {"proof", "blocked", "status"})
            location = self.out / target["workspace"] / target["file"]
            self.assertFalse(location.exists())
            self.assertNotIn(location, paths)
            paths.add(location)
            self.assertIn("theorem " + target["decl"] + " ", target["header"])
            self.assertTrue(target["header"].endswith(" := by"))
            self.assertNotRegex(target["header"], r"\b(?:axiom|sorry|admit)\b")
            check = target["check"]
            self.assertIn("import " + target["file"][:-5].replace("/", "."), check)
            self.assertIn(":= " + target["decl"] + " ", check.partition("example ")[2])
            for child in goal.get("children", []):
                module = case["targets"][child]["file"][:-5].replace("/", ".")
                self.assertIn("import " + module, target["header"])
        return case

    def test_nat_cli_has_one_open_leaf_and_no_repository_dependency(self):
        output = subprocess.check_output(
            [
                sys.executable,
                "-B",
                str(ROOT / "cases/prepare.py"),
                "nat",
                str(self.out),
                "--runs",
                str(self.home / "absent"),
            ],
            cwd=self.home,
            text=True,
        )
        self.assertEqual(
            json.loads(output),
            {"template": str(self.out), "plan": "plan.json", "goal": "nat", "workspaces": ["main"]},
        )
        self.check_template("nat")
        for n in range(2):
            project = ProofProject.prepare(self.out, self.home / f"round {n}")
            self.assertEqual([x["id"] for x in project.next()["ready"]], ["nat"])
            self.assertFalse((project.root / "main/.tenon").exists())
            self.assertNotIn("check", project.context("nat")["target"])
            (project.root / "main/.tenon").mkdir()

    def test_wide_is_twelve_ready_targets_without_saved_proofs(self):
        prepare("wide", self.out)
        case = read(self.out / "case.json")
        self.assertEqual(len(case["targets"]), 12)
        project = ProofProject.prepare(self.out, self.home / "wide")
        self.assertEqual({t["id"] for t in project.next()["ready"]}, set(case["targets"]))
        self.assertFalse(list(self.out.rglob("*.lean")))
        self.assertTrue(
            all(t["header"].endswith(":= by") and t["decl"] in t["check"] for t in case["targets"].values())
        )

    def test_compose_is_a_three_workspace_dag(self):
        prepare("compose", self.out)
        case = self.check_template("compose")
        project = ProofProject.prepare(self.out, self.home / "round")
        self.assertEqual([x["id"] for x in project.next()["ready"]], ["left", "right"])
        self.assertEqual(project.check()["state"], "waiting")
        self.assertEqual(set(project.context("compose")["interfaces"]), {"left", "right"})
        self.assertEqual({t["workspace"] for t in case["targets"].values()}, {"left", "right", "main"})
        lock = read(self.out / "main/lake-manifest.json")
        self.assertEqual({p["dir"] for p in lock["packages"]}, {"../left", "../right"})
        self.assertTrue(all(p["type"] == "path" for p in lock["packages"]))

    def test_chain_previews_leave_shared_dependencies_and_tasks_unchanged(self):
        prepare("chain", self.out)
        case = self.check_template("chain")
        project = ProofProject.prepare(self.out, self.home / "round")
        initial = project.next()
        (leaf,) = initial["ready"]
        self.assertEqual(leaf["id"], "step")
        self.assertEqual(set(leaf["parents"]), {"two", "three"})
        early = {item["id"]: item for item in project.next(early=True)["ready"]}
        self.assertEqual(set(early), set(case["targets"]))
        for goal, dependencies in {
            "two": ["step"],
            "three": ["step", "two"],
            "chain": ["two", "three"],
        }.items():
            self.assertEqual(early[goal]["premises"], dependencies)
            preview = project.provisional(goal, dependencies, "")
            for dependency in dependencies:
                self.assertIn(f"«Demo.{dependency}»", preview)
                self.assertNotIn(f"import Demo.{dependency}", preview)
            target = project.context(goal)["target"]
            self.assertEqual(target["header"], case["targets"][goal]["header"])
            self.assertNotIn("check", target)
            self.assertNotIn(str(self.home), str(target))
        self.assertEqual(project.next(), initial)

    def test_output_does_not_overwrite_or_reuse_runs(self):
        self.out.mkdir()
        (self.out / "old").write_text("old", encoding="utf-8")
        with self.assertRaises(ValueError):
            prepare("nat", self.out)
        self.assertEqual((self.out / "old").read_text(), "old")
        with self.assertRaises(ValueError):
            prepare("compose", self.out / "child", runs=self.out)
        link = self.home / "link"
        link.symlink_to(self.out)
        with self.assertRaises(ValueError):
            prepare("nat", link)

    def test_local_git_cache_is_detached_and_only_copies_known_artifacts(self):
        root, cache = self.home / "packages", self.home / "cache"
        lib = root / "Sample"
        lib.mkdir(parents=True)
        git(lib, "init", "-q")
        (lib / ".gitignore").write_text(".lake/\nprivate/\n")
        (lib / "Sample.lean").write_text("import Init\n")
        git(lib, "add", ".")
        git(
            lib, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "fixture"
        )
        revision = git(lib, "rev-parse", "HEAD")
        pins = {"Sample": (revision, "https://example.org/sample.git")}
        (lib / "private").mkdir()
        (lib / "private/answer.lean").write_text("old answer")
        build = Path(".lake/build/lib/lean")
        (lib / build).mkdir(parents=True)
        for name in ("Sample.olean", "Sample.trace", "Old.olean", "Sample.md"):
            (lib / build / name).write_text(name)
        export_packages(root, cache, pins)
        copied = cache / "Sample"
        self.assertFalse((copied / "private").exists())
        self.assertEqual({p.name for p in (copied / build).iterdir()}, {"Sample.olean", "Sample.trace"})
        self.assertEqual(git(copied, "remote", "get-url", "origin"), pins["Sample"][1])
        self.assertFalse((copied / ".git/objects/info/alternates").exists())
        shutil.rmtree(root)
        export_packages(root, cache, pins)
        self.assertEqual(git(copied, "rev-parse", "HEAD"), revision)
        with self.assertRaises(ValueError):
            export_packages(root, cache, {"Sample": ("0" * 40, pins["Sample"][1])})
