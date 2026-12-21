"""Reuse Lake backgrounds in independent problem and paper runs without model calls."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
import zipfile

from cases.prepare import ROOT, TOOLCHAIN, small_workspace
from tenon_runtime.packages import git
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.state import Journal


class EnvironmentTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tenon background ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.home = self.root / "home"
        self.source = self.root / "library snapshot"

    def start(self, *args, code=0):
        result = subprocess.run(
            [
                sys.executable,
                str(ROOT / "bin/tenon"),
                "start",
                "--paused",
                "--json",
                "--home",
                str(self.home),
                "--owner",
                "human",
                "--environment",
                str(self.source),
                *map(str, args),
            ],
            cwd=self.root,
            capture_output=True,
            text=True,
            timeout=60,
        )
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        if code:
            return json.loads(result.stderr)["error"]
        row = json.loads(result.stdout)
        self.assertEqual(row["config"]["environment"], str(self.source))
        db = Journal.select(self.home, row["id"])
        self.assertFalse(db.agents())
        self.assertFalse((db.path / "input/main").exists())
        return ProofProject.open(db.project)

    def test_local_import_is_built_in_the_copy_only(self):
        dep = self.root / "shared"
        small_workspace(dep, "Shared")
        small_workspace(self.source, "Base", [("Shared", "../shared")])
        (dep / "Shared").mkdir()
        (dep / "Shared/First.lean").write_text("import Init\ndef Shared.foo : Nat := 1\n")
        (self.source / "Base").mkdir()
        (self.source / "Base/Local.lean").write_text("import Shared.First\ndef Base.nat := Shared.foo\n")
        (self.source / ".tenon").mkdir()
        (self.source / ".tenon/nodes.json").write_text("previous run")
        p = self.start("--problem", "test")
        context = p.context("problem")
        self.assertEqual(context["environment"], self.source.name)
        self.assertEqual(set(context["workspaces"]), {"shared", self.source.name})
        self.assertNotIn(str(self.root), str(context))
        self.assertFalse((p.root / self.source.name / ".tenon").exists())
        target = dict(
            workspace=self.source.name,
            file="Base/Second.lean",
            decl="Base.sample",
            header="import Base.Local\ntheorem Base.sample : Base.nat = 1 := by",
        )
        with self.assertRaisesRegex(ProofError, "只读"):
            p.declare("problem", dict(target, workspace="shared"))
        p.declare("problem", target)
        self.assertEqual(p.submit("problem", "rfl")["state"], "done")
        self.assertEqual(ProofProject.open(p.root).accept()["state"], "done")
        self.assertFalse((self.source / target["file"]).exists())
        self.assertFalse((dep / ".lake").exists())
        self.assertFalse((self.source / ".lake").exists())
        self.assertEqual((self.source / ".tenon/nodes.json").read_text(), "previous run")

    def test_only_a_clean_background_is_reused_and_lake_still_checks_it(self):
        small_workspace(self.source, "Base")
        (self.source / "Base").mkdir()
        source = self.source / "Base/Local.lean"
        source.write_text("import Init\ndef Base.nat := 1\n")
        target = dict(
            workspace=self.source.name,
            file="Base/Goal.lean",
            decl="Base.result",
            header="import Base.Local\ntheorem Base.result : Base.nat = 1 := by",
        )
        cache = self.home / "cache/background"

        def build(expected):
            p = self.start("--problem", "test")
            log = []
            p = ProofProject.open(p.root, log=log.append, background_cache=cache)
            p.declare("problem", target)
            stats = p.build("problem")
            self.assertIn("lake build +Base.Local", log)
            self.assertEqual(stats["cache"], expected)
            self.assertGreater(stats["duration_ms"], 0)
            base = p.root / p.environment
            self.assertFalse((base / ".tenon").exists())
            self.assertFalse((base / target["file"]).exists())
            self.assertFalse((base / ".lake/build/lib/lean/Base/Goal.olean").exists())
            return p

        first = build("miss")
        self.assertEqual(first.submit("problem", "rfl")["state"], "done")
        (archive,) = cache.glob("*.zip")
        with zipfile.ZipFile(archive) as z:
            self.assertTrue(all("/Base/Local." in name for name in z.namelist()))
            self.assertNotIn(
                str(first.root).encode(),
                z.read(next(name for name in z.namelist() if name.endswith(".trace"))),
            )
        second = build("hit")
        self.assertEqual(second.submit("problem", "rfl")["state"], "done")
        archive.write_bytes(b"truncated")
        build("miss")
        build("hit")
        source.write_text("import Init\ndef Base.nat := 2\n")
        changed = build("miss")
        with self.assertRaises(ProofError):
            changed.submit("problem", "rfl")
        self.assertFalse((self.source / ".lake").exists())

    def test_two_paper_runs_snapshot_independent_lean_configs(self):
        self.source.mkdir()
        (self.source / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage Lib\nlean_lib Lib\n")
        path = self.source / "Lib.lean"
        path.write_text("import Init\n")
        paper = self.root / "paper.tex"
        paper.write_text("one lemma")
        a = self.start("--paper", paper, "--problem", "first")
        path.write_text("import Lean\n")
        b = self.start("--paper", paper, "--problem", "second")
        self.assertNotEqual(a.root, b.root)
        self.assertEqual((a.root / a.environment / "Lib.lean").read_text(), "import Init\n")
        self.assertEqual((b.root / b.environment / "Lib.lean").read_text(), "import Lean\n")
        self.assertEqual((b.root / b.environment / "lean-toolchain").read_text().strip(), TOOLCHAIN)
        self.assertFalse((self.source / "lean-toolchain").exists())
        self.assertIn("lean_lib Lib", a.context("paper")["workspaces"][a.environment]["config"])

    def test_pinned_dependency_works_after_original_is_removed(self):
        small_workspace(self.source, "Catalog")
        dep = self.source / ".lake/packages/Attrs"
        dep.parent.mkdir(parents=True)
        small_workspace(dep, "Attrs")
        (dep / "Attrs").mkdir()
        (dep / "Attrs/Example.lean").write_text("import Init\ndef Attrs.foo : Nat := 7\n")
        (dep / ".gitignore").write_text(".lake/\n")
        git(dep, "init", "-q")
        git(dep, "add", ".")
        git(
            dep, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.org", "commit", "-qm", "fixture"
        )
        rev = git(dep, "rev-parse", "HEAD")
        url = str(self.root / "local-remote")
        with (self.source / "lakefile.toml").open("a") as f:
            f.write(f'[[require]]\nname="Attrs"\ngit="{url}"\nrev="{rev}"\n')
        lock = self.source / "lake-manifest.json"
        data = json.loads(lock.read_text())
        pkg = dict(
            type="git",
            name="Attrs",
            rev=rev,
            inputRev=rev,
            url=url,
            configFile="lakefile.toml",
            inherited=False,
            manifestFile="lake-manifest.json",
            scope="",
            subDir=None,
        )
        data["packages"] = [dict(pkg, rev="0" * 40)]
        lock.write_text(json.dumps(data))
        self.assertIn("版本", self.start("--problem", "test", code=2))
        data["packages"] = [pkg]
        lock.write_text(json.dumps(data))
        p = self.start("--problem", "test")
        # A second run only has a lock. It must let Lake resolve the dependency
        # in its own directory on first use, without invoking Lake on --paused.
        dep.rename(url)
        q = self.start("--problem", "test")
        shutil.rmtree(self.source)
        cache = Path(".lake/packages/Attrs")
        self.assertTrue((p.root / p.environment / cache).is_dir())
        self.assertFalse((q.root / q.environment / cache).exists())
        target = dict(
            workspace=p.environment,
            file="Catalog/Result.lean",
            decl="Catalog.sample",
            header="import Attrs.Example\ntheorem Catalog.sample : Attrs.foo = 7 := by",
        )
        q.declare("problem", target)
        q.build("problem")
        self.assertEqual(git(q.root / q.environment / cache, "rev-parse", "HEAD"), rev)
        # Checkpoints keep only the lock and sources. A parked proof may be
        # the first task after resume, before any model can request a build.
        shutil.rmtree(q.root / q.environment / ".lake")
        q.restore_packages()
        self.assertEqual(git(q.root / q.environment / cache, "rev-parse", "HEAD"), rev)
        shutil.rmtree(url)
        p.declare("problem", target)
        self.assertEqual(p.submit("problem", "rfl")["state"], "done")

    def test_nested_dependency_cannot_be_written_from_parent(self):
        small_workspace(self.source, "Base", [("Shared", "vendor")])
        small_workspace(self.source / "vendor", "Shared")
        p = self.start("--problem", "test")
        with self.assertRaisesRegex(ProofError, "嵌套"):
            p.declare(
                "problem",
                dict(
                    workspace=p.environment,
                    file="vendor/Result.lean",
                    decl="Base.result",
                    header="theorem Base.result : True := by",
                ),
            )

    def test_invalid_combinations_and_escaping_path_dependency(self):
        small_workspace(self.source, "Demo")
        self.assertIn("--environment", self.start("--case", self.root, code=2))
        self.assertIn("--environment", self.start("--plan", "old.json", code=2))
        self.assertIn("--toolchain", self.start("--problem", "test", "--toolchain", "wrong", code=2))
        (self.source / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"type": "path", "name": "Outside", "dir": "../../outside"}]})
        )
        self.assertIn("relative project", self.start("--problem", "test", code=2))
