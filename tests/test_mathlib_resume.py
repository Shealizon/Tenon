"""Real local Git objects. The fixture supplies the Lake boundary, never a server."""

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import threading
import unittest
from unittest.mock import patch

from tenon.portable import private
from tenon_runtime import mathlib_resume, presets
from tenon_runtime.packages import git
from tenon_runtime.protocol import DEFAULT_TOOLCHAIN, MATHLIB_URL, mathlib_cache_path
from tenon_runtime.state import RunError


class ResumeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.source = Path(tmp.name).resolve()

        def package(name, url, deps=None):
            repo = cls.source / name
            repo.mkdir()
            git(repo, "init", "-q", "--template=")
            git(repo, "remote", "add", "origin", url)
            (repo / "lean-toolchain").write_text(DEFAULT_TOOLCHAIN + "\n")
            (repo / "Mathlib.lean").write_text(f"-- fixture {name}\n")
            if deps is not None:
                (repo / "lake-manifest.json").write_text(json.dumps(dict(packages=deps)))
            author = ("-c", "user.name=Test", "-c", "user.email=x@example.invalid")
            git(repo, *author, "commit", "--allow-empty", "-qm", "old")
            git(repo, "add", ".")
            git(repo, *author, "commit", "-qm", "fixture")
            git(repo, "checkout", "-q", "--detach", "HEAD")
            git(repo, "gc", "--quiet", "--no-prune")
            return dict(type="git", name=name, url=url, rev=git(repo, "rev-parse", "HEAD"))

        deps = [package(f"d{i}", f"https://github.com/example/d{i}") for i in range(1, 6)]
        cls.packages = [package("mathlib", MATHLIB_URL, deps), *deps]
        cls.rev = cls.packages[0]["rev"]

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.root = mathlib_cache_path(self.home, DEFAULT_TOOLCHAIN, install=True)
        self.cache = self.root.parent / ".resume"
        self.rounds, self.stages, self.events = [], [], []
        self.cancel = threading.Event()
        self.disconnects = 0
        self.break_at = {}
        self.alter = lambda main, stage: None
        self.lock = dict(packages=self.packages)
        self.calls = 0
        self.orig = subprocess.Popen
        for mock in (
            patch.object(presets, "MATHLIB_REVISION", self.rev),
            patch.object(presets.subprocess, "Popen", self.local),
            patch.object(self.cancel, "wait", return_value=False),
        ):
            self.addCleanup(mock.stop)
            mock.start()

    def local(self, argv, **kwargs):
        if argv[0] != "lake":
            return self.orig(argv, **kwargs)
        self.assertFalse((self.root / "lake-manifest.json").exists())
        main = kwargs["cwd"]
        packages = main / ".lake/packages"
        self.stages.append(argv[1])
        script = "pass"
        if argv[1] == "update":
            self.calls += 1
            got = {}
            self.rounds.append(got)
            for item in self.packages:
                name = item["name"]
                dest = packages / name
                if dest.exists():
                    self.assertEqual(git(dest, "rev-parse", "HEAD"), item["rev"])
                    self.assertEqual(git(dest, "remote", "get-url", "origin"), item["url"])
                    self.assertEqual(git(dest, "rev-list", "--count", "HEAD"), "1")
                    self.assertFalse((dest / "private").exists())
                    self.assertFalse((dest / ".git/hooks").exists())
                    continue
                if self.calls <= self.disconnects and name == self.break_at.get(self.calls, "d5"):
                    dest.mkdir(parents=True)
                    (dest / "partial").touch()
                    self.alter(main, "fail")
                    script = "print('info: d5: cloning url');print('fatal: connection reset by peer');exit(1)"
                    break
                src = self.source / name
                shutil.copytree(src, dest)
                got[name] = sum(f.stat().st_size for f in dest.rglob("*") if f.is_file())
            else:
                (main / "lake-manifest.json").write_text(json.dumps(self.lock))
        elif argv[1] == "exe":
            self.assertEqual(argv[2:], ["cache", "get"])
            artifact = packages / "mathlib/.lake/build/lib/lean/Mathlib.olean"
            artifact.parent.mkdir(parents=True)
            artifact.write_bytes(b"fixture")
        else:
            self.assertEqual(argv[1:], ["env", "lean", "--stdin"])
            script = "import sys; assert sys.stdin.buffer.read() == b'import Mathlib\\n'"
        self.alter(main, argv[1])
        return self.orig([sys.executable, "-I", "-c", script], **kwargs)

    def install(self):
        return presets.dispatch(
            self.home, dict(action="install_mathlib"), progress=self.events.append, cancel=self.cancel
        )["systems"][0]["ready"]

    def interrupt(self):
        self.disconnects = 2
        with self.assertRaisesRegex(RunError, "连接被重置"):
            self.install()
        self.assertFalse(self.root.exists())
        self.assertNotIn(self.home, presets._preparing)
        self.assertFalse(list(self.root.parent.glob("tmp*")))

    def test_four_done_then_disconnect_and_later_manual_retry(self):
        def plant(main, stage):
            if stage == "fail" and self.calls == 1:
                root = main / ".lake/packages/d1"
                (root / "private").write_text("not tracked")
                (root / ".git/hooks").mkdir(exist_ok=True)
                (root / ".git/hooks/unused").touch()
                git(root, "config", "http.extraheader", "synthetic-private")

        self.alter = plant
        self.interrupt()
        self.assertTrue(all(private(p) for p in self.cache.iterdir()))
        self.assertEqual(len(list(self.cache.iterdir())), 5)
        self.assertTrue(self.install())
        self.assertEqual([list(x) for x in self.rounds], [["mathlib", "d1", "d2", "d3", "d4"], [], ["d5"]])
        self.assertEqual(self.stages, ["update", "update", "update", "exe", "env"])
        self.assertEqual(len(list(self.cache.iterdir())), 0)
        self.assertNotIn("synthetic-private", (self.root / ".lake/packages/d1/.git/config").read_text())
        self.assertNotIn("private", json.dumps(self.events))
        print("Synthetic local source bytes by attempt", json.dumps(self.rounds))

    def test_pending_retry_has_one_cancellable_owner(self):
        start, done = threading.Event(), threading.Event()
        other = threading.Event()
        outcomes = []
        home = self.home
        original = self.cancel

        def hold(delay):
            start.set()
            done.wait(4)

        def owner():
            try:
                self.install()
            except RunError as exc:
                outcomes.append(str(exc))

        self.disconnects = 1
        self.cancel.wait.side_effect = hold
        thread = threading.Thread(target=owner)
        thread.start()
        try:
            self.assertTrue(start.wait(10))
            other.set()
            with self.assertRaisesRegex(RunError, "正在准备"):
                presets.dispatch(home, dict(action="install_mathlib"), cancel=other)
            self.assertFalse(original.is_set())
            progress = presets.dispatch(home, dict(action="systems"))["systems"][0]
            self.assertFalse(progress["ready"])
            self.assertTrue(progress["progress"]["retry"])
        finally:
            original.set()
            done.set()
            thread.join(10)
        self.assertFalse(thread.is_alive())
        self.assertEqual(outcomes, ["已取消准备 Mathlib"])
        self.assertNotIn(home, presets._preparing)
        self.assertFalse(self.root.exists())
        self.assertEqual(self.calls, 1)
        self.cancel.clear()
        self.assertTrue(self.install())
        self.assertEqual(list(self.rounds[-1]), ["d5"])

    def test_second_interruption_can_add_verified_objects(self):
        self.break_at = {1: "d3", 2: "d5"}
        self.interrupt()
        self.assertTrue(self.install())
        self.assertEqual([list(r) for r in self.rounds], [["mathlib", "d1", "d2"], ["d3", "d4"], ["d5"]])

    def test_retry_no_second_request(self):
        self.disconnects = 1
        self.assertTrue(self.install())
        self.assertEqual(list(self.rounds[1]), ["d5"])
        self.assertEqual(sum(x.get("retry", False) for x in self.events), 1)

    def key(self, index):
        p = self.packages[index]
        args = [DEFAULT_TOOLCHAIN, self.rev, p["name"], p["url"], p["rev"]]
        return self.cache / sha256(json.dumps(args).encode()).hexdigest()

    def test_non_source_and_unpinned_checkouts_are_ignored(self):
        def contaminate(main, stage):
            if stage != "fail":
                return
            repo = main / ".lake/packages"
            git(repo / "d1", "remote", "set-url", "origin", "https://example.invalid/d1")
            (repo / "d2/.git/HEAD").write_text("0" * 40 + "\n")
            (repo / "d3/.git/objects/info/alternates").write_text("/unrelated\n")
            (repo / "d4/.git/HEAD").unlink()
            (repo / "mathlib/lake-manifest.json").write_text('{"packages":[]}')

        self.alter = contaminate
        self.disconnects = 1
        self.assertTrue(self.install())
        self.assertEqual(list(self.rounds[1]), ["d1", "d2", "d3", "d4", "d5"])

    def test_damage_wrong_rev_hardlink_and_bad_permissions(self):
        self.interrupt()
        self.assertNotEqual(self.packages[2]["rev"], self.packages[4]["rev"])
        pack = self.key(1)
        pack.write_bytes(pack.read_bytes()[:64])
        self.key(2).write_bytes(self.key(4).read_bytes())
        other = self.home / "unrelated"
        os.link(self.key(3), other)
        before = other.read_bytes()
        if os.name != "nt":
            self.key(4).chmod(0o644)
        self.assertTrue(self.install())
        self.assertEqual(
            list(self.rounds[2]), ["d1", "d2", "d3"] + ([] if os.name == "nt" else ["d4"]) + ["d5"]
        )
        self.assertEqual(other.read_bytes(), before)
        self.assertTrue(pack.exists())

    def test_trailing_bytes_never_reach_the_installer(self):
        self.interrupt()
        with self.key(0).open("ab") as pack:
            pack.write(b"unexpected")
        self.assertTrue(self.install())
        self.assertEqual(list(self.rounds[2]), [p["name"] for p in self.packages])

    def test_changed_chain_and_revision_never_consult_old_pack(self):
        self.interrupt()
        with TemporaryDirectory(dir=self.root.parent) as tmp:
            main = Path(tmp) / "main"
            main.mkdir()
            for version, rev in (("another", self.rev), (DEFAULT_TOOLCHAIN, "0" * 40)):
                with patch.object(mathlib_resume, "_git", side_effect=AssertionError("wrong generation")):
                    self.assertEqual(mathlib_resume.reuse(main, version, rev, lambda: None), ({}, []))
            other = self.home / "other"
            self.cache.rename(other)
            try:
                self.cache.symlink_to(other, target_is_directory=True)
            except OSError:
                if os.name != "nt":
                    raise
            else:
                self.assertEqual(
                    mathlib_resume.reuse(main, DEFAULT_TOOLCHAIN, self.rev, lambda: None), ({}, [])
                )
                self.assertEqual(len(list(other.iterdir())), 5)

    def test_untrusted_lock_never_sets_a_path(self):
        (self.home / "lean-toolchain").write_text(DEFAULT_TOOLCHAIN)
        item = self.packages[1]
        for bad in (
            dict(name="../outside"),
            dict(name="a:b"),
            dict(type="path"),
            dict(rev="v1"),
            dict(url="file:///other"),
            dict(url="https://token@github.com/x/y"),
            dict(name="MATHLIB"),
            dict(name="D1"),
        ):
            packages = [item, dict(self.packages[2], **bad)]
            (self.home / "lake-manifest.json").write_text(json.dumps(dict(packages=packages)))
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                mathlib_resume._pins(self.home, DEFAULT_TOOLCHAIN)

    def test_lock_drift_after_update_fails_before_cache(self):
        self.disconnects = 1
        self.lock = dict(packages=[*self.packages[:-1], dict(self.packages[-1], rev="f" * 40)])
        with self.assertRaisesRegex(RunError, "固定版本"):
            self.install()
        self.assertEqual(self.stages, ["update", "update"])
        self.assertFalse(self.root.exists())
        self.assertNotIn(self.home, presets._preparing)

    def test_concurrent_stop_during_pack_and_before_publish(self):
        orig = mathlib_resume._git

        def cancel_git(*args, **kw):
            if "pack-objects" in args:
                with self.assertRaisesRegex(RunError, "正在准备"):
                    presets.dispatch(self.home, dict(action="install_mathlib"))
                self.cancel.set()
            return orig(*args, **kw)

        self.disconnects = 1
        with patch.object(mathlib_resume, "_git", cancel_git), self.assertRaisesRegex(RunError, "取消"):
            self.install()
        self.assertFalse(any(self.cache.iterdir()))
        self.assertFalse(self.root.exists())
        self.cancel.clear()
        self.events = []

        def stop(row):
            if row["stage"] == "publish":
                self.cancel.set()

        with self.assertRaisesRegex(RunError, "取消"):
            presets.dispatch(self.home, dict(action="install_mathlib"), progress=stop, cancel=self.cancel)
        self.assertFalse(self.root.exists())
        self.assertNotIn(self.home, presets._preparing)
        self.cancel.clear()
        self.assertTrue(self.install())

    def test_older_checkout_unchanged_when_import_or_cache_invalid(self):
        self.root.mkdir(parents=True)
        marker = self.root / "existing"
        marker.write_bytes(b"old")

        def fail(main, stage):
            if stage == "env":
                (main / "lake-manifest.json").write_text("{}")

        self.alter = fail
        self.disconnects = 1
        with self.assertRaisesRegex(RunError, "锁定版本"):
            self.install()
        self.assertEqual(marker.read_bytes(), b"old")
        self.assertFalse((self.root.parent / self.rev / "main").exists())
        self.assertFalse(list(self.root.parent.glob("tmp*")))
