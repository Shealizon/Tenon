"""Axiom tracing is local, on demand, and independent of project acceptance."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import sys
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from tenon_runtime import axiom_paths as paths
from tenon_runtime.state import RunError


class TraceRetry(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(paths._checkpoint.cache_clear)
        self.addCleanup(paths._paths.cache_clear)
        self.root = root = Path(tmp.name).resolve()
        (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (root / "Helper.lean").write_text(
            "import Init\ntheorem helper : True := Classical.choice ⟨True.intro⟩\n"
        )
        (root / "Main.lean").write_text("import Helper\ntheorem goal : True := helper\n")
        self.entries = [
            dict(file="Main.lean", decl="goal", axioms=["Classical.choice"], content_hash="one"),
            dict(file="Other.lean", decl="other", axioms=["propext"], content_hash="two"),
        ]
        self.scope = root, "run", "goal", "fp"
        self.manifest = {f.name: paths.library._digest(f.read_bytes()) for f in root.glob("*.lean")}
        snapshot = patch.object(paths, "_manifest", return_value=self.manifest)
        snapshot.start()
        self.addCleanup(snapshot.stop)

    def read(self, rebuild=None, record=None):
        return paths.shortest(
            self.root,
            "rev",
            self.entries,
            "goal",
            "Classical.choice",
            rebuild=rebuild,
            scope=self.scope,
            record=record,
        )

    def fake_tool(self):
        tool = self.root / "tool"
        (tool / "bin").mkdir(parents=True)
        (tool / "bin/lean").write_bytes(b"tool")
        (tool / "lib/lean").mkdir(parents=True)
        stub = patch.object(paths.sandbox, "_toolchain", return_value=tool)
        stub.start()
        self.addCleanup(stub.stop)
        return tool

    def test_read_only_uses_only_requested_targets_disk_cache(self):
        self.fake_tool()
        with patch.object(paths.sandbox, "_isolated", side_effect=AssertionError):
            with self.assertRaises(paths.sandbox._Unavailable) as missing:
                self.read()
            self.assertEqual(missing.exception.reason, "cache")
            self.assertFalse(missing.exception.cache_mismatch)
        (self.root / ".tenon").mkdir()
        (self.root / ".tenon/audit-cache.json").write_text("{}")
        output = self.root / ".lake/build/lib/lean"
        output.mkdir(parents=True)
        for module in ("Main", "Helper"):
            for suffix in (".olean", ".trace"):
                (output / (module + suffix)).write_bytes(b"old")
        with patch.object(paths, "_check_modules", return_value=False) as check:
            with self.assertRaises(paths.sandbox._Unavailable) as mismatch:
                self.read()
            self.assertTrue(mismatch.exception.cache_mismatch)
            check.assert_called_once_with(self.root, {"Main", "Helper"})
        with (
            patch.object(paths, "_check_modules", return_value=True) as check,
            patch.object(paths.sandbox, "_check_version"),
            patch.object(paths.sandbox, "_compile", side_effect=AssertionError),
            patch.object(
                paths.sandbox,
                "_isolated",
                return_value=(
                    '[[{"decl":"goal","module":"Main","via":"root"},'
                    '{"decl":"Classical.choice","module":"Init.Core","via":"proof"}]]'
                ),
            ) as probe,
        ):
            self.assertEqual(self.read()[-1]["decl"], "Classical.choice")
            self.assertEqual(check.call_count, 2)
            self.read()
            self.assertEqual(probe.call_count, 1)
            (self.root / "tool/lib/lean/Init.olean").write_bytes(b"changed")
            self.read()
            self.assertEqual(probe.call_count, 2)
        with patch.object(paths, "_check_modules", return_value=False):
            with self.assertRaises(paths.sandbox._Unavailable):
                self.read()

    def test_path_record_bound_to_project_evidence_and_environment(self):
        tool = self.fake_tool()
        home = self.root / "home"

        def cache(run="run", fp="fp"):
            return paths.PathRecord(home, run, "goal", fp, self.entries[0])

        def miss(record, reason):
            with self.assertRaises(paths.sandbox._Unavailable) as missing:
                self.read(record=record)
            self.assertEqual(missing.exception.reason, "cache")
            self.assertEqual(record.info.get("cache_reason"), reason)

        with (
            patch.object(paths.sandbox, "_check_version"),
            patch.object(paths.sandbox, "_compile"),
            patch.object(
                paths.sandbox,
                "_isolated",
                return_value=(
                    '[[{"decl":"goal","module":"Main","via":"root"},'
                    '{"decl":"Classical.choice","module":"Init.Core","via":"proof"}]]'
                ),
            ) as probe,
        ):
            first = cache()
            trace = self.read(True, first)
            self.assertFalse(first.path.exists())  # The caller has not rechecked the receipt yet.
            with patch.object(paths, "write_private", side_effect=PermissionError):
                first.publish()
            miss(cache(), None)
            first.publish()
            self.assertEqual(self.read(record=cache()), trace)

            def records_only(spec, *, records_only=False):
                if not records_only:
                    raise paths.sandbox._Unavailable("not supported", reason="sandbox")
                return tool

            with (
                patch.object(paths.sandbox, "_toolchain", side_effect=records_only),
                patch.object(paths.sandbox, "_check_version", side_effect=AssertionError),
            ):
                old = cache()
                self.assertEqual(self.read(record=old), trace)
                self.assertTrue(old.info["reused"])
                for changed in (cache(fp="changed"), cache("other")):
                    with self.assertRaises(paths.sandbox._Unavailable) as err:
                        self.read(True, record=changed)
                    self.assertEqual(err.exception.reason, "sandbox")
            miss(cache("other"), None)
            miss(cache(fp="new"), "proof")
            with patch.dict(self.entries[0], content_hash="new"):
                miss(cache(), "proof")
            dep = tool / "lib/lean/Init.olean"
            dep.write_bytes(b"new")
            miss(cache(), "environment")
            dep.unlink()
            (tool / "bin/lean").write_bytes(b"new")
            miss(cache(), "environment")
            self.assertEqual(probe.call_count, 1)

    def test_reopening_joins_even_a_failing_request(self):
        self.fake_tool()
        started, joined = Event(), Event()
        original = paths.Future.result

        def wait_for_failure(task):
            joined.set()
            return original(task, timeout=5)

        def fail(*args):
            task = args[-1]
            task.mark("compile", index=2, total=2, module="Main")
            started.set()
            self.assertTrue(joined.wait(5))
            raise paths.sandbox._Unavailable("隔离核验超时", reason="compile")

        with patch.object(paths, "_read", side_effect=fail) as load, ThreadPoolExecutor(1) as pool:
            req = pool.submit(self.read, True)
            self.assertTrue(started.wait(5))
            self.assertEqual(paths.progress(self.scope)["module"], "Main")
            self.assertIsNone(paths.progress((*self.scope[:-1], "different")))
            with patch.object(paths.Future, "result", wait_for_failure):
                with self.assertRaisesRegex(RunError, "超时"):
                    self.read()
            with self.assertRaisesRegex(RunError, "超时"):
                req.result(timeout=5)
            self.assertEqual(load.call_count, 1)
            self.assertIsNone(paths.progress(self.scope))

    def test_only_matching_manual_check_can_be_cancelled_and_reuses_finished_modules(self):
        self.fake_tool()
        reopens = self.root, "run", None, "fp"
        started, stopped = Event(), Event()
        modules = []

        def compile(stage, tool, deps, module, source, check):
            modules.append(module)
            if module == "Main":
                started.set()
                self.assertTrue(stopped.wait(5))
                check()
            out = stage / "checked"
            out.mkdir(exist_ok=True)
            (out / (module + ".olean")).write_bytes(b"compiled")

        with (
            patch.object(paths.sandbox, "_check_version"),
            patch.object(paths.sandbox, "_compile", side_effect=compile),
            ThreadPoolExecutor(1) as pool,
        ):
            previous = None
            for _ in range(2):
                started.clear()
                stopped.clear()
                req = pool.submit(self.read, True)
                self.assertTrue(started.wait(5))
                status = paths.progress(reopens)
                self.assertEqual(status["goal"], "goal")
                self.assertEqual(status["axiom"], "Classical.choice")
                self.assertEqual(status["module"], "Main")
                self.assertNotEqual(status["check"], previous)
                self.assertFalse(paths.cancel(self.scope, previous))
                for i in range(4):
                    other = list(self.scope)
                    other[i] = "other"
                    self.assertIsNone(paths.progress(tuple(other)))
                    self.assertFalse(paths.cancel(tuple(other), status["check"]))
                self.assertFalse(paths.progress(self.scope)["cancelling"])
                previous = status["check"]
                self.assertTrue(paths.cancel(self.scope, previous))
                self.assertTrue(paths.progress(reopens)["cancelling"])
                stopped.set()
                with self.assertRaises(paths.sandbox._Unavailable) as failure:
                    req.result(timeout=5)
                self.assertEqual(failure.exception.reason, "cancelled")
                self.assertIsNone(paths.progress(reopens))
                self.assertFalse(paths.cancel(self.scope, previous))
            self.assertEqual(modules, ["Helper", "Main", "Main"])

    def test_ordinary_trace_is_not_a_cancellable_rebuild(self):
        self.fake_tool()

        def inspect(*args):
            self.assertIsNone(paths.progress((self.root, "run", None, "fp")))
            self.assertNotIn("check", paths.progress(self.scope))
            self.assertFalse(paths.cancel(self.scope, None))
            raise paths.sandbox._Unavailable("missing", reason="cache")

        with patch.object(paths, "_read", side_effect=inspect), self.assertRaisesRegex(RunError, "missing"):
            self.read()

    def test_checkpoint_is_bounded_and_invalidates_on_changed_inputs(self):
        tool = self.fake_tool()
        dep = tool / "lib/lean/Init.olean"
        dep.write_bytes(b"aa")
        compiled = []

        def compile(stage, tool, deps, module, source, **kwargs):
            compiled.append(module)
            out = stage / "checked"
            out.mkdir(exist_ok=True)
            (out / (module + ".olean")).write_bytes(b"compiled")
            if module == "Main":
                raise RunError("隔离核验超时")
            (out / "Helper.olean.private").write_bytes(b"private")

        def attempt(expected):
            compiled.clear()
            with self.assertRaisesRegex(RunError, "超时"):
                self.read(True)
            self.assertEqual(compiled, expected)

        both = ["Helper", "Main"]
        with (
            patch.object(paths.sandbox, "_check_version"),
            patch.object(paths.sandbox, "_compile", side_effect=compile),
        ):
            attempt(both)
            attempt(["Main"])
            before = dep.stat()
            dep.write_bytes(b"bb")
            os.utime(dep, ns=(before.st_atime_ns, before.st_mtime_ns))
            attempt(both)
            (tool / "bin/lean").write_bytes(b"changed")
            attempt(both)
            for name in ("Main.lean", "Helper.lean"):
                file = self.root / name
                file.write_text(file.read_text() + "-- changed\n")
                self.manifest[name] = paths.library._digest(file.read_bytes())
                attempt(both)
            paths._checkpoint.cache_clear()
            with patch.object(paths, "_MAX_CHECKPOINT", 10):
                attempt(both)
                attempt(both)
            self.assertEqual(paths._checkpoint.cache_info().maxsize, 1)

    @unittest.skipUnless(sys.platform == "darwin", "requires macOS Lean isolation")
    def test_real_isolated_compile_resumes_without_touching_project(self):
        original = paths.sandbox._compile
        seen = []

        def compile(stage, tool, deps, module, source, **kwargs):
            seen.append(module)
            if seen == ["Helper", "Main"]:
                raise RunError("隔离核验超时")
            return original(stage, tool, deps, module, source, **kwargs)

        before = {f.name: f.read_bytes() for f in self.root.iterdir()}
        with patch.object(paths.sandbox, "_compile", side_effect=compile):
            with self.assertRaises(paths.sandbox._Unavailable) as failure:
                self.read(True)
            self.assertEqual(failure.exception.progress["index"], 2)
            self.assertTrue(failure.exception.progress["manual"])
            with self.assertRaises(paths.sandbox._Unavailable) as reopened:
                self.read()
            self.assertEqual(reopened.exception.progress, failure.exception.progress)
            self.assertEqual(reopened.exception.reason, "compile")
            self.assertEqual(seen, ["Helper", "Main"])
            path = self.read(True)
            self.assertEqual([s["decl"] for s in path], ["goal", "helper", "Classical.choice"])
            self.assertEqual(self.read(), path)
        self.assertEqual(seen, ["Helper", "Main", "Main"])
        self.assertEqual({f.name: f.read_bytes() for f in self.root.iterdir()}, before)
