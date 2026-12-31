"""Linux isolation checks with tiny, local fixtures only."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from tenon_runtime import linux_trace as backend, preset_audit as audit, axiom_paths as paths
from tenon_runtime.state import RunError


class TraceBoundary(unittest.TestCase):
    def test_no_access_outside_path_scope(self):
        with (
            patch.object(audit.sys, "platform", "linux"),
            patch.object(backend, "available", return_value=True),
        ):
            self.assertEqual(audit.path_backend(), "bubblewrap")
            with self.assertRaises(audit._Unavailable):
                audit._toolchain("leanprover/lean4:v4.35.0")
            with patch.object(subprocess, "Popen", side_effect=AssertionError):
                with self.assertRaises(audit._Unavailable):
                    audit._isolated(Path("/"), Path("/"), [], ["--version"])

    def test_unavailable_filter_stops_before_launch(self):
        with (
            patch.object(audit.sys, "platform", "linux"),
            patch.object(backend, "available", return_value=True),
            patch.object(backend, "_filter", side_effect=OSError("unavailable")),
            patch.object(subprocess, "Popen", side_effect=AssertionError),
        ):
            token = backend.PATH_REQUEST.set(True)
            try:
                with self.assertRaises(audit._Unavailable):
                    audit._isolated(Path("/"), Path("/"), [], ["--version"])
            finally:
                backend.PATH_REQUEST.reset(token)
        self.assertFalse(backend.PATH_REQUEST.get())


@unittest.skipUnless(
    backend.available() and os.environ.get("TENON_TEST_ISOLATION") == "1",
    "requires unprivileged server test environment",
)
class LinuxTrace(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name).resolve()
        self.stage = self.root / "stage"
        self.stage.mkdir(mode=0o700)
        self.token = backend.PATH_REQUEST.set(True)
        self.addCleanup(backend.PATH_REQUEST.reset, self.token)

    def test_network_credentials_private_files_and_resource_limits(self):
        # A fixture executable with a private Python library allows us to
        # assert the actual kernel policy, without any network connection.
        tool = self.root / "tool"
        (tool / "bin").mkdir(parents=True)
        shutil.copyfile(sys.executable, tool / "bin/lean")
        (tool / "bin/lean").chmod(0o700)
        ver = "python%d.%d" % sys.version_info[:2]
        lib = Path(sys.base_prefix) / "lib" / ver
        shutil.copytree(
            lib,
            tool / "lib" / ver,
            ignore=shutil.ignore_patterns(
                "site-packages", "dist-packages", "__pycache__", "test", "tests", "ensurepip"
            ),
        )
        (self.root / "outside").write_text("fixture")
        (self.stage / "input").write_text("unchanged")
        output = self.stage / "only-output"
        output.mkdir(mode=0o700)
        src = """
import errno, os, socket, resource, pathlib
p = pathlib.Path
assert p("input").read_text() == "unchanged"
assert not p("../outside").exists()
assert not p("/etc/passwd").exists()
assert os.getenv("TENON_TEST_CANARY") is None
assert os.environ["HOME"] == os.getcwd()
assert resource.getrlimit(resource.RLIMIT_AS)[0] <= (20 << 30)
assert resource.getrlimit(resource.RLIMIT_FSIZE)[0] <= (128 << 20)
assert resource.getrlimit(resource.RLIMIT_CPU)[0] <= 165
status = dict(line.split(":", 1) for line in p("/proc/self/status").read_text().splitlines())
assert not int(status["CapEff"], 16)
assert int(status["NoNewPrivs"]) == 1 and int(status["Seccomp"]) == 2
try:
    sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
except OSError as exc:
    assert exc.errno == errno.EPERM
else:
    raise AssertionError("Internet socket unexpectedly available")
for path in ("input", "/new", "./new"):
    try: p(path).write_text("changed")
    except OSError: pass
    else: raise AssertionError("unexpected write")
p("only-output/result").write_text("ok")
print("pass")
"""
        with (
            patch.dict(os.environ, TENON_TEST_CANARY="secret"),
            backend.launch(self.stage, tool, [], [], output, None, audit._Unavailable) as (cmd, fds, check),
        ):
            self.assertEqual(cmd[-1], "-j2")
            cmd[-1:] = ["-I", "-S", "-B", "-c", src]
            proc = subprocess.run(cmd, cwd=self.stage, capture_output=True, timeout=15, pass_fds=fds)
            check()
        self.assertEqual((proc.returncode, proc.stdout), (0, b"pass\n"), proc.stderr[:500])
        self.assertEqual((output / "result").read_text(), "ok")
        self.assertEqual((self.stage / "input").read_text(), "unchanged")

    def test_version_and_isolated_trace_with_validated_reuse(self):
        from tests.test_axiom_retry import TraceRetry

        test = TraceRetry()
        self.addCleanup(test.doCleanups)
        test.setUp()

        def record():
            return paths.PathRecord(self.root, "fixture", "test", "id", test.entries[0])

        first = record()
        result = test.read(True, first)
        self.assertEqual([s["decl"] for s in result], ["goal", "helper", "Classical.choice"])
        first.publish()
        again = record()
        with patch.object(subprocess, "Popen", side_effect=AssertionError):
            self.assertEqual(test.read(record=again), result)
            self.assertTrue(again.info["reused"])

    def test_probe_reads_precompiled_local_and_dependency_modules(self):
        tool = audit._toolchain("leanprover/lean4:v4.35.0")
        # Compile two synthetic modules, then probe from a fresh, empty stage.
        # Both build layouts must be visible in the sandbox, including the
        # cache-hit case which does not use stage/checked.
        deps = [tool / "lib/lean"]
        for name, source in [
            ("Helper", "import Init\ntheorem helper : True := Classical.choice ⟨True.intro⟩\n"),
            ("Example", "import Helper\ntheorem exampleGoal : True := helper\n"),
        ]:
            temp = self.root / name
            temp.mkdir(mode=0o700)
            audit._compile(temp, tool, deps, name, source)
            cache = temp / ".lake/build/lib/lean"
            cache.parent.mkdir(parents=True)
            (temp / "checked").rename(cache)
            deps.append(cache)
        before = paths._environment(deps)
        self.assertIsNotNone(before)
        targets = (("Example", "exampleGoal", ("Classical.choice",)),)
        (self.stage / "goals.json").write_text(json.dumps([(m, [n, ax]) for m, n, ax in targets]))
        probe = self.stage / "Trace.lean"
        probe.write_text(paths._PROBE)
        output = audit._isolated(self.stage, tool, deps, ["--run", probe.name, str(tool)])
        result = paths._parse_paths(output, targets, {"Example"}, {"Example"})
        path = result["exampleGoal", "Classical.choice"]
        self.assertEqual([step["decl"] for step in path], ["exampleGoal", "helper", "Classical.choice"])
        self.assertEqual([step["source"] for step in path], ["project", "dependency", "lean"])
        self.assertEqual(before, paths._environment(deps))

    def test_cancellation_and_timeout_release_process_group(self):
        tool = audit._toolchain("leanprover/lean4:v4.35.0")
        (self.stage / "Sleep.lean").write_text("def main : IO Unit := IO.sleep 60000\n")
        original = subprocess.Popen
        seen = []

        def start(*a, **kw):
            p = original(*a, **kw)
            seen.append(p)
            return p

        def cancel():
            if seen:
                raise audit._Unavailable("cancel", reason="cancelled")

        for check in (None, cancel):
            seen.clear()
            with patch.object(audit, "_TIMEOUT", 0.4), patch.object(subprocess, "Popen", side_effect=start):
                with self.assertRaises(RunError) as err:
                    audit._isolated(
                        self.stage, tool, [tool / "lib/lean"], ["--run", "Sleep.lean"], check=check
                    )
            self.assertIn("cancel" if check else "超时", str(err.exception))
            self.assertEqual(len(seen), 1)
            self.assertIsNotNone(seen[0].poll())
            end = time.monotonic() + 2
            while time.monotonic() < end:
                try:
                    os.killpg(seen[0].pid, 0)
                except ProcessLookupError:
                    break
                time.sleep(0.02)
            else:
                self.fail("trace worker still alive")

    def test_bad_library_bind_cannot_launch(self):
        tool = audit._toolchain("leanprover/lean4:v4.35.0")
        with patch.object(subprocess, "Popen", side_effect=AssertionError):
            with self.assertRaises(audit._Unavailable):
                audit._isolated(self.stage, tool, [self.root], ["--version"])
