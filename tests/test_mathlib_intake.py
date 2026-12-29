"""Mathlib selection and recovery with local git fixtures, without models or Lean."""

from contextlib import contextmanager, redirect_stderr
import errno
import io
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import threading
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from cases.prepare import TOOLCHAIN, small_workspace
from tenon.plan import Plan
from tenon_runtime import cli, commission, mathlib_warm, presets, startup
from tenon_runtime.checkpoints import list_checkpoints
from tenon_runtime.packages import git
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import mathlib_cache_path, mathlib_environment
from tenon_runtime.recovery import inspect_run, repair_mathlib
from tenon_runtime.state import Journal, RunError, run_ids


class MathlibIntakeTests(unittest.TestCase):
    request = "以附件为原文，用 Lean 4 和 Mathlib 尝试形式化论文的核心反例证明。"

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.base = mathlib_cache_path(self.home, TOOLCHAIN)
        launcher = patch("tenon_runtime.runtime.launch", side_effect=AssertionError("no model calls"))
        launcher.start()
        self.addCleanup(launcher.stop)

    def register(self):
        self.base.parent.mkdir(parents=True)
        small_workspace(self.base, "Main")
        package = self.base / ".lake/packages/mathlib"
        package.mkdir(parents=True)
        (package / "Mathlib.lean").write_text("import Init\n")
        (package / ".gitignore").write_text(".lake/\n")
        artifact = package / ".lake/build/lib/lean/Mathlib.olean"
        artifact.parent.mkdir(parents=True)
        artifact.write_bytes(b"fixture")
        git(package, "init", "-q")
        git(package, "add", ".")
        git(
            package,
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.org",
            "commit",
            "-qm",
            "fixture",
        )
        rev = git(package, "rev-parse", "HEAD")
        url = "https://github.com/leanprover-community/mathlib4"
        with (self.base / "lakefile.toml").open("a") as out:
            out.write(f'\n[[require]]\nname = "mathlib"\ngit = "{url}"\nrev = "{rev}"\n')
        manifest = self.base / "lake-manifest.json"
        data = json.loads(manifest.read_text())
        data["packages"] = [dict(type="git", name="mathlib", url=url, rev=rev)]
        manifest.write_text(json.dumps(data))
        return package

    def create(self, **data):
        with patch.object(mathlib_warm, "prewarm") as refill:
            row = commission.create(self.home, data)
        if data.get("system_env") == "mathlib":
            refill.assert_called_once_with(self.home)
        return Journal.select(self.home, row["id"])

    def test_system_environments_are_read_only_and_explicit_basic_wins(self):
        result = presets.dispatch(self.home, dict(action="list"))
        self.assertEqual(result["presets"], [])
        self.assertEqual(
            [(p["id"], p["default"], p["ready"]) for p in result["systems"]],
            [("mathlib", True, False), ("basic", False, True)],
        )
        with patch.object(presets, "_lake", side_effect=AssertionError("no silent download")):
            with self.assertRaises(RunError):
                self.create(problem="研究", system_env="mathlib")
            for collision in (
                dict(environment="/tmp"),
                dict(preset={}),
                dict(reuse="20260101-120000-1234567890"),
            ):
                with self.assertRaises(RunError):
                    self.create(problem="研究", system_env="basic", **collision)
            db = self.create(problem="不要使用 Mathlib", system_env="basic")
        self.assertNotIn("environment", db.info()["config"])
        self.assertEqual(commission.template(self.home, db.id)["system_env"], "basic")
        self.assertEqual(
            presets.dispatch(self.home, dict(action="list", run=db.id))["current"]["id"], "basic"
        )
        with self.assertRaises(RunError):
            presets.dispatch(self.home, dict(action="install_mathlib", revision="other"))
        with self.assertRaises(RunError):
            presets.dispatch(self.home, dict(action="install_mathlib", progress=True))

    def test_mathlib_cache_progress_does_not_count_failed_transfers_twice(self):
        chunks = iter(
            [
                b"\xe2\x9c\x94 [7/23] Built Cache.IO\n[23/23] Built cache:exe\nAttempting to download 42 file(s) from private-url\n",
                b"\rDownloaded: 10 file(s) [attempted 12/4",
                b"2 = 28%, 512 KB/s]\x1b[K",
                b"\rDownloaded: 40 file(s) [attempted 42/42 = 100%]\n",
                b"Attempting to download 2 file(s) from private-url\n",
                b"\rDownloaded: 2 file(s) [attempted 2/2 = 100%]\n",
                b"Decompressed 42 file(s)\n",
                b"\rDownloaded: 3 file(s) [attempted 2/2 = 100%]\n",
            ]
        )
        events = []

        class Stream:
            def read1(self, size):
                return next(chunks, b"")

        presets._cache_progress(Stream(), events.append)
        self.assertEqual(
            events,
            [
                dict(stage="build", done=7, total=23),
                dict(stage="index"),
                dict(stage="download", done=0, total=42),
                dict(stage="download", done=10, total=42),
                dict(stage="download", done=40, total=42),
                dict(stage="download", done=42, total=42),
                dict(stage="unpack"),
            ],
        )

    def test_mathlib_cache_streams_stderr_before_exit_and_preserves_failure(self):
        # A real local pipe, no Lake, network or model. The child cannot finish
        # until the callback has observed a carriage-return-only status.
        child = """
from pathlib import Path
import sys, time
print('Attempting to download 5 file(s) from private-url', flush=True)
print('\\rDownloaded: 3 file(s) [attempted 4/5 = 80%]', end='', file=sys.stderr, flush=True)
for _ in range(200):
    if Path('ack').exists():
        Path('seen').touch()
        break
    time.sleep(.01)
sys.exit(1)
"""
        events = []
        spawn = subprocess.Popen

        def local(argv, **kwargs):
            self.assertEqual(argv, ["lake", "exe", "cache", "get"])
            return spawn([sys.executable, "-I", "-c", child], **kwargs)

        def progress(item):
            events.append(item)
            if item.get("done") == 3:
                (self.home / "ack").touch()

        with patch.object(presets.subprocess, "Popen", side_effect=local):
            with self.assertRaisesRegex(RunError, "准备 Mathlib 失败"):
                presets._lake(self.home, "exe", "cache", "get", progress=progress)
        self.assertTrue((self.home / "seen").exists())
        self.assertEqual(events[-1], dict(stage="download", done=3, total=5))

    def test_mathlib_retry_whitelist_and_one_deadline(self):
        prefix = b"info: dep: fetching updates\r"
        reset = b"fatal: recv failure: connection was reset\n"
        for raw, status, count in (
            (prefix + reset, 1, 2),
            (b"info: dep: cloning url\nfatal: connection timed out", 1, 2),
            (prefix + b"fatal: unexpected disconnect", 1, 2),
            (prefix + b"fatal: early EOF", 1, 1),
            (prefix + reset + b"remote: Authentication failed", 1, 1),
            (prefix + b"fatal: command failed", 1, 1),
            (prefix + reset + b"fatal: Authentication failed", 1, 1),
            (prefix + reset + b"fatal: SSL certificate problem", 1, 1),
            (b"fatal: permission denied\n" + prefix + reset, 1, 1),
            (prefix + reset + b"fatal: returned error: 403", 1, 1),
            (prefix + b"fatal: could not resolve host", 1, 1),
            (prefix + b"fatal: no space left on device", 1, 1),
            (b"info: dep: checking out x\n" + reset, 1, 1),
            (reset, 1, 1),
            (prefix + reset, -9, 1),
        ):
            events = []
            with (
                self.subTest(raw=raw, status=status),
                patch.object(presets.subprocess, "Popen") as popen,
                patch.object(presets.time, "sleep"),
                patch.object(presets, "_lake", wraps=presets._lake) as lake,
            ):
                proc = popen.return_value.__enter__.return_value
                proc.returncode = status

                def child(*args, **kwargs):
                    proc.stdout = io.BytesIO(raw)
                    return popen.return_value

                popen.side_effect = child
                with self.assertRaises(presets.MathlibInstallError):
                    presets.dispatch(self.home, {"action": "install_mathlib"}, progress=events.append)
                self.assertEqual(lake.call_count, count)
                self.assertEqual(len({c.kwargs["deadline"] for c in lake.call_args_list}), 1)
                self.assertEqual(sum(row.get("retry", False) for row in events), count - 1)
                self.assertFalse(self.base.exists())
                self.assertNotIn(self.home, presets._preparing)

    def test_mathlib_retry_lock_cancel_and_timeout(self):
        for mode in ("stop", "timeout"):
            cancel = threading.Event()
            clock = [100]

            def report(row):
                if row.get("retry"):
                    with self.assertRaisesRegex(RunError, "正在准备"):
                        presets.dispatch(self.home, {"action": "install_mathlib"})
                    if mode == "stop":
                        cancel.set()
                    else:
                        clock[0] += 1801

            with (
                patch.object(presets.time, "monotonic", lambda: clock[0]),
                patch.object(presets.subprocess, "Popen") as popen,
            ):
                proc = popen.return_value.__enter__.return_value
                proc.stdout = io.BytesIO(b"info: dep: cloning x\nfatal: connection reset by peer\n")
                proc.returncode = 1
                with self.assertRaisesRegex(RunError, "取消" if mode == "stop" else "超时"):
                    presets.dispatch(self.home, {"action": "install_mathlib"}, progress=report, cancel=cancel)
                self.assertEqual(popen.call_count, 1)
            self.assertFalse(self.base.exists())
            self.assertNotIn(self.home, presets._preparing)

    def test_mathlib_stop_silent_child(self):
        spawn, cancel, children = subprocess.Popen, threading.Event(), []

        def local(argv, **kwargs):
            children.append(spawn([sys.executable, "-I", "-c", "import time;time.sleep(10)"], **kwargs))
            cancel.set()
            return children[-1]

        with patch.object(presets.subprocess, "Popen", side_effect=local):
            with self.assertRaisesRegex(RunError, "取消"):
                presets.dispatch(self.home, dict(action="install_mathlib"), cancel=cancel)
        self.assertIsNotNone(children[0].poll())
        self.assertFalse(self.base.exists())
        self.assertNotIn(self.home, presets._preparing)

    def test_mathlib_cache_timeout_stops_lake(self):
        with (
            patch.object(presets.subprocess, "Popen") as popen,
            patch.object(presets, "_cache_progress", side_effect=presets.FutureTimeout),
            patch.object(presets, "kill_tree") as stop,
        ):
            with self.assertRaisesRegex(RunError, "超时") as raised:
                presets._lake(self.home, "exe", "cache", "get", progress=lambda item: None)
            stop.assert_called_once_with(popen.return_value.__enter__.return_value)
        self.assertEqual(raised.exception.diagnostic, dict(stage="build", reason="timeout"))

    def test_mathlib_download_failure_after_decompression_retains_real_stage(self):
        # The pinned client drains the unpack queue even on a transfer failure.
        output = (
            b"Attempting to download 3 file(s) from https://private-url/?token=private-key\r\n"
            b"Could not resolve host: private-url\nDecompressed 2 file(s)\r\n"
            b"1 download(s) failed\nDownloading 1 files failed\n"
        )
        with patch.object(presets.subprocess, "Popen") as popen:
            proc = popen.return_value.__enter__.return_value
            proc.stdout, proc.returncode = io.BytesIO(output), 7
            with self.assertRaises(presets.MathlibInstallError) as raised:
                presets._lake(self.home, "exe", "cache", "get", progress=lambda row: None)
        self.assertEqual(raised.exception.diagnostic, dict(stage="download", reason="network", exit_code=7))
        self.assertNotIn("private", str(raised.exception))

    def test_mathlib_failed_unpack_reports_only_safe_fields_during_cleanup(self):
        lake = presets._lake

        def install(folder, *args, **kwargs):
            if args == ("update",):
                dep = dict(type="git", name="mathlib", rev=presets.MATHLIB_REVISION)
                (folder / "lake-manifest.json").write_text(json.dumps(dict(packages=[dep])))
                return
            self.assertEqual(args, ("exe", "cache", "get"))
            return lake(folder, *args, **kwargs)

        events = []
        with patch.object(presets, "_lake", install), patch.object(presets.subprocess, "Popen") as popen:
            proc = popen.return_value.__enter__.return_value
            proc.returncode = 9
            proc.stdout = io.BytesIO(
                b"Still decompressing downloaded files...\r\n"
                b"C:\\Users\\private\\work.ltar: Sharing violation\n1 decompression(s) failed\n"
            )
            with self.assertRaises(presets.MathlibInstallError) as raised:
                presets.dispatch(self.home, {"action": "install_mathlib"}, progress=events.append)
        expected = dict(stage="unpack", reason="locked", exit_code=9)
        self.assertEqual(raised.exception.diagnostic, expected)
        self.assertEqual(events[-1], dict(expected, cleaning=True))
        self.assertNotIn("private", str(raised.exception) + json.dumps(events))
        self.assertNotIn(self.home, presets._preparing)
        self.assertFalse(self.base.exists())

    def test_mathlib_cli_reports_windows_io_failure_without_paths_or_fake_exit_code(self):
        failure = OSError(errno.EACCES, "private message", r"C:\Users\private\cache")
        failure.winerror = 206
        with patch.object(presets, "_lake", side_effect=failure), redirect_stderr(io.StringIO()) as err:
            code = cli.main(["--home", str(self.home), "preset", "install", "mathlib", "--json"])
        self.assertEqual(code, 2)
        self.assertEqual(json.loads(err.getvalue())["diagnostic"], dict(stage="deps", reason="path_too_long"))
        self.assertNotIn("private", err.getvalue())

    def test_mathlib_unknown_error_never_guesses_the_cause(self):
        with patch.object(presets.subprocess, "Popen") as popen:
            proc = popen.return_value.__enter__.return_value
            proc.stdout, proc.returncode = io.BytesIO(b"private failure"), 1
            with self.assertRaises(presets.MathlibInstallError) as raised:
                presets._lake(self.home, "update")
        self.assertEqual(raised.exception.diagnostic, dict(stage="deps", reason="command", exit_code=1))
        self.assertNotIn("private", str(raised.exception))

    def test_dependency_signals_are_explicit_and_never_expose_remote_output(self):
        for signal, code in (
            (b"SSL certificate problem: unable to get local issuer certificate", "certificate"),
            (b"Authentication failed", "auth"),
            (b"could not resolve host", "dns"),
            (b"connection reset by peer", "reset"),
            (b"unexpected disconnect while reading sideband packet", "incomplete"),
            (b"TLS handshake failed", "tls"),
            (b"connection timed out", "connect_timeout"),
            (b"failed with no more details", None),
        ):
            with self.subTest(code=code), patch.object(presets.subprocess, "Popen") as popen:
                proc = popen.return_value.__enter__.return_value
                proc.stdout = io.BytesIO(
                    b"info: mathlib: cloning https://private-user:private-key@example.invalid/\r\n"
                    b"fatal: unable to access 'https://private-host/?token=private-key': "
                    + signal
                    + b"\r\nerror: external command 'git' exited with code 128"
                )
                proc.returncode = 1
                with self.assertRaises(presets.MathlibInstallError) as raised:
                    presets._lake(self.home, "update")
                item = raised.exception.diagnostic
                self.assertEqual(
                    (item["stage"], item["git_step"], item.get("detail_code")), ("deps", "clone", code)
                )
                self.assertEqual((item["git_exit_code"], item["exit_code"]), (128, 1))
                self.assertNotIn("private", str(raised.exception) + json.dumps(item))
                env = popen.call_args.kwargs["env"]
                self.assertEqual(env["GIT_ALLOW_PROTOCOL"], "https")
                self.assertEqual(env["GIT_TERMINAL_PROMPT"], "0")
                self.assertNotIn("GIT_SSL_NO_VERIFY", env)
                self.assertNotIn("GIT_TRACE", env)

    def test_dependency_exit_not_inferred_or_carried_across_commands(self):
        diag = dict(stage="deps", reason="command")
        presets._cache_progress(
            io.BytesIO(
                b"fatal: early EOF\ninfo: mathlib: checking out revision private\n"
                b"error: external command 'git' exited with code 9999\n"
                b"error: external command 'curl' exited with code 128\n"
                + b"x" * 16385
                + b"error: external command 'git' exited with code 128\n"
            ),
            None,
            diag,
        )
        self.assertEqual(diag, dict(stage="deps", reason="command", git_step="checkout"))

    def test_dependency_progress_split_cr_and_atomic_git_exit(self):
        class SplitPipe(io.BytesIO):
            def read1(self, size):
                return super().read1(min(size, 7))

        pipe = SplitPipe(
            b"progress\r" * 2000
            + b"info: mathlib: fetching updates\r"
            + b"error: RPC failed; curl 92 HTTP/2 stream 3 was not closed cleanly\r\n"
            + b"error: external command 'git' exited with code 128"
        )
        diag = dict(stage="deps", reason="command")
        presets._cache_progress(pipe, None, diag)
        self.assertEqual(
            diag,
            dict(
                stage="deps", reason="command", git_step="fetch", detail_code="incomplete", git_exit_code=128
            ),
        )

    def test_mathlib_windows_error_codes_in_localized_logs(self):
        for code, expected in (
            (5, "access"),
            (32, "locked"),
            (33, "locked"),
            (112, "space"),
            (206, "path_too_long"),
        ):
            with self.subTest(code=code), patch.object(presets.os, "name", "nt"):
                self.assertEqual(presets._mathlib_reason(f"错误 (OS error {code})".encode()), expected)
                self.assertEqual(presets._mathlib_reason(f"[WinError {code}]".encode()), expected)
        with patch.object(presets.os, "name", "posix"):
            self.assertIsNone(presets._mathlib_reason(b"os error 32"))

    def test_mathlib_transfer_error_cannot_explain_failed_extraction(self):
        with patch.object(presets.subprocess, "Popen") as popen:
            proc = popen.return_value.__enter__.return_value
            proc.stdout = io.BytesIO(b"Could not resolve host: private\n1 decompression(s) failed\n")
            proc.returncode = 1
            with self.assertRaises(presets.MathlibInstallError) as raised:
                presets._lake(self.home, "exe", "cache", "get")
        self.assertEqual(raised.exception.diagnostic, dict(stage="unpack", reason="command", exit_code=1))

    def test_system_mathlib_is_pinned_and_import_checked_before_intake(self):
        package = self.register()
        revision = git(package, "rev-parse", "HEAD")
        previous = ProofProject._run
        calls = []

        def run(project, *args, **kwargs):
            if args[0] != "lake":
                return previous(project, *args, **kwargs)
            self.assertEqual(args, ("lake", "env", "lean", "--stdin"))
            self.assertEqual(kwargs["data"], "import Mathlib\n")
            self.assertNotEqual(kwargs["cwd"], self.base)
            calls.append(kwargs["cwd"])
            if len(calls) == 1:
                raise ProofError("missing")

        with self.assertRaises(RunError):
            self.create(problem="research", system_env="mathlib")
        with patch.object(startup, "MATHLIB_REVISION", revision), patch.object(ProofProject, "_run", run):
            with self.assertRaisesRegex(RunError, "导入失败"):
                self.create(problem="research", system_env="mathlib")
            self.assertEqual(list(run_ids(self.home)), [])
            db = self.create(problem="research", system_env="mathlib")
        self.assertEqual(len(calls), 2)
        self.assertFalse(db.agents())
        self.assertEqual(db.info()["config"]["mathlib_revision"], revision)
        self.assertEqual(
            presets.dispatch(self.home, dict(action="list", run=db.id))["current"]["revision"], revision
        )
        template = commission.template(self.home, db.id)
        self.assertEqual((template["system_env"], template["environment"]), ("mathlib", ""))

    def test_install_is_atomic_and_retryable(self):
        package = self.register()
        revision = git(package, "rev-parse", "HEAD")
        source = self.base.rename(self.home / "source")
        calls = []

        def lake(folder, *args, data=None, progress=None, **opts):
            calls.append((args, data))
            self.assertFalse(self.base.exists())
            if args == ("update",):
                shutil.copytree(source / ".lake", folder / ".lake")
                shutil.copyfile(source / "lake-manifest.json", folder / "lake-manifest.json")
            if args[0] == "exe" and progress:
                progress(dict(stage="download", done=3, total=3))
                system = presets.dispatch(self.home, dict(action="systems"))["systems"][0]
                self.assertFalse(system["ready"])
                current = system["progress"]
                self.assertGreaterEqual(current.pop("elapsed"), 0)
                self.assertEqual(current, dict(stage="download", done=3, total=3))
            if len(calls) == 2:
                raise RunError("cannot fetch")
            if len(calls) == 5:
                raise RunError("cannot import")

        events = []
        with patch.object(presets, "MATHLIB_REVISION", revision), patch.object(presets, "_lake", lake):
            with self.assertRaisesRegex(RunError, "cannot fetch"):
                presets.dispatch(self.home, dict(action="install_mathlib"))
            self.assertFalse(self.base.exists())
            with self.assertRaisesRegex(RunError, "cannot import"):
                presets.dispatch(self.home, dict(action="install_mathlib"), progress=events.append)
            self.assertFalse(self.base.exists())
            self.assertEqual(events.pop(), dict(stage="verify", cleaning=True))
            self.assertEqual([e["stage"] for e in events], ["deps", "build", "download", "verify"])
            self.assertNotIn(self.home, presets._preparing)
            events.clear()
            result = presets.dispatch(self.home, dict(action="install_mathlib"), progress=events.append)
            self.assertEqual([e["stage"] for e in events], ["deps", "build", "download", "verify", "publish"])
            self.assertTrue(result["systems"][0]["ready"])
            presets.dispatch(self.home, dict(action="install_mathlib"))
        self.assertEqual(len(calls), 8)
        self.assertEqual(calls[-1], (("env", "lean", "--stdin"), "import Mathlib\n"))

    def test_system_preset_detects_incomplete_cache_and_unexpected_packages(self):
        package = self.register()
        revision = git(package, "rev-parse", "HEAD")
        with patch.object(presets, "MATHLIB_REVISION", revision):

            def ready():
                return presets.dispatch(self.home, dict(action="systems"))["systems"][0]["ready"]

            self.assertTrue(ready())
            artifact = package / ".lake/build/lib/lean/Mathlib.olean"
            artifact.unlink()
            self.assertFalse(ready())
            artifact.write_bytes(b"fixture")
            lock = self.base / "lake-manifest.json"
            data = json.loads(lock.read_bytes())
            data["packages"].append(dict(data["packages"][0], name="other"))
            (package.parent / "other/.git").mkdir(parents=True)
            lock.write_text(json.dumps(data))
            self.assertFalse(ready())

    @contextmanager
    def warm_fixture(self, probe=None, *, with_docs=False):
        package = self.register()
        if with_docs:
            (package / "docs").mkdir()
            (package / "README.md").write_text("fixture")
            (package / "docs/README.md").symlink_to("../README.md")
            git(package, "add", ".")
            git(
                package,
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.org",
                "commit",
                "-qm",
                "tracked documentation",
            )
            manifest = self.base / "lake-manifest.json"
            config = self.base / "lakefile.toml"
            old = json.loads(manifest.read_bytes())["packages"][0]["rev"]
            for path in (config, manifest):
                path.write_text(path.read_text().replace(old, git(package, "rev-parse", "HEAD")))
        revision = git(package, "rev-parse", "HEAD")
        calls = []
        previous = ProofProject._run

        def run(project, *args, **kw):
            if args[0] != "lake":
                return previous(project, *args, **kw)
            self.assertEqual((args, kw["data"]), (("lake", "env", "lean", "--stdin"), "import Mathlib\n"))
            self.assertNotEqual(kw["cwd"], self.base)
            calls.append(kw)
            if probe:
                probe(kw["cwd"])

        with (
            patch.object(mathlib_warm, "MATHLIB_REVISION", revision),
            patch.object(startup, "MATHLIB_REVISION", revision),
            patch.object(ProofProject, "_run", run),
        ):
            yield calls

    def test_browser_setup_receipt_retries_without_launch_or_key_grant(self):
        jobs = []

        def reserve(work, request, *, pass_fds, key_home):
            self.assertIsNone(key_home)
            self.assertEqual(pass_fds, (request["fd"],))
            jobs.append((work, dict(request, fd=os.dup(request["fd"]))))

        def finish():
            work, request = jobs.pop()
            work(request)

        files = [dict(name="source.tex", content="a paper")]
        data = dict(problem="new", files=files, system_env="mathlib", request_id="p" * 32)
        with (
            self.warm_fixture() as calls,
            patch.object(commission.background, "spawn", reserve),
            patch.object(mathlib_warm, "prewarm"),
            patch("tenon_runtime.project_actions._finish_submission") as launch,
        ):
            first = commission.submit(self.home, data)
            self.assertTrue(first["preparing"])
            journal = Journal.select(self.home, first["id"])
            self.assertEqual(journal.info()["state"], "preparing")
            self.assertEqual(commission.submit(self.home, data), {"id": journal.id})
            self.assertEqual(len(jobs), 1)
            with patch.object(commission, "_prepare", side_effect=RunError("导入失败")):
                finish()
            self.assertEqual(journal.info()["state"], "setup_failed")
            self.assertEqual(commission.template(self.home, journal.id)["files"], files)
            self.assertEqual(commission.submit(self.home, data), {"id": journal.id})
            self.assertFalse(jobs)
            attempt = dict(data, request_id="r" * 32)
            retry = commission.submit(self.home, attempt)
            self.assertNotEqual(retry["id"], journal.id)
            finish()
            ready = Journal.select(self.home, retry["id"])
            self.assertEqual(ready.info()["state"], "paused")
            self.assertFalse(ready.agents())
            self.assertEqual(commission.submit(self.home, attempt), {"id": ready.id})
            self.assertEqual(len(calls), 1)
            self.assertFalse(jobs)
            launch.assert_not_called()

    def test_standby_moves_once_and_keeps_new_projects_private(self):
        self.assertEqual(mathlib_warm.status(self.home)["state"], "missing")
        self.assertFalse(mathlib_warm.prewarm(self.home))
        with self.warm_fixture(with_docs=True) as calls:
            marks = []
            result = mathlib_warm.warm(self.home, progress=lambda stage, **data: marks.append(stage))
            self.assertEqual(result["state"], "ready")
            self.assertEqual(marks, ["environment", "copy", "import", "seal", "ready"])
            self.assertEqual(mathlib_warm.warm(self.home), result)
            self.assertFalse(mathlib_warm.prewarm(self.home))
            self.assertEqual(list(run_ids(self.home)), [])
            local = mathlib_warm._slot(self.home) / "main"
            package = Path(".lake/packages/mathlib")
            old = (local / package).stat().st_ino
            other = self.home / "自选保存目录"
            other.mkdir()
            db = self.create(problem="new", system_env="mathlib", location=str(other))
            self.assertEqual(db.path.parent, other)
            self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "warm")
            self.assertEqual(mathlib_warm.status(self.home)["state"], "empty")
            self.assertEqual((db.project / "main" / package).stat().st_ino, old)
            self.assertNotEqual(old, (self.base / package).stat().st_ino)
            self.assertFalse((db.project / "receipt.json").exists())
            self.assertFalse(db.agents())
            (db.project / "main" / package / "Mathlib.lean").write_text("-- isolated")
            self.assertEqual((self.base / package / "Mathlib.lean").read_text(), "import Init\n")
            second = self.create(problem="second", system_env="mathlib")
            self.assertEqual(second.info()["config"]["mathlib_startup"]["cache"], "cold")
            self.assertEqual([kw["offline"] for kw in calls], [True, False])

    def test_edit_reuses_only_intact_environment_and_rolls_back(self):
        with self.warm_fixture() as calls:
            for warm in (False, True):
                if warm:
                    mathlib_warm.warm(self.home)
                db = self.create(problem="PDF", system_env="mathlib")
                obj = db.project / "main/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
                inode = obj.stat().st_ino
                before = len(calls)
                data = dict(problem="PDF + TeX", system_env="mathlib", edit=db.id, request_id="edit" + db.id)
                original = Path.rename

                def interrupt(path, dst):
                    if dst == db.project and path.name == "project":
                        raise OSError("interrupted")
                    return original(path, dst)

                with patch.object(Path, "rename", interrupt), self.assertRaises(RunError):
                    self.create(**data)
                self.assertEqual(obj.stat().st_ino, inode)
                self.assertEqual(db.info()["config"]["request"], "PDF")
                self.assertIsNone(commission.edit_stage(self.home, db.id, data["request_id"]))
                self.create(**data)
                self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "existing")
                self.assertEqual(obj.stat().st_ino, inode)
                self.assertEqual(len(calls), before)
                self.assertFalse(db.agents())
                self.assertEqual(commission.submit(self.home, data)["id"], db.id)
                obj.write_bytes(b"mutated")
                self.create(problem="replace", system_env="mathlib", edit=db.id)
                self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "cold")
                self.assertEqual(obj.read_bytes(), b"fixture")
                self.assertEqual(len(calls), before + 1)

    def test_background_respects_resource_pressure_and_removes_own_abandoned_stages(self):
        with self.warm_fixture() as calls:
            parent = mathlib_warm._slot(self.home).parent
            owned = parent / ".standby-previous"
            unrelated = parent / ".standby-unrelated"
            owned.mkdir(mode=0o700)
            unrelated.mkdir(mode=0o700)
            (owned / ".tenon-standby").touch()
            with patch.object(shutil, "disk_usage") as space:
                space.return_value.free = 0
                self.assertEqual(mathlib_warm.warm(self.home, background=True)["reason"], "disk")
                self.assertFalse(owned.exists())
                self.assertTrue(unrelated.exists())
                space.return_value.free = 128 * 1024**3
                with patch.object(mathlib_warm, "_memory_pressure", side_effect=[(1, None), (2, 0)]):
                    self.assertEqual(mathlib_warm.warm(self.home, background=True)["reason"], "memory")
            self.assertEqual(list(parent.glob(".standby-*")), [unrelated])
            self.assertFalse(calls)

    def test_refill_yields_to_the_owner_without_holding_a_proof_lock(self):
        from tenon_runtime.monitor_data import _alive

        lock = Journal.new(self.home)
        lock.database.touch()
        with lock.lock():
            self.assertTrue(_alive(lock.path))
            with (
                patch.object(mathlib_warm, "sleep", side_effect=AssertionError("deferred")) as wait,
                patch.object(mathlib_warm.subprocess, "Popen") as process,
            ):
                with self.assertRaisesRegex(AssertionError, "deferred"):
                    mathlib_warm._background(self.home)
                wait.assert_called_once()
                process.assert_not_called()
        self.assertFalse(_alive(lock.path))

    def test_standby_does_not_consume_a_changed_source_or_follow_external_links(self):
        with self.warm_fixture() as calls:
            self.assertEqual(mathlib_warm.warm(self.home)["state"], "ready")
            main = mathlib_warm._slot(self.home) / "main"
            (main / "other.lean").symlink_to(self.base / "lakefile.toml")
            db = self.create(problem="restart", system_env="mathlib")
            self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "cold")
            self.assertFalse((db.project / "main/other.lean").exists())
            self.assertEqual(mathlib_warm.warm(self.home)["state"], "ready")
            (self.base / ".lake/packages/mathlib/Mathlib.lean").write_text("-- dirty")
            with self.assertRaisesRegex(RunError, "Mathlib"):
                self.create(problem="restart", system_env="mathlib")
            self.assertEqual(len(calls), 3)

    def test_changed_standby_never_skips_import(self):
        with self.warm_fixture() as calls:
            for name in (
                "other.lean",
                "lakefile.toml",
                ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean",
            ):
                self.assertEqual(mathlib_warm.warm(self.home)["state"], "ready")
                path = mathlib_warm._slot(self.home) / "main" / name
                path.write_bytes(b"changed")
                db = self.create(problem="cold", system_env="mathlib")
                self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "cold")
                self.assertFalse((db.project / "main/other.lean").exists())
            self.assertEqual([kw["offline"] for kw in calls], [True, False] * 3)

    def test_cross_volume_falls_back_without_consuming_standby(self):
        with self.warm_fixture() as calls:
            self.assertEqual(mathlib_warm.warm(self.home)["state"], "ready")
            old = Path.rename

            def cross(path, target):
                if path == mathlib_warm._slot(self.home):
                    raise OSError(errno.EXDEV, "cross-device")
                return old(path, target)

            with patch.object(Path, "rename", cross):
                db = self.create(problem="remote", system_env="mathlib")
            self.assertEqual(db.info()["config"]["mathlib_startup"]["cache"], "cold")
            self.assertEqual(mathlib_warm.status(self.home)["state"], "ready")
            self.assertEqual(len(calls), 2)

    def test_import_failure_and_lockfile_change_leave_no_standby(self):
        def change(folder):
            if len(calls) == 1:
                raise ProofError("not loaded")
            if len(calls) == 2:
                (folder / "lake-manifest.json").write_text("{}")

        with self.warm_fixture(change) as calls:
            for _ in range(2):
                self.assertEqual(mathlib_warm.warm(self.home)["state"], "error")
                self.assertFalse(mathlib_warm._slot(self.home).exists())
            self.assertEqual(mathlib_warm.warm(self.home)["state"], "ready")
            self.assertEqual(len(calls), 3)

    def test_single_background_preparation(self):
        started, release = threading.Event(), threading.Event()

        def wait(_):
            started.set()
            release.wait(10)

        with self.warm_fixture(wait) as calls:
            worker = threading.Thread(target=mathlib_warm.warm, args=(self.home,))
            worker.start()
            try:
                self.assertTrue(started.wait(5))
                self.assertEqual(mathlib_warm.status(self.home)["stage"], "import")
                self.assertFalse(mathlib_warm.prewarm(self.home))
                self.assertEqual(mathlib_warm.warm(self.home)["state"], "busy")
            finally:
                release.set()
                worker.join(5)
            self.assertEqual(mathlib_warm.status(self.home)["state"], "ready")
            self.assertEqual(len(calls), 1)

    def test_preflight_before_codex_and_journal(self):
        args = cli.parser().parse_args(["start", "--problem", self.request])
        args.run, args.home = None, self.home
        with patch("tenon_runtime.startup.codex_path", side_effect=AssertionError("too early")):
            with self.assertRaisesRegex(RunError, "Mathlib.*--environment"):
                cli.start(args)
        with self.assertRaisesRegex(RunError, "Mathlib"):
            self.create(problem=self.request)
        self.assertEqual(list(run_ids(self.home)), [])

    def test_registered_checkout_copied_for_paper(self):
        source = self.register()
        db = self.create(problem=self.request, files=[dict(name="paper.tex", content="paper")])
        self.assertEqual(db.info()["config"]["environment"], str(self.base))
        self.assertEqual(db.info()["state"], "paused")
        target = db.project / "main/.lake/packages/mathlib"
        self.assertNotEqual(target.resolve(), source.resolve())
        self.assertTrue((target / "Mathlib.lean").exists())
        self.assertEqual(git(target, "rev-parse", "HEAD"), git(source, "rev-parse", "HEAD"))
        self.assertFalse(db.agents())

    def test_reject_wrong_version_local_sources_or_dirty_dependencies(self):
        source = self.register()
        with self.assertRaisesRegex(RunError, "Mathlib"):
            mathlib_environment(self.home, "other", self.request)
        version = self.base / "lean-toolchain"
        version.write_text("other")
        with self.assertRaisesRegex(RunError, "Mathlib"):
            self.create(problem=self.request)
        version.write_text(TOOLCHAIN)
        extra = self.base / "OldProof.lean"
        extra.touch()
        with self.assertRaisesRegex(RunError, "Mathlib"):
            self.create(problem=self.request)
        extra.unlink()
        (source / "Mathlib.lean").write_text("-- changed")
        with self.assertRaisesRegex(RunError, "Mathlib"):
            self.create(problem=self.request)
        self.assertEqual(list(run_ids(self.home)), [])

    def test_explicit_environment_wins_and_attachments_do_not_change_defaults(self):
        choice = self.home / "Chosen"
        small_workspace(choice, "Chosen")
        chosen = self.create(problem=self.request, environment=str(choice))
        self.assertEqual(chosen.info()["config"]["environment"], str(choice))
        plain = self.create(problem="分析附件", files=[dict(name="input.lean", content="import Mathlib")])
        self.assertNotIn("environment", plain.info()["config"])
        self.assertNotIn("mathlib", (plain.project / "main/lakefile.toml").read_text())
        self.assertEqual(commission.template(self.home, plain.id)["system_env"], "basic")

    def test_only_explicit_requests(self):
        self.register()
        for text in (
            "禁止使用 Mathlib",
            "禁用 Mathlib",
            "无需 Mathlib，请仅使用 Lean",
            "请不要用Mathlib",
            "Use Lean 4 without Mathlib",
            "Do not import mathlib",
            "一个小问题",
            "MyMathlib",
            "Mathlib 是什么？",
            "禁止使用 Mathlib。附录提到 import Mathlib。",
        ):
            with self.subTest(text=text):
                self.assertIsNone(mathlib_environment(self.home, TOOLCHAIN, text))
        for text in (
            self.request,
            "使用Mathlib",
            "Lean 4 + Mathlib",
            "import Mathlib",
            "分别使用 Mathlib",
            "Use Lean with mathlib4",
            "请在 Mathlib 中查找",
        ):
            with self.subTest(text=text):
                self.assertEqual(mathlib_environment(self.home, TOOLCHAIN, text), self.base)

    def broken(self):
        """An old basic project, one original candidate and a later non-candidate rejection."""
        self.register()
        self.source = self.base.rename(self.home / "source")
        (self.source / "Other.lean").write_text("-- unrelated project file")
        args = cli.parser().parse_args(["start", "--problem", "fixture", "--owner", "human", "--paused"])
        args.run, args.home = None, self.home
        db = cli.start(args)
        project = ProofProject.open(db.project)
        project.declare(
            "problem",
            dict(
                decl="Main.sample",
                workspace="main",
                file="Main/Sample.lean",
                header="import Mathlib\ntheorem Main.sample : True := by",
            ),
        )
        self.payload = dict(message="first", revision=3, base=project.base("problem"), proof="notCheckedYet")
        assignment = dict(goal="problem", agent="prover:problem", workspace="main", instruction="fixture")
        for data, detail in (
            (self.payload, "1:0: unknown module prefix 'Mathlib'"),
            (dict(self.payload, proof=""), "escalated"),
        ):
            (job,) = db.assign([assignment])
            db.job(job, "rejected", detail, data)
        project.block("problem", "未能导入 Mathlib")
        db.state("blocked", "import failed")
        return db

    @contextmanager
    def probe(self, db, outcome=None):
        run = ProofProject._run
        calls = []

        def execute(project, *args, **kw):
            if args[0] != "lake":
                return run(project, *args, **kw)
            self.assertEqual(args, ("lake", "env", "lean", "--stdin"))
            self.assertEqual(kw["data"], "import Mathlib\n")
            self.assertNotEqual(kw["cwd"], db.project / "main")
            self.assertTrue((kw["cwd"] / ".lake/packages/mathlib/Mathlib.lean").is_file())
            calls.append(kw["cwd"])
            if outcome:
                outcome(kw["cwd"])
            return ""

        with db.lock(), patch.object(ProofProject, "_run", execute):
            yield calls

    @staticmethod
    def snapshot(db):
        files = {
            p.relative_to(db.project): p.read_bytes()
            for p in db.project.rglob("*")
            if p.is_file() and p.name != ".proof.lock"
        }
        return files, db.info(), db.rows("SELECT * FROM jobs"), db.rows("SELECT * FROM events")

    def test_repair_replays_candidate_in_a_separate_checkout_without_acceptance(self):
        db = self.broken()
        before = db.rows("SELECT * FROM jobs ORDER BY id")
        health = inspect_run(db)
        self.assertTrue(health["ok"], health)
        self.assertIn("missing_mathlib", {w["code"] for w in health["warnings"]})
        with self.probe(db) as probes:
            result = repair_mathlib(db, self.source)
        self.assertEqual(len(probes), 1)
        self.assertTrue(result["ok"], result)
        self.assertNotIn("missing_mathlib", {w["code"] for w in result["warnings"]})
        self.assertEqual(result["reopened"], ["problem"])
        self.assertEqual(result["recheck"], ["problem"])
        self.assertIn(result["checkpoint"], {c["checkpoint"] for c in list_checkpoints(self.home, db.id)})
        self.assertEqual(db.info()["state"], "paused")
        self.assertEqual(db.info()["config"]["environment"], str(self.base))
        project = ProofProject.open(db.project)
        self.assertEqual(project.environment, "main")
        self.assertFalse(Plan.load(project.plan).items["problem"].get("proof"))
        self.assertFalse((project.root / "main/Main/Sample.lean").exists())
        self.assertEqual(db.rows("SELECT * FROM jobs ORDER BY id LIMIT 2"), before)
        (replay,) = db.pending()
        self.assertEqual((replay["state"], replay["agent"]), ("delivered", "prover:problem"))
        self.assertNotEqual(project.base("problem"), self.payload["base"])
        self.assertEqual(replay["result"], dict(self.payload, base=project.base("problem"), revision=None))
        copies = []
        for root in (self.base, db.project / "main"):
            self.assertFalse((root / "Other.lean").exists())
            copies.append(root / ".lake/packages/mathlib/Mathlib.lean")
        for f in [*copies, self.source / ".lake/packages/mathlib/Mathlib.lean"]:
            self.assertEqual(f.read_text(), "import Init\n")
        self.assertTrue(inspect_run(db)["ok"])
        copies[1].write_text("-- private edit")
        self.assertEqual(copies[0].read_text(), "import Init\n")
        self.assertEqual((self.source / ".lake/packages/mathlib/Mathlib.lean").read_text(), "import Init\n")

    def test_cached_environment_does_not_bypass_version_or_lake_checks(self):
        db = self.broken()
        shutil.copytree(self.source, self.base)
        (self.base / "Other.lean").unlink()
        before = self.snapshot(db)
        for file, data in (
            (self.source / "lean-toolchain", "other"),
            (self.base / "lakefile.toml", 'name = "Main"\n'),
        ):
            with self.subTest(file=file):
                original = file.read_bytes()
                file.write_text(data)
                with self.probe(db) as probes, self.assertRaises(RunError):
                    repair_mathlib(db, self.source)
                self.assertFalse(probes)
                self.assertEqual(self.snapshot(db), before)
                self.assertEqual(file.read_text(), data)
                file.write_bytes(original)
        with self.probe(db):
            self.assertTrue(repair_mathlib(db, self.source)["ok"])

    def test_probe_failure_or_lockfile_drift_does_not_publish(self):
        db = self.broken()
        before = self.snapshot(db)

        def fail(_):
            raise ProofError("import failed")

        def drift(folder):
            (folder / "lake-manifest.json").write_text("{}")

        for behavior, error in ((fail, ProofError), (drift, RunError)):
            with self.subTest(reason=behavior.__name__), self.probe(db, behavior):
                with self.assertRaises(error):
                    repair_mathlib(db, self.source)
                self.assertEqual(self.snapshot(db), before)
                self.assertFalse(self.base.exists())

    def test_database_failure_rolls_back_swapped_project_and_jobs(self):
        db = self.broken()
        before = self.snapshot(db)
        with self.probe(db), patch.object(db, "_set_job", side_effect=sqlite3.OperationalError("full")):
            with self.assertRaises(sqlite3.OperationalError):
                repair_mathlib(db, self.source)
        self.assertEqual(self.snapshot(db), before)
        self.assertFalse(self.base.exists())
        self.assertFalse(list(db.path.glob(".repair-*")))

    def test_custom_background_or_existing_lean_files_are_never_overwritten(self):
        db = self.broken()
        main = db.project / "main"
        for file in ("lakefile.toml", "Published.lean"):
            with self.subTest(file=file):
                path = main / file
                original = path.read_bytes() if path.exists() else None
                path.write_text("-- local work")
                before = self.snapshot(db)
                with self.probe(db) as probes, self.assertRaises(RunError):
                    repair_mathlib(db, self.source)
                self.assertFalse(probes)
                self.assertEqual(self.snapshot(db), before)
                if original is not None:
                    path.write_bytes(original)
                else:
                    path.unlink()

    def test_stale_interface_does_not_replay(self):
        db = self.broken()
        with db.connect(write=True) as conn:
            conn.execute("UPDATE jobs SET result=json_set(result,'$.base','stale')")
        with self.probe(db):
            result = repair_mathlib(db, self.source)
        self.assertEqual(result["reopened"], ["problem"])
        self.assertEqual(result["recheck"], [])
        self.assertFalse(db.pending())

    def test_mathlib_repair_requires_the_local_owner(self):
        db = self.broken()
        args = cli.parser().parse_args(
            ["repair", "--home", str(self.home), "--run", db.id, "--json", "--mathlib", str(self.source)]
        )
        with (
            patch("tenon_runtime.recovery.repair_mathlib", return_value={"ok": True}) as run,
            patch.dict(os.environ),
        ):
            os.environ.pop("TENON_TOKEN_FILE", None)
            with patch("builtins.print"):
                self.assertEqual(cli.command(args), 0)
            run.assert_called_once()
            selected, source = run.call_args.args
            self.assertEqual((selected.id, Path(source)), (db.id, self.source))
            run.reset_mock()
            with patch.dict(os.environ, TENON_TOKEN_FILE="actor-token"), self.assertRaises(RunError):
                cli.command(args)
            with db.connect(write=True) as conn:
                conn.execute("UPDATE role_actors SET owner_uid=-1 WHERE name='local'")
            with self.assertRaises(RunError):
                cli.command(args)
            run.assert_not_called()
