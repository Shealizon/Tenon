"""Single-shot, source-preserving retries must not bypass either audit."""

import io
import json
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock, patch

from tenon.__main__ import _caller_groups, main, verify_callers
from tenon.kernel_gate import CALLER_HEARTBEATS, HEARTBEAT_FLAG, heartbeat_limit
from tenon.models import Node, Workspace
from tenon.store import Store
from tenon_runtime import conditional
from tenon_runtime.declarations import ProofError


def timeout(limit=200000, line=2, file="<stdin>"):
    prefix = f"{file}:{line}:7: "
    prefix = prefix + "error: " if file == "<stdin>" else "error: " + prefix
    return (
        prefix + f"(deterministic) timeout at `whnf`, maximum number of heartbeats ({limit}) has been reached"
    )


class HeartbeatTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.source = "import Init\ntheorem Main.t (h : True) : True := by\n  exact h\n"

    def test_brief_failure_keeps_invalid_proof_ahead_of_large_dependency_report(self):
        cause = "goal 未实际引用 Main.kernel"
        notes = "请复核依赖差异 " + "other 计划 ['a']，直接引用 []。" * 500
        status = {"goal": "blocked"}
        log = dict(diff_summary="0/1", friction=cause + "。" + notes)
        with (
            patch("tenon.__main__.verify_callers", return_value=(status, log, [])),
            patch.object(Store, "records", return_value=[]),
            patch("sys.stdout", new_callable=io.StringIO),
            patch("sys.stderr", new_callable=io.StringIO) as err,
        ):
            self.assertEqual(main(["verify", str(self.root), "--brief"]), 1)
            self.assertEqual(err.getvalue().strip(), cause)
            self.assertIn(notes, log["friction"])

    def test_one_slot_still_checks_all_callers_without_overlap_with_the_kernel(self):
        checks = {k: f"import Main\nexample : True := Main.{k}" for k in ("a", "b")}
        store = Store(self.root)
        store.init(
            Workspace("gate", "gate", ".", "a"),
            [Node(k, "theorem", k, None, [], "True", "Main.lean", f"Main.{k}") for k in checks],
        )
        calls = []

        def execute(command, source):
            calls.append(source)
            return subprocess.CompletedProcess(command, int(source == checks["b"]), ""), 10

        def audit(store, *, after_build, **kwargs):
            after_build()
            self.assertEqual(calls, list(checks.values()))
            calls.append("audit")
            return dict.fromkeys(checks, "fully_verified")

        args = SimpleNamespace(downstream=True, downstream_workers=0, add_refs=False, incremental=False)
        with (
            patch.object(store, "execute", execute),
            patch("tenon.__main__.verify", side_effect=audit),
            patch("tenon.__main__.json.load", return_value=checks),
            patch("sys.stderr"),
        ):
            _, _, failed = verify_callers(store, args, external=())
        self.assertEqual(failed, ["b"])
        self.assertEqual(calls, [*checks.values(), "audit"])

    def callers(self, failures):
        store = Store(self.root)
        store.init(
            Workspace("gate", "gate", ".", "test"),
            [Node("test", "theorem", "test", None, [], "True", "Main.lean", "Main.test")],
        )
        check = "import Main\nexample : True := Main.test"
        responses = iter(failures)

        def execute(command, source):
            self.assertEqual(source, check)
            error = next(responses)
            return subprocess.CompletedProcess(command, int(bool(error)), error), 10

        def audit(store, *, after_build, **kwargs):
            after_build()
            return {"test": "fully_verified"}

        args = SimpleNamespace(downstream=True, downstream_workers=1, add_refs=False, incremental=False)
        with (
            patch.object(store, "execute", execute),
            patch("tenon.__main__.verify", side_effect=audit),
            patch("tenon.__main__.json.load", return_value={"test": check}),
            patch("sys.stderr"),
        ):
            _, _, failed = verify_callers(store, args, external=())
        return failed, store.records("operations")[1:]

    def test_successful_retry_preserves_the_source_and_records_both_attempts(self):
        failed, rows = self.callers([timeout(), ""])
        self.assertFalse(failed)
        first, second = rows
        self.assertEqual([x["action_kind"] for x in rows], ["downstream_retry", "downstream"])
        self.assertEqual(first["stdin_hash"], second["stdin_hash"])
        self.assertIn("200000", first["friction"])
        self.assertEqual(second["argv"], ["lake", "env", "lean", HEARTBEAT_FLAG, "--stdin"])
        self.assertNotIn("caller_key", second)

    def test_failed_retry_keeps_the_actual_error_without_repeating(self):
        failed, rows = self.callers([timeout(), "<stdin>:3:4: error: type mismatch"])
        self.assertEqual(failed, ["test"])
        self.assertIn("type mismatch", rows[-1]["friction"])
        self.assertEqual(len(rows), 2)

    def test_ordinary_error_is_not_retried(self):
        failed, rows = self.callers(["<stdin>:2:3: error: unknown identifier"])
        self.assertEqual(failed, ["test"])
        self.assertEqual(len(rows), 1)

    def test_extended_callers_are_isolated_once_and_preserve_the_real_failure(self):
        checks = {k: f"import Main\nexample : True := Main.{k}\n" for k in ("a", "b", "c")}
        store = Store(self.root)
        store.init(
            Workspace("gate", "gate", ".", "a"),
            [Node(k, "theorem", k, None, [], "True", "Main.lean", f"Main.{k}") for k in checks],
        )

        def audit(store, *, after_build, **kwargs):
            after_build()
            return dict.fromkeys(checks, "fully_verified")

        def execute(command, source):
            # Even a caller that resets its budget to 200k cannot request another retry.
            error = timeout() if source == checks["b"] else ""
            return subprocess.CompletedProcess(command, int(bool(error)), error), 10

        argv = [
            "tenon",
            "verify",
            str(self.root),
            "--downstream",
            "--extended-caller=a",
            "--extended-caller=b",
            "--extended-caller=a",
        ]
        with (
            patch("sys.argv", argv),
            patch("sys.stdin", io.StringIO(json.dumps(checks))),
            patch("sys.stderr", new_callable=io.StringIO) as stderr,
            patch("tenon.__main__.verify", side_effect=audit) as gate,
            patch("tenon.__main__._caller_groups", wraps=_caller_groups) as group,
            patch.object(Store, "execute", side_effect=execute) as run,
        ):
            self.assertEqual(main(), 1)
        gate.assert_called_once()
        self.assertEqual(group.call_args.args[1], {"c": checks["c"]})
        self.assertIn('TENON_CALLER_FAILURE ["b"]', stderr.getvalue())
        self.assertEqual(CALLER_HEARTBEATS, 4_000_000)
        self.assertEqual(run.call_count, 3)
        rows = store.records("operations")[1:]
        self.assertEqual([r["exit_code"] for r in rows], [0, 1, 0])
        for k, row in zip(checks, rows):
            options = [] if k == "c" else ["-DmaxHeartbeats=4000000"]
            self.assertEqual(row["argv"], ["lake", "env", "lean", *options, "--stdin"])
            self.assertEqual(store.read_blob(row["stdin_hash"]).decode(), checks[k])
            self.assertNotIn("caller_key", row)
            self.assertNotIn("caller_batch", row)

    def test_extended_caller_requires_a_matching_stdin_entry(self):
        args = SimpleNamespace(downstream=False, extended_caller=["unknown"])
        with self.assertRaisesRegex(ValueError, "matching downstream check"):
            verify_callers(Store(self.root), args, external=())

    def test_repeated_header_timeout_is_distinct_from_a_tactic_error(self):
        msg = timeout().split("error: ")[1]
        self.assertEqual(heartbeat_limit(msg), 200000)
        self.assertEqual(heartbeat_limit(msg.replace(" at `whnf`", "")), 200000)
        self.assertIsNone(heartbeat_limit("a wall timeout"))
        for diagnostic, expected in [
            (timeout(1000000), conditional.PremiseTimeout),
            (timeout(1000000, line=3), ProofError),
            ("type mismatch", ProofError),
        ]:
            run = Mock(side_effect=[ProofError(timeout()), ProofError(diagnostic)])
            with self.assertRaises(ProofError) as error:
                conditional.check_stdin(self.root, self.source, run)
            self.assertIs(type(error.exception), expected)
            self.assertEqual(str(error.exception), diagnostic)
            self.assertEqual(run.call_count, 2)
            self.assertEqual([c.kwargs["data"] for c in run.call_args_list], [self.source] * 2)

    def test_body_budget_and_nondefault_limits_are_not_retried(self):
        for diagnostic in (
            timeout(line=3),
            timeout(30000),
            timeout(file="Main/Other.lean"),
            "proof execution cancelled",
            "type mismatch",
        ):
            run = Mock(side_effect=ProofError(diagnostic))
            with self.assertRaises(ProofError):
                conditional.check_stdin(self.root, self.source, run)
            self.assertEqual(run.call_count, 1)

    def test_build_retry_never_promotes_a_nonstandard_artifact_or_skips_audit(self):
        file = "Main/Test.lean"
        core = conditional.Core({"file": file}, self.source, ["Init"], "")
        for valid in (False, True):
            stage = self.root / str(valid)
            stage.mkdir()
            timing = {}
            run = Mock(
                side_effect=[
                    ProofError(timeout(file=file)),
                    SimpleNamespace(stdout="TENON_CONDITIONAL_OK\n" if valid else ""),
                ]
            )
            if valid:
                result = conditional.build(stage, core, run, cache_folder=self.root, timing=timing)
                self.assertEqual(result, {})
            else:
                with self.assertRaisesRegex(ProofError, "审计"):
                    conditional.build(stage, core, run, cache_folder=self.root, timing=timing)
            self.assertEqual(timing["heartbeat_retry"], 1000000)
            self.assertFalse((self.root / ".lake/tenon-core").exists())
            run.assert_called_with(
                "lake", "env", "lean", HEARTBEAT_FLAG, "--stdin", cwd=stage, data=self.source
            )

    @unittest.skipUnless(shutil.which("lake"), "requires Lake")
    def test_real_lean_retry_uses_command_local_option_and_unchanged_caller(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        (self.root / "lakefile.toml").write_text('name = "Main"\n[[lean_lib]]\nname = "Main"\n')
        (self.root / "Main.lean").write_text(self.source)
        store = Store(self.root)
        store.init(
            Workspace("gate", "gate", ".", "test"),
            [Node("test", "theorem", "test", None, [], "True → True", "Main.lean", "Main.t")],
        )
        # Exercise the toolchain's own exception formatting without burning 200M allocations.
        caller = """import Main
import Lean
open Lean
run_meta do
  let budget := maxHeartbeats.get (← getOptions)
  if budget < 1000000 then
    Core.throwMaxHeartbeat `whnf `maxHeartbeats (budget * 1000)
example : True → True := Main.t
"""
        args = SimpleNamespace(downstream=True, downstream_workers=1, add_refs=False, incremental=False)
        with patch("tenon.__main__.json.load", return_value={"test": caller}):
            status, _, failed = verify_callers(store, args, external=())
        self.assertEqual(status, {"test": "fully_verified"})
        self.assertEqual(failed, [])
        first, second = store.records("operations")[-2:]
        self.assertEqual([first["exit_code"], second["exit_code"]], [1, 0])
        self.assertIn("200000", first["friction"])
        self.assertEqual(store.read_blob(second["stdin_hash"]).decode(), caller)
        self.assertEqual((self.root / "Main.lean").read_text(), self.source)
