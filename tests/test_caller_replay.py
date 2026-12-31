"""Exercise the real caller journal and isolation policy with controlled Lean output."""

import json
import os
from pathlib import Path
from subprocess import CompletedProcess
import tempfile
from threading import Event
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon import __main__ as cli
from tenon.models import Node, Workspace
from tenon.store import Store, caller_output


def warning(line, name):
    return (
        f"<stdin>:{line}:1: warning: Variable name `{name}` is not explicitly referenced.\n\n"
        "Note: This linter can be disabled with `set_option linter.unusedVariables false`\n"
    )


class ReplayTests(unittest.TestCase):
    def test_only_exact_pair_of_same_position_tactic_warnings_can_be_reordered(self):
        prefix = warning(4, "n" * 1100)
        location = "<stdin>:4:52: warning: "
        note = "\n\nNote: This linter can be disabled with `set_option linter."
        unused = (
            location + "Unused tactic linter: `apply Main.t` does nothing." + note + "unusedTactic false`"
        )
        unreachable = location + "this tactic is never executed" + note + "unreachableTactic false`"
        original = prefix + unused + "\n" + unreachable
        prior = cli._CallerEvidence("key", original[:1000], caller_output(original))
        evidence = cli._Replay({4: ("a", 4)}, {"a": prior})

        def replay(text):
            return cli._replay_output(CompletedProcess([], 0, text), evidence)

        swapped = prefix + unreachable + "\n" + unused
        for text in (original, swapped):
            self.assertEqual(replay(text), ({"a": original}, None))
        for text in (
            swapped.replace("Main.t", "Main.x"),
            swapped.replace("52:", "53:", 1),
            prefix + unreachable,
            unreachable + "\n" + prefix + unused,
            swapped + "\n" + unused,
        ):
            self.assertEqual(replay(text), (None, "changed"))
        other = original.replace("52:", "53:", 1)
        evidence.expected["a"] = prior._replace(output=caller_output(other))
        self.assertEqual(
            replay(swapped.replace("52: warning: Unused", "53: warning: Unused")), (None, "changed")
        )

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.store = Store(root)
        self.artifacts = root / ".lake/build/lib/lean"
        self.artifacts.mkdir(parents=True)
        self.checks = {}
        self.nodes = {}
        for key in "abcd":
            mod = key.upper()
            (root / f"{mod}.lean").write_text("import Init\n")
            (self.artifacts / f"{mod}.olean").write_bytes(b"compiled")
            (self.artifacts / f"{mod}.trace").write_text('{"depHash":"abc"}')
            self.nodes[key] = Node(key, "theorem", key, None, [], "True", f"{mod}.lean", f"{mod}.t")
            self.checks[key] = f"import {mod}\nimport Init\n\nexample : True := @{mod}.t\n"
        self.store.init(Workspace("w", "w", ".", "a"), list(self.nodes.values()))
        self.calls = []
        self.names = {"a": "x" * 1100 + "α", "c": "y"}

    def execute(self, argv, source):
        self.calls.append(source)
        output = ""
        for pos, line in enumerate(source.splitlines(), 1):
            for key, name in self.names.items():
                if line.endswith(f"@{key.upper()}.t"):
                    output += warning(pos, name)
        return CompletedProcess(argv, 0, output), 12

    def check(self, execute=None, workers=1, generated=None):
        def audit(store, *, after_build, **kwargs):
            finish = after_build()
            finish()
            return dict.fromkeys(self.checks, "fully_verified")

        self.calls.clear()
        args = SimpleNamespace(
            downstream=True,
            downstream_workers=workers,
            incremental=False,
            add_refs=False,
            generated_caller=self.checks if generated is None else generated,
        )
        start = len(self.store.records("operations"))
        with (
            patch.object(self.store, "execute", execute or self.execute),
            patch.object(cli, "verify", audit),
            patch.object(cli.json, "load", return_value=self.checks),
        ):
            _, _, failed = cli.verify_callers(self.store, args, ())
        self.assertEqual(failed, [])
        return self.store.records("operations", start)

    def test_delivery_reuses_only_the_finished_audit_slot_and_obeys_pressure(self):
        args = SimpleNamespace(
            downstream=True, downstream_workers=1, incremental=False, add_refs=False, generated_caller=[]
        )
        first, second, audited = Event(), Event(), Event()
        update = cli._CallerProgress.update

        def record(progress, **changes):
            update(progress, **changes)
            if changes.get("audited"):
                audited.set()

        def audit(store, *, after_build, **kwargs):
            finish = after_build()
            self.assertTrue(first.wait(2))
            self.assertFalse(second.is_set())
            finish()
            return dict.fromkeys(self.checks, "fully_verified")

        def execute(argv, source):
            if not first.is_set():
                first.set()
                self.assertTrue(audited.wait(2))
                if workers == 2:
                    self.assertTrue(second.wait(2))
            else:
                second.set()
            return self.execute(argv, source)

        for levels, workers in [([1, 1], 2), ([4], 1), ([None], 1), ([1, 4], 1)]:
            first.clear()
            second.clear()
            audited.clear()
            self.calls.clear()
            with (
                self.subTest(levels=levels),
                tempfile.TemporaryDirectory() as folder,
                patch.dict(os.environ, TENON_VERIFY_DIR=folder),
                patch.object(cli, "verify", audit),
                patch.object(self.store, "execute", execute),
                patch.object(cli._CallerProgress, "update", record),
                patch.object(cli.json, "load", return_value=self.checks),
                patch.object(cli, "monotonic", side_effect=[0, 6, 6, 6, 6, 6]),
                patch.object(cli, "memory_pressure", side_effect=[(x, None) for x in levels]) as sample,
            ):
                _, _, failed = cli.verify_callers(self.store, args, ())
                progress = json.loads((Path(folder) / "progress.json").read_text())
                self.assertEqual(sample.call_count, len(levels))
                self.assertEqual((progress["workers"], progress["done"], failed), (workers, 4, []))
                self.assertCountEqual(self.calls, self.checks.values())

    def test_explain_signature_mismatch_without_changing_replay_requirements(self):
        rows = self.check()
        self.assertEqual({r["caller_plan"]["reason"] for r in rows}, {"no_prior"})
        for file, change, reason in (
            (self.artifacts / "A.olean", "fresh", "artifacts"),
            (self.artifacts / "A.trace", '{"depHash":"def"}', "lake"),
            (self.store.root / "A.lean", "import Init\n-- source\n", "source"),
        ):
            file.write_text(change)
            a, *others = self.check()
            self.assertNotIn("caller_batch", a)
            self.assertEqual(a["caller_plan"]["reason"], reason)
            self.assertTrue(all(op["caller_plan"]["reason"] == "replay" for op in others))
        (self.store.root / "lean-toolchain").write_text("other")
        self.assertEqual({r["caller_plan"]["reason"] for r in self.check()}, {"environment"})
        self.assertEqual(cli._isolation_reason(
            dict(argv=cli._CALLER_COMMAND, caller_key="old", outcome="success"), "new", {}
        ), "legacy_signature")

    def test_split_lake_launch_still_runs_independent_checks_and_binds_the_input(self):
        from tenon.caller_env import LakeEnv, DIRECT, caller_command

        for i in range(4):
            name = f"extra{i}"
            self.checks[name] = self.checks["b"]
            self.nodes[name] = Node(name, "theorem", name, None, [], "True", "B.lean", "B.t")
        env = LakeEnv({"PATH": "unused"}, "a" * 64)
        launched = []

        def run(argv, source, *, env):
            launched.append((argv, env))
            return self.execute(argv, source)

        with (
            tempfile.TemporaryDirectory() as d,
            patch.dict(os.environ, TENON_VERIFY_DIR=d),
            patch.object(self.store, "load", return_value=(None, list(self.nodes.values()))),
            patch.object(LakeEnv, "capture", return_value=env),
        ):
            rows = self.check(run)
            self.assertEqual(launched, [(DIRECT, env.env)] * 8)
            self.assertTrue(all(caller_command(row) for row in rows))
            self.assertFalse(caller_command(dict(rows[0], stdin_hash=rows[1]["stdin_hash"])))
            self.assertFalse(caller_command(dict(rows[0], caller_plan=None)))
            self.assertFalse(caller_command(dict(rows[0], caller_key="5" * 64)))
            self.assertTrue(all(r.get("caller_batch") for r in self.check()))
            self.assertEqual(len(self.calls), 1)
            (self.store.root / "lean-toolchain").write_text("moved")
            with patch.dict(os.environ, TENON_VERIFY_DIR=d), patch.object(env, "matches", return_value=False):
                with self.assertRaisesRegex(ValueError, "changed during verification"):
                    self.check(run)

    def test_replay_preserves_positions_full_unicode_output_and_timing(self):
        first = self.check()
        self.assertEqual(self.calls, list(self.checks.values()))
        self.assertEqual(len(first[0]["diff_summary"]), 1000)
        self.assertEqual(first[0]["caller_output"], caller_output(warning(4, self.names["a"]).strip()))
        for workers in (0, 1):
            again = self.check(workers=workers)
            self.assertEqual(len(self.calls), 1)
            self.assertEqual(len({r["caller_batch"] for r in again}), 1)
            self.assertEqual(sum((r.get("duration_ms") or 0) for r in again), 12)
            for prev, row in zip(first, again):
                self.assertNotIn("caller_key", row)
                for name in ("stdin_hash", "caller_output", "diff_summary", "friction"):
                    self.assertEqual(prev.get(name), row.get(name))

    def test_missing_clipped_obsolete_and_failed_evidence(self):
        rows = self.check()

        def groups(history):
            with patch.object(self.store, "records", return_value=history):
                return [g for g, _, _ in cli._caller_groups(self.store, self.checks, self.nodes, self.checks)]

        for row in rows:
            row.pop("caller_output")
        self.assertEqual(groups(rows), [["a"], ["b", "c", "d"]])
        for field in (
            dict(caller_output={"version": 2}),
            dict(argv=["lean"]),
            dict(outcome="failed"),
            dict(exit_code=1),
            dict(stdin_hash="old"),
            dict(action_kind="downstream_retry", exit_code=1),
            dict(diff_summary="warning: unknown"),
            dict(caller_key="other"),
        ):
            with self.subTest(field=field):
                self.assertEqual(groups([*rows, dict(rows[1], **field)]), [["a"], ["b"], ["c", "d"]])
        self.assertEqual(groups([dict(row, caller_batch="joined") for row in rows]), [[k] for k in "abcd"])

    def test_mismatch_retries_only_affected_batch_in_isolation(self):
        self.check()

        def change(argv, source):
            proc, elapsed = self.execute(argv, source)
            if "section" in source:
                proc.stdout = proc.stdout.replace("α", "β")
            return proc, elapsed

        with patch.object(cli, "_CALLER_BATCH_SIZE", 2):
            rows = self.check(change)
        self.assertEqual([r["action_kind"] for r in rows], ["downstream_batch"] + ["downstream"] * 4)
        self.assertEqual(len(self.calls), 4)
        self.assertEqual(sum("section" in text for text in self.calls), 2)
        self.assertCountEqual([text for text in self.calls if "section" not in text],
                              [self.checks["a"], self.checks["b"]])
        self.assertFalse(any("caller_batch" in row for row in rows[:3]))
        self.assertTrue(all("caller_batch" in row for row in rows[-2:]))
        trace = rows[0]["caller_fallback"]
        self.assertEqual((trace["reason"], trace["nodes"], trace["first_node"]), ("changed", ["a", "b"], "a"))
        self.assertNotEqual(trace["expected"]["sha256"], trace["observed"]["sha256"])
        self.assertNotIn("warning", str(trace))
        self.assertFalse(any("caller_fallback" in row for row in rows[1:]))

    def test_disappearing_new_unmapped_and_unknown_warnings_force_isolation(self):
        for error in (
            "",
            warning(1, "bad"),
            "extra output",
            warning(9, "new"),
            "<stdin>:9:3: warning: unknown",
            warning(9, "x").replace("<stdin>", "Other.lean"),
        ):
            with self.subTest(error=error):
                self.check()

                def change(argv, source):
                    proc, elapsed = self.execute(argv, source)
                    if "section" in source:
                        proc.stdout = proc.stdout + error if error else ""
                    return proc, elapsed

                rows = self.check(change)
                self.assertEqual(rows[0]["action_kind"], "downstream_batch")
                self.assertCountEqual(self.calls[1:], self.checks.values())

    def test_custom_or_changed_inputs_never_borrow_other_imports(self):
        self.check()
        (self.artifacts / "C.olean").write_bytes(b"changed")
        self.checks["b"] = self.checks["b"].replace("import Init", "import D")
        rows = self.check(generated="bcd")
        self.assertCountEqual(self.calls, self.checks.values())
        self.assertEqual([row["node_id"] for row in rows if "caller_key" in row], ["c", "d"])

    def test_batch_timeout_never_raises_heartbeat_limit_for_neighbors(self):
        self.check()

        def timeout(argv, source):
            proc, elapsed = self.execute(argv, source)
            if "section" in source:
                proc.returncode = 1
                proc.stdout = (
                    "<stdin>:6:1: error: (deterministic) timeout at `whnf`, "
                    "maximum number of heartbeats (200000) has been reached"
                )
            return proc, elapsed

        rows = self.check(timeout, workers=0)
        self.assertEqual(len(rows), 5)
        self.assertEqual(rows[0]["outcome"], "failed")
        self.assertTrue(all(row["argv"] == cli._CALLER_COMMAND for row in rows))
        self.assertCountEqual(self.calls[1:], self.checks.values())

    def test_source_change_outside_checked_subset_blocks_real_gate_before_publication(self):
        self.check()

        def lake(root, command, *args, **kwargs):
            if command == "env":
                (root / "Dependency.lean").write_text("import Init\n")
            return ""

        args = SimpleNamespace(
            downstream=True,
            downstream_workers=1,
            incremental=False,
            add_refs=False,
            generated_caller=self.checks,
        )
        with (
            patch.object(self.store, "execute", self.execute),
            patch("tenon.kernel_gate.lake", lake),
            patch.object(cli.json, "load", return_value=self.checks),
        ):
            status, last, _ = cli.verify_callers(self.store, args, ())
        self.assertEqual(set(status.values()), {"blocked"})
        self.assertIn("inputs changed", last["friction"])
        self.assertTrue(all(not row["passed"] for row in self.store.records("verifications")))
        self.assertEqual(self.store.records("operations")[-1]["action_kind"], "run_check")

    def test_mutation_and_interruption_publish_no_partial_evidence(self):
        self.check()
        before = self.store.records("operations")

        def replace(argv, source):
            (self.artifacts / "A.olean").write_bytes(b"replacement")
            return self.execute(argv, source)

        with self.assertRaisesRegex(ValueError, "inputs changed"):
            self.check(replace)
        self.assertEqual(before, self.store.records("operations"))

        def interrupt(*_):
            raise InterruptedError()

        with self.assertRaises(InterruptedError):
            self.check(interrupt)
        self.assertEqual(before, self.store.records("operations"))
