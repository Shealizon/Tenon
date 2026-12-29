import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases.prepare import TOOLCHAIN
from tenon.__main__ import metrics
from tenon.models import Node, Workspace
from tenon.store import Store, validate


class StoreTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.s = Store(self.root / "run", "agent:test")
        self.s.root.mkdir()
        self.workspace = Workspace("w", "test", ".", "goal")
        self.nodes = [
            Node("goal", "theorem", "T", None, ["aux"], "T"),
            Node("aux", "lemma", "A", "goal", [], "A"),
        ]
        self.s.init(self.workspace, self.nodes)

    def test_append_and_replay(self):
        source = self.s.root / "Trial.lean"
        source.write_text("theorem T : True := by sorry\n")
        self.s.log("edit", "尝试", "尚未完成", outcome="partial")
        before = self.s.records("operations")
        source.write_text("theorem T : True := True.intro\n")
        self.s.log("edit", "填补证明", "完成")
        self.assertEqual(self.s.records("operations")[:-1], before)
        out = self.root / "copy"
        self.s.replay(2, out)
        self.assertIn("sorry", (out / "Trial.lean").read_text())
        self.assertEqual(Store(out).load(), (self.workspace, self.nodes))
        self.assertEqual(Store(out).snapshot(), before[-1]["snapshots"])
        with self.assertRaises(FileExistsError):
            self.s.replay(3, out)
        with self.assertRaises(FileExistsError):
            self.s.init(self.workspace, self.nodes)

    def test_corrupt_snapshot(self):
        snapshot = next((self.s.state / "snapshots").iterdir())
        snapshot.write_text("changed")
        with self.assertRaisesRegex(ValueError, "Corrupt snapshot"):
            self.s.replay(1, self.root / "bad")

    def test_single_replay_does_not_require_unrelated_manifests(self):
        (self.s.root / "Trial.lean").write_text("def t := 1")
        self.s.log("edit", "input", "new source")
        entries = self.s.records("operations")
        key = json.loads((self.s.state / "operations.jsonl").read_text().splitlines()[0])["snapshot"]
        (self.s.state / "snapshots" / key).write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError, "Corrupt snapshot"):
            self.s.operation(1)
        for bad in (-1, 0, 3):
            with self.assertRaises(ValueError):
                self.s.operation(bad)
        out = self.root / "copy"
        result = self.cli("replay", "2", "--actor", "test", out)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(Store(out).snapshot(False), entries[1]["snapshots"])

    def test_tree_and_dag_are_distinct(self):
        for attr, bad in [("parent_id", "aux"), ("depends_on", ["goal"]), ("depends_on", ["missing"])]:
            nodes = self.s.load()[1]
            setattr(nodes[0], attr, bad)
            with self.assertRaises(ValueError):
                self.s.save_nodes(nodes, "reject", "invalid")
        self.assertEqual(self.s.load()[1], self.nodes)

    def test_deep_chains_validate_in_both_directions(self):
        depth = 2048
        workspace = Workspace("w", "test", ".", "0")
        nodes = [
            Node(str(i), "lemma", "T", str(i - 1) if i else None, [str(i + 1)] if i + 1 < depth else [], "T")
            for i in range(depth)
        ]
        # Each order forces a full traversal of one graph before any suffix is known.
        for field, chain in (("depends_on", nodes), ("parent_id", nodes[::-1])):
            with self.subTest(field=field):
                validate(workspace, chain)
                for bad in (chain[0].id, "missing"):
                    setattr(chain[-1], field, [bad] if field == "depends_on" else bad)
                    with self.assertRaisesRegex(ValueError, f"^Cycle or unknown node: {bad}$"):
                        validate(workspace, chain)
                setattr(chain[-1], field, [] if field == "depends_on" else None)

    def cli(self, cmd, *args):
        return subprocess.run(
            [sys.executable, "-m", "tenon", cmd, self.s.root, *args],
            env=dict(os.environ, TENON_ACTOR="agent:cli"),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )

    def test_sparse_and_legacy_log_round_trip(self):
        history = self.s.state / "operations.jsonl"
        raw = json.loads(history.read_text())
        self.assertIn("snapshot", raw)
        self.assertNotIn("friction", raw)
        self.assertNotIn("argv", raw)
        old = self.s.records("operations")[0]
        history.write_text(json.dumps(old) + "\n")
        self.s.log("decide", "Avoid repeated work", "Reuse lemma")
        self.assertEqual(self.s.records("operations")[0], old)
        with tempfile.TemporaryDirectory() as d:
            for i in (1, 2):
                copy = Path(d) / str(i)
                self.s.replay(i, copy)
                self.assertEqual(Store(copy).snapshot(), old["snapshots"])

    def test_commands_preserve_input_and_status(self):
        args = [sys.executable, "-c", "import sys; print(sys.stdin.read()); sys.exit(3)"]
        r = self.s.run(args, intent="read input", source="probe")
        self.assertEqual(r.returncode, 3)
        self.assertEqual(r.stdout.strip(), "probe")
        log = self.s.records("operations")[-1]
        self.assertEqual(self.s.read_blob(log["stdin_hash"]), b"probe")
        self.assertEqual(log["exit_code"], 3)
        self.assertGreaterEqual(log["duration_ms"], 0)
        self.assertEqual(log["outcome"], "failed")
        r = self.cli("run", "-n", "goal", "--", sys.executable, "-c", "import sys; print(sys.argv[1])", "a b")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.strip(), "a b")
        self.assertEqual(self.cli("note", "decide", "reuse", "-m", "cheaper").returncode, 0)
        self.assertEqual(self.s.records("operations")[-1]["actor"], "agent:cli")
        before = self.s.records("operations")
        report = json.loads(self.cli("review", "--json", "--slow-ms", "0").stdout)
        self.assertEqual(report["outcomes"], {"success": 3, "failed": 1})
        self.assertEqual(len(report["slow"]), 2)
        self.assertEqual(report["actions"]["run_check"]["failed_ms"], log["duration_ms"])
        self.assertEqual(report["actions"]["run_check"]["failed_timed"], 1)
        self.assertEqual(self.s.records("operations"), before)

    def test_repeat_detection_compares_files_and_stdin(self):
        for ms, key in [(0, "a"), (24, "b"), (50, "a")]:
            self.s.log("probe", "probe", "ok", argv=["lean", "--stdin"], duration_ms=ms, stdin_hash=key)
        (self.s.root / "T.lean").write_text("def T := 1")
        self.s.log("probe", "probe", "ok", argv=["lean", "--stdin"], stdin_hash="a")
        report = metrics(self.s.records("operations"), 25)
        self.assertEqual(report["repeated"], [[2, 4]])
        self.assertEqual(report["slow"], [{"line": 4, "ms": 50, "intent": "probe"}])
        self.assertEqual(report["actions"]["probe"]["median_ms"], 24)
        self.assertEqual(report["actions"]["probe"]["timed"], 3)

    def test_lean_timings_distinguish_commands_from_intentions(self):
        self.s.log(
            "lookup_api",
            "probe",
            "-",
            argv=["lake", "env", "lean", "--stdin"],
            duration_ms=70,
            outcome="failed",
        )
        self.s.log("run_check", "try", "-", argv=["lake", "env", "lean", "A.lean"], duration_ms=0)
        self.s.log("run_check", "build", "-", argv=["lake", "build"])
        self.s.log(
            "run_check", "audit", "-", channel="lake", phase_ms={"build": 10, "audit": 80}, duration_ms=100
        )
        report = json.loads(self.cli("review", "--json", "--start", "2", "--end", "5").stdout)
        checks = report["lean_checks"]
        self.assertEqual(checks["stdin"]["failed_ms"], 70)
        self.assertEqual(checks["file"]["median_ms"], 0)
        self.assertEqual(checks["build"]["timed"], 0)
        self.assertEqual(checks["verify"]["total_ms"], 100)
        self.assertEqual(sum(v["total_ms"] for v in report["actions"].values()), 170)
        self.assertEqual(report["phase_ms"], {"build": 10, "audit": 80})
        self.assertEqual(self.cli("review", "--start", "2", "--end", "6").returncode, 2)

    def test_warning_in_middle_of_long_success(self):
        run = self.s.run(
            [sys.executable, "-c", "print('x'*1100); print('warning: imports')"], intent="test warnings"
        )
        self.assertEqual(run.returncode, 0)
        current = self.cli("review", "--start", "2", "--end", "2", "--json")
        report = json.loads(current.stdout)
        self.assertEqual(report["warnings"], [{"line": 2, "message": "warning: imports"}])
        self.assertEqual(report["outcomes"], {"success": 1})
        self.assertNotEqual(self.cli("review", "--start", "0").returncode, 0)
        self.assertNotEqual(self.cli("review", "--start", "3").returncode, 0)

    def test_warning_before_error_is_retained(self):
        self.s.run(
            [
                sys.executable,
                "-c",
                "print('warning: deprecated'); print('x'*1800); "
                "print('error: bad type'); raise SystemExit(1)",
            ],
            intent="failed probe",
        )
        report = self.cli("review", "--start", "2").stdout
        self.assertIn("伴随警告 2 warning: deprecated", report)
        self.assertIn("error: bad type", report)
        self.assertNotIn("成功但有警告", report)

    def test_extend_tree_without_losing_previous_state(self):
        w, nodes = self.s.load()
        w.root_node_id = "next"
        nodes[0].parent_id = "next"
        nodes.insert(0, Node("next", "blueprint", "Next", None, [], "next"))
        self.s.save_nodes(nodes, "extend", "add blueprint", workspace=w)
        self.assertEqual(self.s.load(), (w, nodes))
        old = self.root / "old"
        self.s.replay(1, old)
        self.assertEqual(Store(old).load(), (self.workspace, self.nodes))

    def test_tree_add_and_stale_view(self):
        path = self.root / "batch.json"
        path.write_text(
            json.dumps([dict(id="third", title="Lemma", literal_statement="True", lean_decl_name="T.third")])
        )
        result = self.cli(
            "tree", "--add", path, "--file", "T.lean", "--under", "goal", "--source", "Paper §2"
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        _, nodes = self.s.load()
        self.assertEqual(nodes[-1].parent_id, "goal")
        self.assertEqual(nodes[-1].lean_file, "T.lean")
        self.assertEqual(nodes[-1].source, "Paper §2")
        self.assertIsNone(nodes[0].source)
        self.assertIn("Paper §2", self.cli("tree", "-n", "third").stdout)
        self.assertNotEqual(self.cli("tree", "--add", path).returncode, 0)
        self.assertEqual(self.s.load()[1], nodes)
        before = self.s.records("operations")
        self.assertIn("T.third", self.cli("tree", "-n", "third").stdout)
        self.assertEqual(self.s.records("operations"), before)

    def test_invalid_import_does_not_write(self):
        path = self.root / "bad.json"
        old = self.s.records("operations")
        for batch in (
            {},
            [],
            [{"id": "broken"}],
            [{"id": "broken", "title": "X", "literal_statement": "Y", "source": " "}],
            [{"id": "broken", "title": "X", "literal_statement": "True", "depends_on": "goal"}],
        ):
            path.write_text(json.dumps(batch))
            result = self.cli("tree", "--add", path)
            self.assertEqual(result.returncode, 2)
            self.assertNotIn("Traceback", result.stderr)
        self.assertEqual(self.s.records("operations"), old)
        self.assertEqual(self.s.load()[1], self.nodes)

    def test_cli_accepts_lean_def_spelling_and_rejects_unknown_kind(self):
        path = self.root / "nodes.json"
        node = dict(id="f", title="F", kind="typo", literal_statement="F")
        path.write_text(json.dumps([node]))
        self.assertIn("unknown node kind", self.cli("tree", "--add", path).stderr)
        path.write_text(json.dumps([{**node, "kind": "def"}]))
        self.assertEqual(self.cli("tree", "--add", path).returncode, 0)
        self.assertEqual(self.s.load()[1][-1].kind, "definition")

    def test_edit_and_check_have_separate_verdicts_and_replayable_input(self):
        (self.s.root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (self.s.root / "lakefile.toml").write_text('name = "Trial"\n')
        code = "theorem demo : True := 42\n"
        (self.s.root / "Trial.lean").write_text(code)
        proc = subprocess.run(
            [
                sys.executable,
                "-m",
                "tenon",
                "check",
                self.s.root,
                "-",
                "--edit",
                "try bad proof",
                "-n",
                "goal",
                "-m",
                "probe",
            ],
            input=code,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        self.assertNotEqual(proc.returncode, 0)
        edit, check = self.s.records("operations")[-2:]
        self.assertEqual((edit["action_kind"], edit["outcome"]), ("edit_proof", "success"))
        self.assertEqual(check["outcome"], "failed")
        self.assertEqual(check["exit_code"], proc.returncode)
        self.assertIn("error", check["friction"])
        self.assertEqual(self.cli("replay", "3", "--input").stdout, code)
        self.assertNotEqual(self.cli("replay", "2", "--input").returncode, 0)
        repeat = self.cli("check", "Trial.lean", "--edit", "unchanged")
        self.assertIn("未发现 Lean 源码变化", repeat.stderr)
        self.assertEqual(repeat.returncode, proc.returncode)
        summary = json.loads(self.cli("review", "--json", "--start", "4").stdout)
        self.assertEqual(summary["unchanged_edits"], [4])
        mixed = subprocess.run(
            [
                sys.executable,
                "-m",
                "tenon",
                "check",
                self.s.root,
                "--actor",
                "worker",
                "-",
                "-k",
                "lookup_api",
            ],
            input="#check Nat\n",
            text=True,
            capture_output=True,
        )
        self.assertEqual(mixed.returncode, 0, mixed.stderr)
        checked = self.s.records("operations", -1)[0]
        self.assertEqual(checked["actor"], "worker")
        self.assertEqual(checked["argv"][-1], "--stdin")
        self.assertEqual(self.s.read_blob(checked["stdin_hash"]), b"#check Nat\n")
