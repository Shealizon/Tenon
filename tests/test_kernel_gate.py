"""Kernel gate integration tests using a real, isolated Lake project."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from cases.prepare import TOOLCHAIN
from tenon.__main__ import verify_callers
from tenon.kernel_gate import PROBE, _body_keys, revision, verify
from tenon.models import Node, Workspace
from tenon.store import Store


class KernelGateTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (root / "lakefile.toml").write_text(
            'name = "Gate"\ndefaultTargets = ["Gate"]\n\n[[lean_lib]]\nname = "Gate"\n'
        )
        (root / "Gate").mkdir()
        self.upstream = root / "Gate/Basic.lean"
        self.upstream.write_text("theorem Gate.upstream : True := True.intro\n")
        self.main = root / "Gate.lean"
        self.main.write_text("import Gate.Basic\ntheorem Gate.downstream : True := Gate.upstream\n")
        self.store = Store(root)
        self.nodes = [
            Node("down", "theorem", "Downstream", None, ["up"], "True", "Gate.lean", "Gate.downstream"),
            Node("up", "lemma", "Upstream", "down", [], "True", "Gate/Basic.lean", "Gate.upstream"),
        ]

    def initialize(self):
        self.store.init(Workspace("gate", "Gate", ".", "down"), self.nodes)

    def records(self, node_id):
        lines = (self.store.state / "verifications.jsonl").read_text().splitlines()
        return [r for r in map(json.loads, lines) if r["node_id"] == node_id]

    def headers(self):
        return {n.id: n.header_hash for n in self.store.load()[1]}

    def test_imported_signature_is_bound_to_the_actual_preset_module(self):
        self.nodes = self.nodes[:1]
        self.nodes[0].depends_on.clear()
        self.initialize()
        for module, used in (("Gate.Other", False), ("Gate.Basic", True)):
            result = verify(self.store, external={"Gate.upstream": module}, incremental=True)
            self.assertEqual(result, {"down": "fully_verified"})
            refs = self.records("down")[-1]["external_refs"]
            self.assertEqual(set(refs), {"Gate.upstream"} if used else set())

    def test_four_verdicts(self):
        self.upstream.write_text("theorem Gate.upstream : True := by sorry\n")
        with self.main.open("a") as f:
            f.write(
                "axiom Gate.assumed : True\n"
                "theorem Gate.bad : True := Gate.assumed\n"
                "theorem Gate.good : True := True.intro\n"
            )
        for name in ("bad", "good"):
            self.nodes.append(Node(name, "lemma", name, "down", [], "True", "Gate.lean", f"Gate.{name}"))
        self.initialize()
        self.assertEqual(
            verify(self.store),
            {
                "up": "skeleton_valid",
                "down": "locally_proved",
                "bad": "blocked",
                "good": "fully_verified",
            },
        )
        self.assertIn("Gate.assumed", self.records("bad")[-1]["axioms"])
        self.assertIn("sorryAx", self.records("down")[-1]["axioms"])

    def test_proof_regression_with_unchanged_header(self):
        self.initialize()
        self.assertEqual(verify(self.store), {"up": "fully_verified", "down": "fully_verified"})
        before = self.headers()
        self.upstream.write_text("theorem Gate.upstream : True := by sorry\n")
        self.assertNotEqual(self.records("down")[-1]["git_commit"], revision(self.store))
        self.assertEqual(verify(self.store), {"up": "skeleton_valid", "down": "locally_proved"})
        self.assertEqual(self.headers(), before)

    def test_incremental_reuses_only_bodies_and_always_checks_callers(self):
        self.initialize()
        good = verify(self.store)
        baseline = self.records("down")[-1]
        cache = self.store.state / "audit-cache.json"
        self.assertFalse(cache.exists())
        self.assertEqual(verify(self.store, incremental=True), good)
        self.assertTrue(cache.exists())
        cmd = [
            sys.executable,
            "-B",
            "-m",
            "tenon",
            "verify",
            self.store.root,
            "--brief",
            "--incremental",
            "--downstream",
        ]
        result = subprocess.run(
            cmd,
            text=True,
            capture_output=True,
            input=json.dumps({"down": "import Gate\n#check Gate.noSuchCaller\n"}),
        )
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("down downstream", result.stderr)
        self.assertIn("复用声明体指纹 2/2", result.stdout)
        checked = self.records("down")[-1]
        for k in ("content_hash", "direct_refs", "git_commit", "axioms", "output"):
            self.assertEqual(checked[k], baseline[k])
        self.assertEqual(verify(self.store), good)
        self.assertNotIn("复用", self.store.records("operations")[-1]["diff_summary"])
        # A changed binding must still be assessed on a cache hit.
        _, nodes = self.store.load()
        nodes[1].kind = "definition"
        self.store.save_nodes(nodes, "test", "change binding")
        self.assertEqual(verify(self.store, incremental=True), {"down": "blocked", "up": "blocked"})
        self.assertIn("复用声明体指纹 2/2", self.store.records("operations")[-1]["diff_summary"])

    def test_incremental_falls_back_and_rechecks_upstream_changes(self):
        self.initialize()
        expected = verify(self.store, incremental=True)
        cache = self.store.state / "audit-cache.json"
        entries = json.loads(cache.read_text())
        entries["Gate.upstream"][0] = "1-2-3"
        cache.write_text(json.dumps(entries))
        self.assertEqual(verify(self.store, incremental=True), expected)
        self.assertIn("复用声明体指纹 1/2", self.store.records("operations")[-1]["diff_summary"])
        cache.write_text("{")
        self.assertEqual(verify(self.store, incremental=True), expected)
        self.assertIn("复用声明体指纹 0/2", self.store.records("operations")[-1]["diff_summary"])
        self.upstream.write_text("theorem Gate.upstream : True := by sorry\n")
        self.assertEqual(
            verify(self.store, incremental=True), {"up": "skeleton_valid", "down": "locally_proved"}
        )
        self.assertIn("sorryAx", self.records("down")[-1]["axioms"])
        self.assertNotIn("复用声明体指纹 2/2", self.store.records("operations")[-1]["diff_summary"])

    def test_failed_caller_batch_rechecks_only_with_each_original_environment(self):
        self.initialize()
        checks = {
            "down": "import Gate\nexample : True := Gate.downstream",
            "up": "import Gate.Basic\nexample : True := Gate.downstream",
        }
        args = SimpleNamespace(downstream=True, downstream_workers=2, add_refs=False, incremental=False)
        with (
            patch("tenon.__main__._caller_groups", return_value=[(list(checks), "invalid_lean", None)]),
            patch("tenon.__main__.json.load", return_value=checks),
            patch("sys.stderr"),
        ):
            status, _, failed = verify_callers(self.store, args, external=())
        self.assertEqual(set(status.values()), {"fully_verified"})
        self.assertEqual(failed, ["up"])
        calls = self.store.records("operations")[-3:]
        self.assertEqual([r["action_kind"] for r in calls], ["downstream_batch", "downstream", "downstream"])
        self.assertEqual([r["outcome"] for r in calls], ["failed", "success", "failed"])

    def test_incremental_invalidates_private_artifacts_and_build_inputs(self):
        root = self.store.root
        lib = root / ".lake/build/lib/lean"
        lib.mkdir(parents=True)
        (lib / "Gate.olean").write_bytes(b"compiled")
        trace = lib / "Gate.trace"
        trace.write_text('{"depHash":"abc"}')

        def key(probe=PROBE.read_text()):
            return _body_keys(root, ["Gate"], probe)

        original = key()
        self.assertIn("Gate", original)
        for path in (lib / "Gate.olean.private", lib / "Gate.olean.server", root / "lake-manifest.json"):
            path.write_bytes(b"changed")
            self.assertNotEqual(key(), original)
            path.unlink()
        self.assertEqual(key(), original)
        self.assertNotEqual(key("new probe"), original)
        trace.write_text('{"depHash":"def"}')
        self.assertNotEqual(key(), original)
        trace.unlink()
        self.assertEqual(key(), {})

    def test_changed_header_invalidates_downstream_record(self):
        self.initialize()
        self.assertEqual(verify(self.store)["down"], "fully_verified")
        before = self.headers()
        original = self.records("down")[-1]
        # Definitionally equal, so the original downstream file still compiles.
        self.upstream.write_text("theorem Gate.upstream : id True := True.intro\n")
        self.assertEqual(verify(self.store)["down"], "fully_verified")
        self.assertNotEqual(self.headers()["up"], before["up"])
        self.assertEqual(self.headers()["down"], before["down"])
        history = self.records("down")
        self.assertIn(original, history[:-1])
        self.assertNotEqual(original["content_hash"], history[-1]["content_hash"])

    def test_failed_build_blocks_previous_success(self):
        self.initialize()
        self.assertEqual(verify(self.store)["down"], "fully_verified")
        self.upstream.write_text("theorem Gate.upstream : True := 42\n")
        self.assertEqual(verify(self.store), {"up": "blocked", "down": "blocked"})

    def test_brief_report_preserves_audit_and_failures(self):
        self.initialize()
        cmd = [sys.executable, "-m", "tenon", "verify", self.store.root, "--brief"]
        passed = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(passed.returncode, 0, passed.stderr)
        self.assertIn("2/2", passed.stdout)
        self.assertNotIn("Gate.upstream", passed.stdout)
        self.assertIn("Gate.upstream", self.records("up")[-1]["output"])
        self.upstream.write_text("theorem Gate.upstream : True := by sorry\n")
        failed = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(failed.returncode, 1, failed.stderr)
        self.assertIn("0/2", failed.stdout)
        self.assertIn("up=skeleton_valid", failed.stdout)
        self.assertIn("down=locally_proved", failed.stdout)
        self.assertIn("sorryAx", failed.stdout)
        self.assertEqual(len(self.records("up")), 2)

    def test_kind_mismatch_reports_the_cause(self):
        self.nodes[1].kind = "definition"
        self.initialize()
        self.assertEqual(verify(self.store), {"up": "blocked", "down": "blocked"})
        self.assertIn(
            "up 登记种类 definition 与 Lean 种类 theorem 不符",
            self.store.records("operations")[-1]["friction"],
        )

    def test_discarded_argument_is_not_evidence_even_on_a_body_cache_hit(self):
        self.initialize()
        prefix = (
            "import Gate.Basic\ntheorem Gate.downstream : True := by\n"
            "  have aux := Gate.upstream\n  have tmp : True := aux\n"
        )
        self.main.write_text(prefix + "  exact (fun _ : True => True.intro) tmp\n")
        for _ in range(2):
            self.assertEqual(verify(self.store, incremental=True)["down"], "blocked")
            self.assertIn("未实际引用 Gate.upstream", self.store.records("operations")[-1]["friction"])
            self.assertIn("up", self.records("down")[-1]["direct_refs"])
        self.main.write_text(prefix + "  exact (fun _ : True => aux) tmp\n")
        self.assertEqual(verify(self.store, incremental=True)["down"], "fully_verified")

    def test_projecting_the_other_component_cannot_witness_use(self):
        self.initialize()
        prefix = (
            "import Gate.Basic\ntheorem Gate.downstream : True := by\n"
            "  have aux := Gate.upstream\n  have result : True := trivial\n"
        )
        for term in ("(And.intro aux result).2", "(And.intro result aux).1"):
            self.main.write_text(prefix + f"  exact {term}\n")
            self.assertEqual(verify(self.store, incremental=True)["down"], "blocked")
            self.assertIn("未实际引用 Gate.upstream", self.store.records("operations")[-1]["friction"])
        self.main.write_text(prefix + "  exact (And.intro result aux).2\n")
        self.assertEqual(verify(self.store, incremental=True)["down"], "fully_verified")

    def test_optional_reference_addition_is_monotone_and_acyclic(self):
        self.nodes[0].depends_on = []
        self.nodes[1].depends_on = ["down"]
        self.initialize()
        verify(self.store, add_refs=True)
        self.assertIn("未补录依赖", self.store.records("operations")[-1]["friction"])
        _, nodes = self.store.load()
        self.assertEqual([n.depends_on for n in nodes], [[], ["down"]])
        nodes[1].depends_on = []
        self.store.save_nodes(nodes, "remove wrong edge", "repair")
        verify(self.store, add_refs=True)
        self.assertEqual(self.store.load()[1][0].depends_on, ["up"])
        self.assertEqual(self.records("down")[-1]["git_commit"], revision(self.store))
        self.assertIn("down → up", self.store.records("operations")[-1]["diff_summary"])

    def test_detects_unplanned_reference_and_skips_blueprint(self):
        self.nodes[0].depends_on = []
        self.nodes.append(Node("future", "blueprint", "Pending", None, [], "unresolved"))
        self.initialize()
        result = verify(self.store)
        self.assertNotIn("future", result)
        log = self.store.records("operations")[-1]
        self.assertIn("future", log["diff_summary"])
        self.assertIn("up", log["friction"])
        self.assertEqual(set(log["phase_ms"]), {"build", "audit"})
        self.assertEqual(self.store.load()[1][0].depends_on, [])
        self.assertEqual(self.records("down")[-1]["git_commit"], revision(self.store))
        from tenon.kernel_gate import attest

        attest(self.store, {"down": "verified", "up": "verified"}, True)
        query = [sys.executable, "-m", "tenon", "tree", str(self.store.root), "--pending"]
        pending = subprocess.run(query, capture_output=True, text=True)
        self.assertEqual(pending.returncode, 1)
        self.assertIn("future blueprint", pending.stdout)
        self.assertIn("待处理 1", pending.stdout)
        self.assertEqual(subprocess.run(query + ["-n", "up"], capture_output=True).returncode, 0)
        _, nodes = self.store.load()
        nodes[0].literal_statement = "an unchecked statement"
        self.store.save_nodes(nodes, "test", "change natural language")
        self.assertIn("需复审", subprocess.run(query, capture_output=True, text=True).stdout)

    def test_review_requires_current_binding_and_keeps_history(self):
        from tenon.kernel_gate import attest, statement_key

        self.initialize()
        with self.assertRaises(ValueError):
            attest(self.store, {"down": "too early"}, True)
        verify(self.store)
        with self.assertRaises(ValueError):
            attest(self.store, {"down": "valid", "missing": "invalid"}, True)
        self.assertEqual(len(self.records("down")), 1)
        attest(self.store, {"down": "wrong claim"}, False)
        self.assertFalse(self.records("down")[-1]["passed"])
        attest(self.store, {"down": "checked"}, True)
        record = self.records("down")[-1]
        self.assertEqual(record["verifier"], "consistency_check")
        w, ns = self.store.load()
        self.assertEqual(record["statement_hash"], statement_key(w, ns[0]))
        ns[0].source = "paper theorem 2"
        key = statement_key(w, ns[0])
        self.assertNotEqual(record["statement_hash"], key)
        other = statement_key(w, ns[1])
        w.source = "new default"
        self.assertEqual(key, statement_key(w, ns[0]))
        self.assertNotEqual(other, statement_key(w, ns[1]))
        ns[0].source, w.source = None, self.store.load()[0].source
        ns[0].literal_statement = "changed"
        self.assertNotEqual(record["statement_hash"], statement_key(w, ns[0]))
        self.main.write_text("theorem Gate.downstream : False := by sorry\n")
        with self.assertRaises(ValueError):
            attest(self.store, {"down": "stale"}, True)

    def test_rebinding_cannot_reuse_an_audit(self):
        from tenon.kernel_gate import attest

        self.initialize()
        verify(self.store)
        previous = revision(self.store)
        _, nodes = self.store.load()
        nodes[0].notes = "clarify context"
        self.store.save_nodes(nodes, "annotate", "new notes")
        self.assertEqual(revision(self.store), previous)
        for key, value in [
            ("lean_file", "Gate/Basic.lean"),
            ("depends_on", []),
            ("kind", "definition"),
            ("lean_decl_name", "Gate.other"),
        ]:
            _, changed = self.store.load()
            setattr(changed[0], key, value)
            self.store.save_nodes(changed, "edit", key)
            self.assertNotEqual(previous, revision(self.store))
            with self.assertRaises(ValueError):
                attest(self.store, {"down": "stale binding"}, True)
            self.store.save_nodes(nodes, "restore", key)
        self.assertEqual(previous, revision(self.store))
