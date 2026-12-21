"""Temporary proof projects covering scoped tools and runtime attribution."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

from tenon.models import Node, OperationLog, VerificationRecord, Workspace
from tenon.store import Store
from tenon_runtime.proof import ProofError, ProofProject


class TraceTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.workspace = self.root / "main"
        self.workspace.mkdir()
        (self.workspace / "lakefile.toml").write_text('name = "Main"\n[[lean_lib]]\nname = "Main"\n')
        (self.workspace / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        data = {
            "root": "paper",
            "validation": "lean",
            "goals": {
                "paper": {
                    "kind": "group",
                    "statement": "two results",
                    "children": ["local", "other"],
                    "via": "both",
                },
                "local": {"kind": "leaf", "statement": "identity"},
                "other": {"kind": "leaf", "statement": "unrelated"},
            },
        }
        (self.root / "plan.json").write_text(json.dumps(data))
        self.project = ProofProject(self.root, "plan.json", "local")
        self.project.workspaces = ["main"]
        self.project._save()
        self.target = dict(
            workspace="main",
            file="Main/Id.lean",
            decl="Main.ident",
            header="import Init\ntheorem Main.ident (n : Nat) : n = n := by",
        )
        self.store = Store(self.workspace)

    def operation(self, call, actor="worker-1", tool="proof.submit"):
        return self.project.operation(
            run_id="round-a",
            call_id=call,
            actor=actor,
            actor_type="llm",
            role="prover",
            task="local",
            tool=tool,
            channel="internal",
        )

    def registered(self):
        self.store.init(
            Workspace("main", "Main", ".", "known"),
            [
                Node(
                    "known",
                    "theorem",
                    "test",
                    None,
                    [],
                    "identity",
                    lean_file="Main/Id.lean",
                    lean_decl_name="Main.ident",
                )
            ],
        )

    def test_scoped_mutations(self):
        p = self.project
        self.assertEqual(list(p.show()["goals"]), ["local"])
        for change in (
            lambda: p.show("other"),
            lambda: p.resume("other"),
            lambda: p.block("other", "reason"),
            lambda: p.bind("other", "main#known"),
            lambda: p.split("local", "via", ["other"]),
            lambda: p.bind("local", "unrelated#known"),
            lambda: p.block("local", " "),
        ):
            with self.assertRaises(ProofError):
                change()
        self.assertEqual(p.block("local", "--reason")["state"], "blocked")
        with self.assertRaises(ProofError):
            p.block("local", "second reason")
        self.assertEqual(p.resume("local")["state"], "prove")
        self.registered()
        result = p.bind("local", "main#known")
        self.assertNotEqual(result["state"], "done")
        self.assertEqual(p.show()["goals"]["local"]["proof"], "main#known")
        with self.assertRaises(ProofError):
            p.bind("local", "main#known")

    def test_draft_is_not_evidence_or_a_replacement(self):
        p = self.project
        p.declare("local", self.target)
        self.assertIn("exact ?_", p.draft_text("local"))
        self.assertEqual(p.draft_text("local", "  exact ?_"), self.target["header"] + "\n  exact ?_\n")
        for bad in ("run_tac pure ()", "#eval 1", "sorry", "rfl\nlemma y : True := by trivial"):
            with self.subTest(bad=bad), self.assertRaises(ProofError):
                p.draft_text("local", bad)
        with self.assertRaises(ProofError):
            p.bind("local", "main#known")
        with self.assertRaises(ProofError):
            p.submit("local", "")
        self.assertFalse((self.workspace / self.target["file"]).exists())
        self.assertFalse(self.store.state.exists())
        self.assertEqual(p.check()["state"], "prove")

    def test_pending_is_not_recovered_by_a_reader(self):
        p = self.project
        source = self.workspace / "Tentative.lean"
        pending = p.root / ".proof-pending.json"
        with p._transaction("main", source):
            source.write_text("uncommitted")
            backup = pending.read_bytes()
        pending.write_bytes(backup)
        with self.assertRaisesRegex(ProofError, "pending"):
            ProofProject.open(p.root, recover=False)
        self.assertEqual(source.read_text(), "uncommitted")
        self.assertEqual(pending.read_bytes(), backup)
        self.assertEqual(ProofProject.open(p.root).check()["state"], "prove")
        self.assertFalse(source.exists())

    def test_thread_local_calls_and_no_environment_leaks(self):
        p = self.project
        with self.operation("no-state", tool="lean.check") as empty:
            self.assertFalse(p.record_tool("main", "draft"))
        self.assertEqual(empty["operations"], [])
        self.registered()
        self.assertNotIn("call_id", self.store.operation(1))
        with patch.dict(os.environ, TENON_ACTOR="external", TENON_CALL="external"):
            proc = p._run(
                sys.executable,
                "-c",
                "import os; print([k for k in os.environ if k.startswith('TENON_')])",
                cwd=self.workspace,
            )
            self.assertEqual(proc.stdout.strip(), "[]")
            with self.operation("outer", "worker-1", "lean.goals") as outer:
                with self.operation("inner", "worker-2", "lean.check") as inner:
                    self.assertTrue(
                        p.record_tool("main", "--draft", outcome="failed", friction="example", duration_ms=17)
                    )
                self.assertEqual(len(inner["operations"]), 1)
                with ThreadPoolExecutor(max_workers=1) as pool:

                    def run():
                        with self.operation("concurrent", "worker-3", "lean.goals") as other:
                            p.record_tool("main", "goals")
                        return other

                    result = pool.submit(run).result()
                self.assertEqual(len(result["operations"]), 1)
                self.assertEqual(outer["operations"], [])
                p.record_tool("main", "goals")
            self.assertEqual(len(outer["operations"]), 1)
            with self.operation("read", tool="plan.show") as reader:
                p.show()
                p.context("local")
            self.assertEqual(reader["operations"], [])
        rows = self.store.records("operations")[1:]
        self.assertEqual(
            [(r["actor"], r["call_id"]) for r in rows],
            [("worker-2", "inner"), ("worker-3", "concurrent"), ("worker-1", "outer")],
        )
        self.assertEqual(rows[0]["duration_ms"], 17)
        self.assertEqual(rows[0]["diff_summary"], "--draft")
        self.assertEqual(rows[0]["outcome"], "failed")
        self.assertFalse(self.store.records("verifications"))

    def test_metadata_cannot_replace_legacy_fields(self):
        for key in ("actor", "snapshot", "id", "action_kind", "passed"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                Store(self.workspace, trace={"run_id": "x", "call_id": "y", key: "fake"})

    @unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "requires Lean")
    def test_submit_and_automatic_verifier_are_attributed_separately(self):
        p = self.project
        p.declare("local", self.target)
        with self.operation("failed") as failed, self.assertRaises(ProofError):
            p.submit("local", "exact Nat.succ")
        self.assertEqual(failed["operations"], [])
        self.assertFalse(self.store.state.exists())
        with self.operation("submitted") as receipt:
            self.assertEqual(p.submit("local", "rfl", actor="wrong")["state"], "done")
        raw = self.store.records("operations")
        self.assertEqual([r["id"] for r in raw], [r["id"] for r in receipt["operations"]])
        self.assertEqual({r["actor"] for r in raw}, {"worker-1", "system:verifier"})
        for row in raw:
            record = OperationLog(**row)
            self.assertEqual((record.run_id, record.call_id), ("round-a", "submitted"))
            self.assertEqual(
                (record.requested_by, record.actor_type, record.role), ("worker-1", "llm", "prover")
            )
            self.assertEqual(
                (record.task, record.tool, record.caller_channel), ("local", "proof.submit", "internal")
            )
        self.assertEqual(raw[0]["actor"], "worker-1")
        (edit,) = (r for r in raw if r["action_kind"] == "edit_proof")
        self.assertEqual((edit["actor"], edit["node_id"]), ("worker-1", "local"))
        self.assertNotIn(["lake", "env", "lean", self.target["file"]], [r.get("argv") for r in raw])
        self.assertEqual(raw[-1]["actor"], "system:verifier")
        self.assertEqual(raw[-1]["action_kind"], "downstream")
        self.assertEqual(self.store.read_blob(raw[-1]["stdin_hash"]).decode(), p.targets["local"]["check"])
        self.assertEqual(raw[-2]["actor"], "system:verifier")
        [verified] = self.store.records("verifications")
        self.assertTrue(VerificationRecord(**verified).passed)
        self.assertEqual((verified["run_id"], verified["call_id"]), ("round-a", "submitted"))
        with self.operation("accept", tool="verify.run") as final:
            self.assertEqual(p.accept()["state"], "done")
        self.assertGreaterEqual(len(final["operations"]), 2)
        self.assertTrue(all(r["actor"] == "system:verifier" for r in final["operations"]))
        self.assertEqual(self.store.records("verifications")[-1]["call_id"], "accept")
        p.accept()
        self.assertNotIn("call_id", self.store.records("verifications")[-1])
        self.assertNotIn("run_id", self.store.records("operations")[-1])
        self.assertEqual(self.store.records("operations")[-1]["actor"], "system:verifier")

    @unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "requires Lean")
    def test_accept_keeps_downstream_imports_isolated(self):
        p = self.project
        p.goal = "paper"
        p.declare("local", self.target)
        p.declare(
            "other",
            dict(
                workspace="main",
                file="Main/Other.lean",
                decl="Main.other",
                header="import Init\ntheorem Main.other : True := by",
            ),
        )
        p.submit("local", "rfl")
        p.submit("other", "trivial")

        # A combined import environment would accidentally satisfy this caller.
        local = p.targets["local"]
        with patch.dict(local, check=local["check"] + "\nexample : True := Main.other\n"):
            with self.assertRaises(ProofError):
                p.accept()

        with self.operation("retry", tool="verify.run"):
            self.assertEqual(p.accept()["state"], "done")
        checks = [
            r
            for r in self.store.records("operations")
            if r.get("call_id") == "retry" and r["action_kind"] == "downstream"
        ]
        self.assertCountEqual([r["node_id"] for r in checks], ["local", "other"])
        for row in checks:
            self.assertEqual(
                self.store.read_blob(row["stdin_hash"]).decode(), p.targets[row["node_id"]]["check"]
            )
        # Failure rolled back. The two original isolated, successful probes
        # may share a replay process, with the exact batch also available.
        self.assertEqual(checks[0]["caller_batch"], checks[1]["caller_batch"])
        self.assertEqual(sum(r["duration_ms"] is not None for r in checks), 1)
        combined = self.store.read_blob(checks[0]["caller_batch"]).decode()
        self.assertIn("import Main.Id", combined)
        self.assertIn("import Main.Other", combined)
        self.assertEqual(combined.count("example :"), 2)
        # Unrecognized or edited diagnostics cannot authorize a combined check.
        from tenon.__main__ import _caller_groups

        history = self.store.records("operations", snapshots=False)
        isolated = next(r for r in history if r.get("node_id") == "local" and r.get("caller_key"))
        nodes = {n.id: n for n in self.store.load()[1]}
        sources = {k: p.targets[k]["check"] for k in nodes}
        self.assertEqual(len(list(_caller_groups(self.store, sources, nodes, set(nodes)))), 1)
        history.append(dict(isolated, diff_summary="warning: unused variable"))
        with patch.object(self.store, "records", return_value=history):
            groups = list(_caller_groups(self.store, sources, nodes, set(nodes)))
        self.assertEqual(len(groups), 2)
        source = self.workspace / self.target["file"]
        source.write_text(source.read_text().replace("  rfl", "  exact rfl"))
        with self.operation("changed", tool="verify.run"):
            self.assertEqual(p.accept()["state"], "done")
        self.assertFalse(
            any(
                r.get("caller_batch")
                for r in self.store.records("operations")
                if r.get("call_id") == "changed"
            )
        )
