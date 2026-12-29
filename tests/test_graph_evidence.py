"""Synthetic paused journals, kernel receipts and real read transactions. No Lean."""

from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from tenon.kernel_gate import revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.store import Store
from tenon_runtime import graph, monitor_data
from tenon_runtime.proof import LOGS, PENDING, ProofProject
from tenon_runtime.state import SCHEMA


class LiveGraphTests(unittest.TestCase):
    rid = "20260101-000000-123456789a"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.folder = self.home / "runs" / self.rid
        self.root = self.folder / "project" / "main"
        self.root.mkdir(parents=True)
        self.project = ProofProject(self.root.parent, "plan.json", "top")
        self.project.workspaces = ["main"]
        self.goals, nodes = {}, []
        for key, target in (("unit", None), ("middle", "unit"), ("top", "middle")):
            name, file = "Example." + key, key + ".lean"
            header = (f"import {target}\n" if target else "") + f"theorem {name} : True := by"
            proof = f"Example.{target}" if target else "True.intro"
            (self.root / file).write_bytes(f"{header}\n  exact {proof}\n".encode())
            nodes.append(
                Node(
                    key,
                    "theorem",
                    key,
                    None,
                    [target] if target else [],
                    "True",
                    file,
                    name,
                    status="fully_verified",
                    header_hash="f" * 64,
                )
            )
            if key != "middle":
                self.goals[key] = dict(kind="claim", statement="True", proof="main#" + key)
                self.project.targets[key] = dict(workspace="main", file=file, decl=name, header=header)
        self.goals["top"].update(children=["unit"], via="use unit")
        self.project.plan.write_text(json.dumps(dict(root="top", validation="lean", goals=self.goals)))
        self.project._save()
        with closing(sqlite3.connect(self.folder / "runtime.sqlite3")) as db:
            db.executescript(SCHEMA)
            db.execute(
                """INSERT INTO run(id,goal,source,config,state,created,updated,progress)
                          VALUES(?, 'top', 'input', ?, 'paused', 'now', 'now', '{}')""",
                (self.rid, json.dumps(dict(plan="plan.json", fixed=["top", "unit"]))),
            )
            db.execute(
                "INSERT INTO events(time,kind,agent,data) VALUES('now','declare','system:recovery',?)",
                (json.dumps(dict(goal="top", recovered=True)),),
            )
            db.commit()
        self.store = Store(
            self.root, "system:verifier", trace=dict(run_id=self.rid, call_id="submit", tool="proof.submit")
        )
        self.store.init(Workspace("main", "Fixture", ".", "top"), nodes)
        self.audit = self.store.state / "verifications.jsonl"
        self.operations = self.store.state / "operations.jsonl"
        self.src = self.root / "unit.lean"
        self.receipt()

    def receipt(self, call="submit", passed=True, *, direct=True):
        self.store.trace.update(call_id=call, tool="proof.submit" if call == "submit" else "verify.run")
        version = revision(self.store)
        for node in self.store.load()[1]:
            self.store.append(
                "verifications",
                VerificationRecord(
                    node.id,
                    "lean_kernel",
                    version,
                    "a" * 64,
                    passed,
                    False,
                    [],
                    f"'{node.lean_decl_name}' checked",
                    direct_refs=node.depends_on if direct else [],
                ),
            )
        self.store.log("run_check", "", "", channel="lake", outcome="success" if passed else "failed")

    def read(self, **options):
        return monitor_data.snapshot(self.home, self.rid, **options)

    def expect(self, live, **options):
        view = self.read(**options)
        top = view["goals"]["top"]
        self.assertEqual(top["proof"], "main#top")
        self.assertEqual(top["proof_status"], "proved" if live else "pending")
        self.assertIs(top["proof_current"], live)
        node = next(n for n in graph.graph(view)["nodes"] if n["id"] == "top")
        self.assertEqual(node["proof_status"], top["proof_status"])
        self.assertIs(node["proof_current"], live)
        return view

    def test_windows_source_uses_handle_change_not_creation(self):
        from tenon_runtime import monitor_library as lib

        identity = lib._identity
        with (
            patch.object(lib, "_WINDOWS", True),
            patch.object(lib, "_identity", lambda info: (*identity(info)[:4], 1)),
            patch.object(lib, "file_change_token", return_value=7) as token,
        ):
            self.expect(True)
            stamp = self.src.stat()
            self.src.write_bytes(self.src.read_bytes().replace(b"True.intro", b"True.other"))
            os.utime(self.src, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            token.return_value = 8
            self.expect(False)
            self.assertTrue(token.called)

    def test_windows_source_without_change_token_never_reuses_creation_time(self):
        from tenon_runtime import monitor_library as lib

        identity = lib._identity
        with (
            patch.object(lib, "_WINDOWS", True),
            patch.object(lib, "_identity", lambda info: (*identity(info)[:4], 1)),
            patch.object(lib, "file_change_token", return_value=None),
        ):
            self.test_binding_and_history_are_not_live_evidence()

    def test_binding_and_history_are_not_live_evidence(self):
        self.expect(True)
        raw = self.src.read_bytes()
        stamp = self.src.stat()
        self.src.write_bytes(raw.replace(b"True.intro", b"True.other"))
        os.utime(self.src, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        view = self.expect(False)
        self.assertEqual(view["goals"]["top"]["declared_event"], 0)
        self.assertTrue(view["events"][0]["data"]["recovered"])
        self.assertEqual(graph.verdict("top", self.goals, {}, None, {}, None), "pending")
        self.assertEqual(graph.recorded_verdict("top", self.goals, {}, None, {}, None), "proved")
        self.src.unlink()
        self.expect(False)
        self.src.write_bytes(raw)
        self.expect(True)
        for log in (self.audit, self.operations):
            data = log.read_bytes()
            log.unlink()
            self.expect(False)
            log.write_bytes(data)
            self.expect(True)

    def test_hidden_caller_requires_actual_chain_and_valid_receipts(self):
        data = self.audit.read_bytes()
        for change in (
            None,
            dict(passed=False),
            dict(run_id="other"),
            dict(call_id="unknown"),
            dict(direct_refs=[]),
            dict(direct_refs=["unknown"]),
            dict(direct_refs=None),
            dict(external_refs={"Missing.fact": "f" * 64}),
            dict(git_commit="old"),
        ):
            with self.subTest(change=change):
                rows = []
                for row in map(json.loads, data.splitlines()):
                    if row["node_id"] == "middle":
                        if change is None:
                            continue
                        row.update(change)
                    rows.append(json.dumps(row).encode() + b"\n")
                self.audit.write_bytes(b"".join(rows))
                view = self.expect(False)
                self.assertEqual(view["goals"]["unit"]["proof_status"], "proved")
        self.audit.write_bytes(data)
        self.expect(True)

    def test_pure_verify_staging_failure_and_recovery(self):
        with self.project._transaction("main"):
            self.expect(True)
            self.receipt("failed", False)
            self.expect(True)
        self.expect(False)
        with self.project._transaction("main"):
            self.receipt("good")
            self.expect(False)
        self.expect(True)
        with self.project._transaction("main", self.src):
            self.expect(False)
        self.expect(True)

    def test_changed_premise_identity_invalidates_the_caller(self):
        plan = self.project.plan
        raw = plan.read_bytes()
        for change in (dict(statement="False"), dict(kind="definition"), dict(source="another input")):
            data = json.loads(raw)
            data["goals"]["unit"].update(change)
            plan.write_text(json.dumps(data))
            view = self.expect(False)
            self.assertFalse(view["goals"]["unit"]["proof_current"])
        plan.write_bytes(raw)
        self.expect(True)

    def test_carried_binding_uses_committed_node_during_verify(self):
        del self.project.targets["unit"]
        self.project._save()
        self.expect(True)
        with self.assertRaisesRegex(ValueError, "undo"), self.project._transaction("main"):
            (self.store.state / "nodes.json").write_bytes(b"[]")
            unit = self.expect(True)["goals"]["unit"]
            self.assertEqual(unit["decl"], "Example.unit")
            self.assertTrue(unit["proof_current"])
            raise ValueError("undo")

    def test_failed_operation_does_not_inherit_an_earlier_success(self):
        self.expect(True)
        with self.project._transaction("main"):
            self.store.log("run_check", "", "", channel="lake", outcome="failed")
            self.expect(True)
        self.expect(False)
        self.receipt("restored")
        self.expect(True)

    def test_legacy_receipt_cannot_replace_missing_runtime_attribution(self):
        rows = list(map(json.loads, self.audit.read_bytes().splitlines()))
        for row in rows:
            del row["run_id"], row["call_id"]
        self.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
        self.expect(False)

    def test_external_goal_needs_the_imported_header_and_current_source(self):
        root = self.project.root / "dep"
        root.mkdir()
        src = root / "Dep.lean"
        src.write_bytes(b"theorem Dep.fact : True := True.intro\n")
        node = Node(
            "fact",
            "theorem",
            "fact",
            None,
            [],
            "True",
            "Dep.lean",
            "Dep.fact",
            status="fully_verified",
            header_hash="a" * 64,
        )
        dep = Store(root, "system:verifier", trace=dict(self.store.trace, call_id="dep"))
        dep.init(Workspace("dep", "dep", ".", "fact"), [node])
        dep.append(
            "verifications",
            VerificationRecord(
                "fact",
                "lean_kernel",
                revision(dep),
                "f" * 64,
                True,
                False,
                [],
                "'Dep.fact' checked",
                direct_refs=[],
            ),
        )
        dep.log("run_check", "", "", channel="lake")
        self.project.workspaces.append("dep")
        self.project.targets["fact"] = dict(workspace="dep", file="Dep.lean", decl="Dep.fact")
        self.project._save()
        self.goals["fact"] = dict(kind="leaf", statement="True", proof="dep#fact")
        self.goals["top"]["children"].append("fact")
        self.project.plan.write_text(json.dumps(dict(root="top", validation="lean", goals=self.goals)))
        rows = list(map(json.loads, self.audit.read_bytes().splitlines()))
        self.expect(False)
        for token in ("b", "a"):
            rows[1]["external_refs"] = {"Dep.fact": token * 64}
            self.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
            self.expect(token == "a")
        src.unlink()
        self.expect(False)

    def test_staged_success_cannot_replace_an_empty_log(self):
        for log in (self.audit, self.operations):
            log.write_bytes(b"")
            with self.project._transaction("main"):
                self.receipt("staged")
                self.expect(False)
            self.expect(True)

    def test_rollback_staged_nodes_partial_tail_and_invalid_cut(self):
        with self.assertRaisesRegex(ValueError, "undo"), self.project._transaction("main"):
            (self.store.state / "nodes.json").write_text("[]")
            for name in LOGS:
                with (self.store.state / name).open("ab") as out:
                    out.write(b'{"unfinished":')
            self.expect(True)
            marker = self.project.root / PENDING
            raw = marker.read_bytes()
            undo = json.loads(raw)
            del undo["sha256"]
            for end in (None, 0, False, len(self.audit.read_bytes()) - 1, 10**8):
                undo["sizes"]["verifications.jsonl"] = end
                marker.write_text(json.dumps(undo))
                self.expect(False)
            marker.write_bytes(raw)
            raise ValueError("undo")
        self.expect(True)

    def test_overlapping_reader_cannot_use_staged_success(self):
        from tenon_runtime import graph_evidence as evidence

        self.receipt("failed", False)
        before = evidence._receipts
        for rollback in (True, False):
            started = False
            with ExitStack() as stack:

                def interleave(*args):
                    nonlocal started
                    if started:
                        return before(*args)
                    started = True
                    stack.enter_context(self.project._transaction("main"))
                    self.receipt("staged")
                    result = before(*args)
                    if rollback:
                        stack.__exit__(ValueError, ValueError("undo"), None)
                    return result

                with patch.object(evidence, "_receipts", interleave):
                    self.expect(False)
            self.expect(not rollback)

    def test_warm_refresh_no_source_reads_or_walk_and_new_files_invalidate(self):
        from tenon_runtime import monitor_library as lib, delivery_tools

        self.expect(True)
        read = lib._read_bytes
        touched = []

        def watch(path, stamp):
            if path.suffix == ".lean":
                touched.append(path)
            return read(path, stamp)

        with (
            patch.object(lib, "_read_bytes", watch),
            patch.object(lib, "_files", side_effect=AssertionError("full walk")),
            patch.object(os, "scandir", side_effect=AssertionError("directory enumeration")),
            patch.object(delivery_tools, "proof_calls", wraps=delivery_tools.proof_calls) as calls,
        ):
            self.expect(True)
            self.expect(True, after=1)
            self.assertEqual(calls.call_count, 2)
        self.assertEqual(touched, [])
        extra = self.root / "new" / "Extra.lean"
        extra.parent.mkdir()
        self.expect(True)
        extra.write_text("theorem Extra : True := True.intro\n")
        self.expect(False)
        extra.unlink()
        self.expect(True)

    def overlay_config(self):
        with closing(sqlite3.connect(self.folder / "runtime.sqlite3")) as db:
            config = dict(plan="plan.json", prior_proofs={"main#middle": "Example.middle"})
            db.execute("UPDATE run SET config=?", (json.dumps(config),))
            db.commit()

    def test_transient_manifest_loss_rebuilds_both_graph_and_counts(self):
        from tenon_runtime import graph_evidence as evidence

        self.overlay_config()
        normal = self.expect(True)
        with patch.object(
            evidence,
            "_manifest",
            side_effect=[OSError("busy"), unittest.mock.DEFAULT],
            wraps=evidence._manifest,
        ) as read:
            result = self.expect(True, after=1)
        self.assertEqual(read.call_count, 2)
        self.assertEqual(result["reference_scope"], "snapshot")
        self.assertEqual(result["reference_retry"], "source")
        self.assertNotIn("reference_missing", result)
        self.assertEqual(result["proof_dependencies"], normal["proof_dependencies"])

    def test_unreadable_source_is_never_a_complete_deletion(self):
        from tenon_runtime import graph_evidence as evidence

        self.overlay_config()
        normal = self.expect(True)
        for method, code, value in (
            ("_manifest", "source", OSError("private")),
            ("_workspace", "workspace", None),
        ):
            with self.subTest(method=method), patch.object(evidence, method, side_effect=[value, value]) as p:
                view = self.expect(False)
                self.assertEqual(p.call_count, 2)
                self.assertEqual(
                    (view["reference_scope"], view["reference_reason"], view["reference_missing"]),
                    ("limited", code, 1),
                )
                self.assertNotIn("proof_dependencies", view)
                self.assertNotIn("private", json.dumps(view))
        self.assertEqual(self.expect(True)["proof_dependencies"], normal["proof_dependencies"])

    def test_bound_missing_log_and_failed_check_are_distinct(self):
        self.overlay_config()
        self.expect(True)
        for log, code in ((self.audit, "receipts"), (self.operations, "operations")):
            original = log.read_bytes()
            log.unlink()
            view = self.expect(False)
            self.assertEqual(view["reference_scope"], "limited")
            self.assertEqual(view["reference_reason"], code)
            log.write_bytes(original)
            self.expect(True)
        self.receipt("failed", False)
        view = self.expect(False)
        self.assertEqual(view["reference_scope"], "snapshot")
        self.assertNotIn("reference_reason", view)
        self.assertNotIn("proof_dependencies", view)

    def test_unfinished_record_does_not_commit_a_smaller_graph(self):
        self.overlay_config()
        complete = self.expect(True)
        for log, reason in ((self.operations, "operations"), (self.audit, "receipts")):
            original = log.read_bytes()
            self.assertTrue(original.endswith(b"\n"))
            # A whole JSON object without its delimiter and a partial one.
            for tail in (original[:-1], original + b'{"unfinished":'):
                log.write_bytes(tail)
                view = self.expect(False)
                self.assertEqual(view["reference_scope"], "limited")
                self.assertEqual(view["reference_reason"], reason)
                self.assertNotIn("proof_dependencies", view)
            log.write_bytes(original)
            self.assertEqual(self.expect(True)["proof_dependencies"], complete["proof_dependencies"])

    def test_moving_ledger_cannot_yield_a_mixed_overlay(self):
        from tenon_runtime import delivery_tools

        self.overlay_config()
        original = delivery_tools.proof_calls

        def changed(*args, **kwargs):
            rows = original(*args, **kwargs)
            self.audit.write_bytes(self.audit.read_bytes())
            return rows

        with patch.object(delivery_tools, "proof_calls", side_effect=changed) as calls:
            view = self.expect(False)
        self.assertEqual(calls.call_count, 2)
        self.assertEqual(view["reference_scope"], "refresh")
        self.assertEqual(view["reference_reason"], "ledger_changed")
        self.assertNotIn("proof_dependencies", view)
        self.assertIn("proof_dependencies", self.expect(True))

    def test_overlay_and_current_graph_share_the_same_receipts(self):
        from tenon_runtime import delivery_tools

        with closing(sqlite3.connect(self.folder / "runtime.sqlite3")) as db:
            config = dict(plan="plan.json", prior_proofs={"main#middle": "Example.middle"})
            db.execute("UPDATE run SET config=?", (json.dumps(config),))
            db.commit()
        with patch.object(delivery_tools, "proof_calls", wraps=delivery_tools.proof_calls) as calls:
            overlay = self.expect(True)["proof_dependencies"]
            self.assertEqual(overlay["edges"]["top"], ["middle"])
            self.assertEqual(calls.call_count, 1)
        with (
            self.project._transaction("main"),
            patch.object(
                graph, "_before_verify", side_effect=[{}, unittest.mock.DEFAULT], wraps=graph._before_verify
            ),
        ):
            self.receipt("failed", False)
            self.assertEqual(self.expect(True)["proof_dependencies"], overlay)
        self.assertNotIn("proof_dependencies", self.expect(False))
