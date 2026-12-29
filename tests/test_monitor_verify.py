"""Synthetic receipts exercise the display path without launching a prover."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
import os
from pathlib import Path
import sqlite3
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from tenon.kernel_gate import revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.store import Store, digest
from tenon_runtime import monitor_library as library
from tenon_runtime.proof import LOGS, PENDING, ProofProject
from tenon_runtime.state import RunError
from tenon_runtime.workspace import accepted_proof


class CatalogVerificationTests(unittest.TestCase):
    rid = "20260101-000000-123456789a"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.folder = self.home / "runs" / self.rid
        self.root = self.folder / "project" / "main"
        self.root.mkdir(parents=True)
        self.project = ProofProject(self.root.parent, "plan.json", "result")
        self.project.workspaces = ["main"]
        goals, nodes = {}, []
        for key, child in (("base", None), ("middle", "base"), ("result", "middle")):
            deps = [child] if child else []
            file, name = key + ".lean", "Example." + key
            proof = f"Example.{child}" if child else "True.intro"
            src = (f"import {child}\n" if child else "") + f"theorem {name} : True := {proof}\n"
            (self.root / file).write_bytes(src.encode())
            nodes.append(Node(key, "theorem", key, None, deps, "True", file, name, status="fully_verified"))
            self.project.targets[key] = dict(workspace="main", file=file, decl=name)
            goals[key] = dict(proof="main#" + key, children=["base"] if key == "result" else [])
        self.project.plan.write_text(json.dumps(dict(root="result", goals=goals)))
        self.project._save()
        self.state = self.root / ".tenon"
        self.audit = self.state / "verifications.jsonl"
        self.operations = self.state / "operations.jsonl"
        self.marker = self.project.root / PENDING
        with closing(sqlite3.connect(self.folder / "runtime.sqlite3")) as db:
            db.executescript("""
                CREATE TABLE run(id, state, goal, config);
                CREATE TABLE jobs(id, goal, workspace, state);
                INSERT INTO jobs VALUES(1,'result','main','accepted');
            """)
            db.execute("INSERT INTO run VALUES(?,'completed','result',?)", (self.rid, '{"plan":"plan.json"}'))
            db.commit()
        delivery = dict(id=self.rid, state="completed", accepted=True, items=[], counts={})
        (self.folder / "delivery.json").write_text(json.dumps(delivery))
        self.store = Store(
            self.root, "system:verifier", trace=dict(run_id=self.rid, call_id="first", tool="proof.submit")
        )
        self.store.init(Workspace("main", "Example", ".", "result"), nodes)
        self.receipt()
        self.catalog = library.Library(self.home)

    def receipt(self, call="first", *, passed=True):
        self.store.trace.update(call_id=call, tool="proof.submit" if call == "first" else "verify.run")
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
                    direct_refs=node.depends_on,
                    mathlib_refs=[call],
                ),
            )
        self.store.log("run_check", "", "", channel="lake")

    def status(self, expected, call=None):
        for reader in (self.catalog, library.Library(self.home)):
            (block,) = (b for b in reader.read(self.rid)["blocks"] if b["name"] == "Example.result")
            for item in (block, reader.read(self.rid, block["id"])):
                self.assertEqual(item["status"], expected)
                self.assertEqual(item.get("mathlib_refs"), [call] if call else None)

    def test_only_the_committed_receipt_is_visible_until_commit(self):
        self.status("verified", "first")
        with self.project._transaction("main"):
            self.status("verified", "first")
            self.receipt("next")
            self.status("verified", "first")
            with self.assertRaises(RunError):
                accepted_proof(self.home, self.rid, "result")
        self.status("accepted", "next")
        self.assertIn("Example.result", accepted_proof(self.home, self.rid, "result")["code"])
        with self.project._transaction("main"):
            self.status("verified", "next")

    def test_staged_nodes_and_partial_tails_cannot_replace_prior_evidence(self):
        with self.assertRaisesRegex(ValueError, "rollback"), self.project._transaction("main"):
            (self.state / "nodes.json").write_bytes(b"[]")
            for name in LOGS:
                with (self.state / name).open("ab") as f:
                    f.write(b'{"incomplete":')
            self.status("verified", "first")
            raise ValueError("rollback")
        self.status("verified", "first")

    def test_staged_success_cannot_repair_a_missing_or_failed_prefix(self):
        self.receipt("failed", passed=False)
        with self.project._transaction("main"):
            self.receipt("next")
            self.status("draft")
        for log in (self.audit, self.operations):
            log.write_bytes(b"")
            with self.project._transaction("main"):
                self.receipt("next")
                self.status("draft")

    def test_malformed_transaction_or_partial_cut_never_falls_through_to_full_log(self):
        with self.project._transaction("main"):
            saved = self.marker.read_bytes()
            undo = json.loads(saved)
            self.receipt("next")
            self.marker.write_bytes(b"{}")
            self.status("draft")
            for name in LOGS:
                for end in (None, False, -1, undo["sizes"][name] - 1, 10**8):
                    with self.subTest(name=name, end=end):
                        sizes = {**undo["sizes"], name: end}
                        invalid = dict(undo, sizes=sizes)
                        del invalid["sha256"]
                        invalid["sha256"] = digest(json.dumps(invalid, sort_keys=True).encode())
                        self.marker.write_text(json.dumps(invalid))
                        self.status("draft")
            self.marker.write_bytes(saved)
            self.status("verified", "first")

    def test_edit_or_changed_plan_disables_prior_status_even_for_unchanged_file(self):
        with self.project._transaction("main", self.root / "base.lean"):
            self.status("draft")
        with self.project._transaction("main"):
            plan = self.project.plan
            plan.write_bytes(plan.read_bytes() + b"\n")
            self.status("draft")

    def test_dependency_source_and_receipt_invalidation_reach_detail_and_acceptance(self):
        self.receipt("next")
        self.status("accepted", "next")
        source = self.root / "base.lean"
        raw = source.read_bytes()
        source.write_bytes(raw.replace(b"True.intro", b"True.other"))
        with self.project._transaction("main"):
            self.status("draft")
        self.status("draft")
        with self.assertRaises(RunError):
            accepted_proof(self.home, self.rid, "result")
        source.write_bytes(raw)
        self.status("accepted", "next")
        self.audit.write_bytes(
            b"".join(
                line
                for line in self.audit.read_bytes().splitlines(True)
                if json.loads(line)["node_id"] != "base"
            )
        )
        with self.project._transaction("main"):
            self.status("draft")
        self.status("draft")

    def test_actual_calls_cannot_be_inferred_from_plan_or_file_presence(self):
        records = list(map(json.loads, self.audit.read_bytes().splitlines()))
        for change in (
            dict(direct_refs=[]),
            dict(direct_refs=None),
            dict(direct_refs=["missing"]),
            dict(external_refs={"Unknown.extra": "b" * 64}),
            dict(git_commit="old"),
            dict(call_id="unknown"),
            dict(run_id="other"),
            dict(has_sorry=True),
        ):
            with self.subTest(change=change):
                rows = [dict(r, **change) if r["node_id"] == "middle" else r for r in records]
                self.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
                with self.project._transaction("main"):
                    self.status("draft")

    def test_external_signature_must_match_a_unique_checked_declaration(self):
        other = self.project.root / "support"
        other.mkdir()
        (other / "Unit.lean").write_bytes(b"theorem Support.unit : True := True.intro\n")
        node = Node(
            "unit",
            "theorem",
            "Unit",
            None,
            [],
            "True",
            "Unit.lean",
            "Support.unit",
            status="fully_verified",
            header_hash="b" * 64,
        )
        store = Store(other, "system:verifier", trace=dict(self.store.trace, call_id="other"))
        store.init(Workspace("support", "Support", ".", "unit"), [node])
        store.append(
            "verifications",
            VerificationRecord(
                "unit",
                "lean_kernel",
                revision(store),
                "a" * 64,
                True,
                False,
                [],
                "'Support.unit' checked",
                direct_refs=[],
            ),
        )
        store.log("run_check", "", "", channel="lake")
        self.project.workspaces.append("support")
        self.project._save()
        plan = json.loads(self.project.plan.read_bytes())
        plan["goals"]["unit"] = dict(proof="support#unit")
        plan["goals"]["result"]["children"].append("unit")
        self.project.plan.write_text(json.dumps(plan))
        records = list(map(json.loads, self.audit.read_bytes().splitlines()))
        for stamp, expected in (("b", "verified"), ("c", "draft")):
            for row in records:
                if row["node_id"] == "middle":
                    row["external_refs"] = {"Support.unit": stamp * 64}
            self.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in records))
            with self.project._transaction("main"):
                self.status(expected, "first" if stamp == "b" else None)

    def test_cached_unterminated_json_is_not_a_committed_cut(self):
        self.audit.write_bytes(self.audit.read_bytes().rstrip(b"\n"))
        library._ledger(self.audit)
        with self.project._transaction("main"):
            self.status("draft")

    def test_empty_unrelated_workspace_does_not_hide_verified_code(self):
        root = self.project.root / "empty"
        root.mkdir()
        Store(root).init(
            Workspace("empty", "Empty", ".", "empty"), [Node("empty", "theorem", "Empty", None, [], "True")]
        )
        self.project.workspaces.append("empty")
        self.project._save()
        with self.project._transaction("main"):
            self.status("verified", "first")

    def test_file_only_legacy_receipt_is_never_used_during_verification(self):
        self.project.plan.write_text(
            json.dumps(dict(root="result", goals={"result": dict(proof="main#result")}))
        )
        (self.root / "result.lean").write_bytes(b"theorem Example.result : True := True.intro\n")
        for name in ("base.lean", "middle.lean"):
            (self.root / name).unlink()
        nodes = self.state / "nodes.json"
        row = json.loads(nodes.read_bytes())[-1]
        nodes.write_text(json.dumps([{k: row[k] for k in ("id", "status", "lean_file", "lean_decl_name")}]))
        audit = json.loads(self.audit.read_bytes().splitlines()[-1])
        del audit["git_commit"], audit["direct_refs"]
        self.audit.write_bytes(json.dumps(audit).encode() + b"\n")
        self.store.log("run_check", "", "", channel="lake")
        self.status("verified", "first")
        with self.project._transaction("main"):
            self.status("draft")

    def test_pending_revision_or_changed_manifest_blocks_even_a_cached_receipt(self):
        self.receipt("next")
        self.status("accepted", "next")
        pending = self.folder / "revision.pending"
        pending.touch()
        self.status("draft")
        with self.assertRaises(RunError):
            accepted_proof(self.home, self.rid, "result")
        pending.unlink()
        snapshot = json.loads(self.operations.read_bytes().splitlines()[-1])["snapshot"]
        path = self.state / "snapshots" / snapshot
        with self.project._transaction("main"):
            self.status("verified", "next")
            path.write_bytes(path.read_bytes() + b" ")
            self.status("draft")

    def test_windows_no_change_token_rechecks_audit_even_if_all_times_match(self):
        identity = library._identity
        with (
            patch.object(library, "_WINDOWS", True),
            patch.object(library, "_identity", lambda info: (*identity(info)[:4], 1)),
            patch.object(library, "file_change_token", return_value=None) as token,
        ):
            self.test_same_length_rewrite_with_restored_mtime()
            self.assertTrue(token.called)

    def test_same_length_rewrite_with_restored_mtime(self):
        with self.project._transaction("main"):
            self.status("verified", "first")
            stamp = self.audit.stat()
            self.audit.write_bytes(self.audit.read_bytes().replace(b'"first"', b'"other"'))
            os.utime(self.audit, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            self.assertEqual(self.audit.stat().st_size, stamp.st_size)
            self.status("draft")

    def test_reader_retries_transaction_begin_and_rollback_without_using_staged_success(self):
        self.receipt("failed", passed=False)
        self.status("draft")
        original = library._evidence
        for rollback in (False, True):
            started, staged, finish, done = Event(), Event(), Event(), Event()

            def writer():
                self.assertTrue(started.wait(5))
                with self.assertRaisesRegex(ValueError, "rollback"), self.project._transaction("main"):
                    self.receipt("staged")
                    staged.set()
                    self.assertTrue(finish.wait(5))
                    raise ValueError("rollback")
                done.set()

            def interleave(*args, **kwargs):
                if started.is_set():
                    return original(*args, **kwargs)
                started.set()
                self.assertTrue(staged.wait(5))
                result = original(*args, **kwargs)
                if rollback:
                    finish.set()
                    self.assertTrue(done.wait(5))
                return result

            with ThreadPoolExecutor(max_workers=1) as pool:
                future = pool.submit(writer)
                try:
                    with patch.object(library, "_evidence", interleave):
                        self.status("draft")
                finally:
                    finish.set()
                    future.result(timeout=5)
            self.status("draft")
