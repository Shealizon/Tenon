"""Run health and recovery on disposable copies. No Codex connection."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime.checkpoints import list_checkpoints
from tenon_runtime.monitor_data import snapshot
from tenon_runtime.proof import ProofProject
from tenon_runtime.recovery import auto_checkpoint, inspect_run, repair_run, restore_declaration_events
from tenon_runtime.report import review, save_review
from tenon_runtime.runtime import launch
from tenon_runtime.state import BudgetExhausted, Journal, RunError


class RunHealthTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.db = self.create()

    def create(self):
        db = Journal.new(self.home)
        source = db.path / "input"
        prepare("nat", source)
        p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                plan="plan.json",
                owner="human",
                codex="disabled",
                max_agents=4,
                max_turns=4,
                timeout=2,
                lean_timeout=60,
                attempts=2,
                management="layered",
                fixed=list(p.targets),
            ),
        )
        db.frontier(p.next())
        return db

    def cli(self, *args, code=0):
        env = dict(os.environ)
        env.pop("TENON_TOKEN_FILE", None)
        path = Path(__file__).resolve().parents[1] / "bin" / "tenon"
        result = subprocess.run(
            [sys.executable, str(path), "--home", self.home, "--json", *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=20,
        )
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        return json.loads(result.stdout or result.stderr)

    def turn(self, name, proof=False):
        db = self.db
        db.begin_turn(name, "nat" if proof else "plan", proving=proof)
        db.thread(name, "id-" + name, proof="nat" if proof else None)
        db.end_turn(name, 3, True)

    def test_reset_is_targeted_atomic_and_unambiguous(self):
        db = self.db
        self.turn("owner")
        self.turn("manager:nat")
        self.turn("prover:nat", True)
        with self.assertRaises(RunError):
            db.start(extra_turns=2, fresh_task="nat")
        self.assertEqual(db.info()["config"]["max_turns"], 4)
        self.assertEqual(db.info()["state"], "paused")
        with patch("tenon_runtime.runtime.subprocess.Popen"):
            launch(db, fresh_task="prove:nat")
        self.assertFalse(db.rows("SELECT * FROM prover_threads"))
        self.assertEqual(
            {a["thread_id"] for a in db.agents() if a["thread_id"]}, {"id-owner", "id-manager:nat"}
        )
        db.reset_task("plan:nat")
        self.assertEqual([a["thread_id"] for a in db.agents() if a["thread_id"]], ["id-owner"])

    def test_dead_process_reports_unanswered_calls_and_keeps_charge(self):
        db = self.db
        with db.lock():
            db.start()
            db.begin_turn("manager:nat", "plan")
            self.assertEqual(review(db)["pending_calls"], 1)
        self.assertEqual(db.info()["state"], "interrupted")
        result = review(db)
        self.assertEqual((result["calls"], result["unknown_calls"], result["failed_calls"]), (1, 1, 0))
        with db.lock():
            db.start()
            self.turn("manager:nat")
            self.assertEqual(review(db)["unknown_calls"], 1)
        self.assertEqual(db.info()["config"]["charged_turns"], 2)

    def test_deleted_event_cannot_refund_or_trigger_more_requests(self):
        db = self.db
        for _ in range(4):
            self.turn("manager")
        with db.connect(write=True) as conn:
            conn.execute(
                "DELETE FROM events WHERE id=(SELECT min(id) FROM events WHERE kind='model_request')"
            )
        self.assertEqual(inspect_run(db)["issues"][0]["code"], "usage")
        with self.assertRaises(BudgetExhausted):
            db.begin_turn("manager", "plan")
        with patch("tenon_runtime.runtime.subprocess.Popen") as spawned, self.assertRaises(RunError):
            launch(db, extra_turns=1)
        spawned.assert_not_called()
        self.assertEqual(db.info()["config"]["max_turns"], 4)

    def test_damaged_run_does_not_hide_healthy_runs(self):
        healthy = self.create()
        self.db.database.write_bytes(b"not a sqlite file" * 40)
        rows = self.cli("list")
        self.assertIn(healthy.id, [r["id"] for r in rows])
        self.assertIn("damaged", [r["state"] for r in rows])
        self.assertFalse(self.cli("doctor", "--run", self.db.id, code=1)["ok"])
        self.db.database.unlink()
        self.assertFalse(self.cli("doctor", "--run", self.db.id, code=1)["ok"])
        self.assertFalse(self.db.database.exists())
        with healthy.connect(write=True) as conn:
            conn.execute("DELETE FROM run")
        self.assertFalse(inspect_run(healthy)["ok"])
        with self.assertRaises(RunError):
            healthy.info()

    def test_candidates_are_quarantined_and_reassigned_without_automatic_proof(self):
        for status, result in (("conditional", None), ("conditional", "{}"), ("delivered", "{broken")):
            with self.subTest(status=status, result=result):
                db = self.create()
                db.assign([dict(agent="prover:nat", goal="nat", workspace="main", instruction="test")])
                with db.connect(write=True) as conn:
                    conn.execute("UPDATE jobs SET state=?, result=?", (status, result))
                self.assertEqual(inspect_run(db)["issues"][0]["code"], "candidate")
                self.assertEqual(db.rows("SELECT state FROM jobs")[0]["state"], status)
                with db.lock():
                    report = repair_run(db)
                self.assertTrue(report["ok"], report)
                self.assertEqual(db.conditions(), [])
                (job,) = db.pending()
                self.assertEqual(
                    (job["state"], job["agent"], job["instruction"]), ("assigned", "prover:nat", "test")
                )
                (previous,) = db.rows("SELECT original FROM recovery_archive")
                self.assertEqual(json.loads(previous["original"])["result"], result)
                self.assertTrue(inspect_run(db)["ok"])
                self.assertFalse(db.agents())

    def test_bad_draft_quarantine_invalidates_previous_revision(self):
        db = self.db
        db.assign([dict(agent="prover:nat", goal="nat", workspace="main", instruction="test")])
        with db.connect(write=True) as conn:
            conn.execute("CREATE TABLE drafts(task,revision,proof,updated,diagnostics,parts)")
            conn.execute("INSERT INTO drafts VALUES('nat',2,'old','now',NULL,'broken')")
        self.assertFalse(inspect_run(db)["ok"])
        with db.lock():
            self.assertTrue(repair_run(db)["ok"])
        self.assertEqual(db.rows("SELECT revision,proof FROM drafts"), [dict(revision=3, proof="")])
        self.assertNotIn("broken", str(db.events()))

    def test_damage_to_diagnostics_and_frontier_preserves_candidate_for_recheck(self):
        db = self.db
        (job,) = db.assign([dict(agent="prover:nat", goal="nat", workspace="main", instruction="test")])
        db.job(job, "conditional", result=dict(proof="rfl", message="saved"))
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET progress='broken'")
            conn.execute("CREATE TABLE drafts(task,revision,proof,updated,diagnostics,parts)")
            conn.execute("INSERT INTO drafts VALUES('nat',2,'rfl','now','broken','[]')")
        self.assertFalse(inspect_run(db)["ok"])
        with db.lock():
            self.assertTrue(repair_run(db)["ok"])
        self.assertTrue(db.info()["progress"])
        self.assertEqual(
            db.rows("SELECT revision,proof,diagnostics FROM drafts"),
            [dict(revision=2, proof="rfl", diagnostics=None)],
        )
        (task,) = db.pending()
        self.assertEqual((task["state"], task["result"]["proof"]), ("delivered", "rfl"))
        self.assertTrue(inspect_run(db)["ok"])

    def test_missing_commission_prevents_new_intake(self):
        db = self.db
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_set(config,'$.inventory',1),state='completed'")
        issue_codes = {i["code"] for i in inspect_run(db)["issues"]}
        self.assertIn("scope", issue_codes)
        self.assertIn("delivery", issue_codes)

    def test_checkpoint_restore_even_when_original_db_is_gone(self):
        db = self.db
        self.turn("manager")
        saved = self.cli("checkpoint", "--run", db.id)
        db.database.unlink()
        self.assertEqual(
            self.cli("checkpoint", "--run", db.id, "--list")[0]["checkpoint"], saved["checkpoint"]
        )
        clone = self.cli("restore", "--run", db.id, "--checkpoint", saved["checkpoint"])
        self.assertNotEqual(clone["id"], db.id)
        self.assertEqual(self.cli("doctor", "--run", clone["id"])["charged_turns"], 1)
        self.assertFalse(db.database.exists())

    def test_recover_declarations_only_from_verified_workspace_bindings(self):
        db = self.db
        plan = {
            "root": "root",
            "validation": "lean",
            "goals": {
                "root": {
                    "kind": "group",
                    "statement": "根",
                    "via": "分解",
                    "children": ["nat", "pending"],
                },
                "nat": {
                    "kind": "leaf",
                    "statement": "已核验",
                    "proof": "main#nat",
                },
                "pending": {"kind": "leaf", "statement": "待处理"},
            },
        }
        (db.project / "plan.json").write_text(json.dumps(plan), encoding="utf-8")
        workspace = db.project / "main"
        (workspace / ".tenon").mkdir()
        (workspace / ".tenon/workspace.json").write_text(
            json.dumps(
                {
                    "id": "main",
                    "title": "测试工程",
                    "lean_project_root": ".",
                    "root_node_id": "nat",
                }
            ),
            encoding="utf-8",
        )
        (workspace / ".tenon/operations.jsonl").write_text("", encoding="utf-8")
        (workspace / ".tenon/verifications.jsonl").write_text("", encoding="utf-8")
        (workspace / ".tenon/nodes.json").write_text(
            json.dumps(
                [
                    {
                        "id": "nat",
                        "kind": "theorem",
                        "title": "已核验",
                        "parent_id": None,
                        "depends_on": [],
                        "literal_statement": "已核验",
                        "status": "fully_verified",
                        "lean_file": "Demo/Main.lean",
                        "lean_decl_name": "Demo.addZero",
                        "header_hash": "abc",
                    },
                    {
                        "id": "pending",
                        "kind": "theorem",
                        "title": "待处理",
                        "parent_id": "nat",
                        "depends_on": [],
                        "literal_statement": "待处理",
                        "status": "pending",
                        "lean_file": "Demo/Pending.lean",
                        "lean_decl_name": "Demo.pending",
                    },
                ]
            ),
            encoding="utf-8",
        )
        (workspace / "Demo").mkdir()
        (workspace / "Demo/Main.lean").write_text(
            "theorem Demo.addZero (n : Nat) : n + 0 = n := by\n  exact Nat.add_zero n\n",
            encoding="utf-8",
        )
        with db.lock():
            self.assertEqual(restore_declaration_events(db), ["nat"])
            self.assertEqual(restore_declaration_events(db), [])
        rows = db.rows("SELECT kind,data FROM events WHERE kind='declare'")
        self.assertEqual(len(rows), 1)
        self.assertTrue(json.loads(rows[0]["data"]).get("recovered"))
        self.assertEqual(
            db.rows("SELECT * FROM events WHERE kind='declare' AND json_extract(data,'$.goal')='pending'"), []
        )

    def test_rebuild_exports_and_restore_missing_source(self):
        db = self.db
        p = ProofProject.open(db.project)
        (job,) = db.assign([dict(agent="prover:nat", goal="nat", workspace="main", instruction="test")])
        p.submit("nat", "rfl")
        db.job(job, "accepted")
        db.state("completed")
        save_review(db)
        self.assertIsNone(snapshot(self.home, db.id)["integrity"])
        (db.path / "delivery.json").unlink()
        self.assertEqual(snapshot(self.home, db.id)["integrity"], "missing")
        self.assertTrue(self.cli("repair", "--run", db.id)["ok"])
        lean = db.project / "main" / p.targets["nat"]["file"]
        raw = lean.read_bytes()
        lean.unlink()
        current = snapshot(self.home, db.id)
        self.assertIsNone(current["delivery"])
        self.assertEqual(current["integrity"], "changed")
        self.assertFalse(self.cli("doctor", "--run", db.id, code=1)["ok"])
        self.assertFalse(lean.exists())
        self.assertTrue(self.cli("repair", "--run", db.id)["ok"])
        self.assertEqual(lean.read_bytes(), raw)
        self.assertTrue(snapshot(self.home, db.id)["delivery"]["accepted"])
        lean.write_text("-- edited independently")
        self.assertFalse(self.cli("repair", "--run", db.id, code=1)["ok"])
        self.assertEqual(lean.read_text(), "-- edited independently")

    def test_live_health_check_allows_worker_begin_and_is_read_only(self):
        db = self.db
        connect = sqlite3.connect
        readers = []

        def track(path, **kwargs):
            conn = connect(path, **kwargs)
            readers.append((path, conn))
            return conn

        started = Event()

        def worker():
            with db.connect(write=True) as other:
                other.execute("UPDATE run SET detail='worker'")
                started.set()

        def during_check(config):
            uri, reader = readers[0]
            self.assertTrue(uri.endswith("?mode=rw"))
            self.assertEqual(reader.execute("PRAGMA query_only").fetchone()[0], 1)
            self.assertTrue(reader.in_transaction)
            # A mode=ro reader in this process makes this fail on macOS.
            future = pool.submit(worker)
            self.assertTrue(started.wait(3))
            # The writer can commit once the snapshot releases its read lock.
            results.append(future)

        results = []
        with (
            db.lock(),
            ThreadPoolExecutor(1) as pool,
            patch("sqlite3.connect", side_effect=track),
            patch("tenon_runtime.recovery.budget.check", side_effect=during_check) as check,
        ):
            auto_checkpoint(db)
        check.assert_called_once()
        results[0].result()
        self.assertEqual(db.info()["detail"], "worker")
        self.assertEqual(db.events()[-1]["kind"], "checkpoint")
        with patch("sqlite3.connect", wraps=connect) as standalone:
            self.assertTrue(inspect_run(db)["ok"])
        self.assertTrue(standalone.call_args_list[0].args[0].endswith("?mode=ro"))

    def test_backup_failure_is_visible_without_changing_run(self):
        db = self.db
        with db.lock(), patch("tenon_runtime.checkpoints.checkpoint", side_effect=OSError("no space")):
            auto_checkpoint(db)
        self.assertEqual(db.events()[-1]["kind"], "checkpoint_failed")
        self.assertFalse(list_checkpoints(self.home, db.id))
        self.assertEqual(db.info()["state"], "paused")
