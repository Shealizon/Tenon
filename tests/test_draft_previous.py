"""Synthetic, offline replacement of an existing single-body draft."""
import json
import sqlite3
import unittest
from unittest.mock import patch

from tenon_runtime import RunError
from tenon_runtime.cli import parser
from tenon_runtime.lean import LeanTools
from tenon_runtime.session import Session
from tenon_runtime.tool_cli import invoke

from . import test_long_draft_input as fixture


class PreviousTests(unittest.TestCase):
    setUp = fixture.LongDraftTests.setUp
    writer = fixture.LongDraftTests.writer
    short = "first\nsecond\nthird"

    def previous(self, task="problem"):
        with Session._cli(self.db) as owner:
            return owner.call("proof.previous", task=task)["previous"]

    def edit(self, version, body):
        with self.writer() as w:
            from .test_draft_bundle_history import confirmed
            return confirmed(w, revision=version, base=self.current["base"], proof=body)

    def test_premise_change_then_three_lines_and_fresh_owner(self):
        new = self.edit(1, self.short)
        self.assertEqual((new["revision"], new["proof"]), (2, self.short))
        with self.writer() as w:
            self.assertIsNone(w.call("lean.diagnostics")["result"])
            self.assertNotIn(self.body, json.dumps(w.call("proof.read"), ensure_ascii=False))
        args = parser().parse_args(["proof", "previous", "--task", "problem"])
        result = invoke(self.db, args)
        self.assertEqual((result["run_id"], result["task"], result["current_revision"]),
                         (self.db.id, "problem", 2))
        self.assertEqual(result["previous"], dict(revision=1, base=self.first["base"], proof=self.body))
        self.assertNotIn(self.body[:100], json.dumps(self.db.events(), ensure_ascii=False))
        with self.writer() as w:
            self.assertEqual(w.call("proof.read")["proof"], self.short)

    def test_same_body_short_edits_and_rotation(self):
        self.assertIsNone(self.previous())
        self.edit(1, self.body)
        self.assertIsNone(self.previous())
        self.edit(2, self.short)
        self.edit(3, "tiny")
        self.assertEqual(self.previous(), dict(revision=2, base=self.current["base"], proof=self.body))
        replacement = "长稿🌲\r\n" * 5000
        self.edit(4, replacement)
        self.edit(5, "short")
        self.assertEqual(self.previous(), dict(revision=5, base=self.current["base"], proof=replacement))
        self.assertEqual(len(self.db.rows("SELECT task FROM draft_previous")), 1)

    def test_first_save_abort_and_short_boundary(self):
        with self.db.connect(write=True) as db:
            db.execute("""CREATE TRIGGER stop_first BEFORE INSERT ON drafts
                          BEGIN SELECT RAISE(IGNORE); END""")
        with self.assertRaises(RunError):
            self.edit(1, self.short)
        with self.db.connect(write=True) as db:
            self.assertFalse(db.execute("SELECT 1 FROM sqlite_master WHERE name='draft_previous'").fetchone())
            db.execute("DROP TRIGGER stop_first")
        self.edit(1, "x" * 1999)
        self.edit(2, "x" * 2000)
        self.assertEqual(self.previous()["proof"], self.body)
        self.edit(3, self.short)
        self.assertEqual(self.previous()["proof"], "x" * 2000)

    def test_access_boundaries(self):
        self.edit(1, self.short)
        self.assertIsNone(self.previous("child"))
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.owner','llm')")
        with self.writer() as w, Session._internal(self.db, self.project, "owner") as agent:
            for session in (w, agent):
                with self.assertRaises(RunError):
                    session.call("proof.previous", task="problem")
        with Session._cli(self.db) as owner:
            for args in (dict(task="missing"), dict(task="problem", workspace="foreign"),
                         dict(task="problem", run_id="other"), {}):
                with self.assertRaises(RunError):
                    owner.call("proof.previous", **args)
        # Even the same task ID and declaration in a separate project have no such history.
        other_project = fixture.LongDraftTests()
        self.addCleanup(other_project.doCleanups)
        other_project.setUp()
        with Session._cli(other_project.db) as owner:
            self.assertIsNone(owner.call("proof.previous", task="problem")["previous"])
        for key, other in (("run_id", "foreign"), ("workspace", "other"), ("decl", "Other.x"),
                           ("commission", 2), ("revision", 2)):
            with self.db.connect(write=True) as db:
                original = db.execute("SELECT " + key + " FROM draft_previous").fetchone()[0]
                db.execute("UPDATE draft_previous SET " + key + "=?", (other,))
            self.assertIsNone(self.previous())
            with self.db.connect(write=True) as db:
                db.execute("UPDATE draft_previous SET " + key + "=?", (original,))
        self.assertEqual(self.previous()["proof"], self.body)

    def test_both_writes_roll_back_and_diagnostics_do_not_transfer(self):
        self.edit(1, self.short)
        second = "b" * 25000
        self.edit(2, second)
        with self.writer() as w, patch.object(LeanTools, "check", return_value=dict(ok=True, diagnostics=[])):
            w.call("lean.check")
            before = w._saved("problem")
            self.assertTrue(w.call("lean.diagnostics")["result"]["ok"])
        saved = self.previous()
        for table in ("drafts", "draft_previous"):
            with self.db.connect(write=True) as db:
                db.execute(f"""CREATE TRIGGER stop_write AFTER INSERT ON {table}
                               BEGIN SELECT RAISE(ABORT,'injected'); END""")
            with self.assertRaisesRegex(sqlite3.IntegrityError, "injected"):
                self.edit(3, self.short)
            with self.db.connect(write=True) as db:
                db.execute("DROP TRIGGER stop_write")
            with self.writer() as w:
                self.assertEqual(before, w._saved("problem"))
            self.assertEqual(self.previous(), saved)
        with self.db.connect(write=True) as db:
            db.execute("""CREATE TRIGGER skip_copy BEFORE INSERT ON draft_previous
                          BEGIN SELECT RAISE(IGNORE); END""")
        with self.assertRaises(RunError):
            self.edit(3, self.short)
        with self.db.connect(write=True) as db:
            db.execute("DROP TRIGGER skip_copy")
        with self.writer() as w:
            self.assertEqual(w._saved("problem"), before)
        for revision, body in ((2, self.short), (3, "  "), (3, '{"revision":3,"changes":[]}')):
            with self.assertRaises(RunError):
                self.edit(revision, body)
            self.assertEqual(self.previous(), saved)
        self.edit(3, self.short)
        self.assertEqual(self.previous()["proof"], second)
        with self.writer() as w:
            self.assertIsNone(w.call("lean.diagnostics")["result"])
            self.assertIsNone(w._saved("problem")["diagnostics"])
