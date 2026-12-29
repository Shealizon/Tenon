"""Local synthetic journals. No network, model or Lean."""

import json
import sqlite3
import unittest
from unittest.mock import patch

from tenon_runtime import RunError, Session
from tenon_runtime.session import DraftChanged
from . import test_runtime_parallel as fixture
from . import test_statement_reuse as reuse

LONG = "-- " + "α🐾\r\n" * 540 + "-- anchor\nexact True.intro"


def confirmed(writer, **args):
    from tenon_runtime.draft_intent import ReplacementRequired

    try:
        return writer.call("proof.edit", **args)
    except ReplacementRequired as request:
        return writer.call("proof.edit", **dict(args, **request.review))


class HistoryTests(unittest.TestCase):
    def setUp(self):
        fixture.ParallelTests.setUp(self)
        self.project.declare("lhs", fixture.claim("lhs"))
        (self.job,) = self.db.assign([self.jobs[0]])
        self.w = self.supervisor._session(self.job["agent"], self.job)
        self.addCleanup(self.w.close)

    def previous(self):
        with Session._cli(self.db) as owner:
            return owner.call("proof.previous", task="lhs")

    def aux(self, body, name="unit"):
        return self.w.call("claim.create", decl="Main." + name, signature=": True", body=body)

    def edit(self, body):
        return confirmed(self.w, proof=body)

    def matched(self, expected):
        data = self.previous()
        for k in ("revision", "author", "updated", "base", "proof", "parts", "modules", "reuse"):
            self.assertEqual(data["previous"][k], expected[k])
        self.assertNotIn("diagnostics", data["previous"])
        self.assertEqual(data["previous"]["commission"], 1)
        self.assertEqual(data["previous"]["run_id"], self.db.id)
        self.assertEqual(data["previous"]["decl"], "Main.lhs")
        self.assertEqual(len(data["source_hash"]), 64)
        return data

    def test_legacy_slot_and_consecutive_aux_then_short(self):
        legacy = self.edit("first\n" + LONG)
        plain = self.edit(LONG)
        self.assertEqual(self.previous()["previous"]["revision"], legacy["revision"])
        first = self.aux("one")
        self.matched(plain)
        second = self.aux("two", "second")
        self.matched(first)
        third = self.aux("three")
        self.matched(second)
        self.edit("short marker")
        self.assertTrue(self.matched(third)["immediate"])
        self.edit("short again")
        self.assertFalse(self.matched(third)["immediate"])
        self.assertEqual(self.db.rows("SELECT revision FROM draft_previous")[0]["revision"], 1)
        self.assertNotIn("anchor", json.dumps(self.db.events()))
        with self.assertRaises(RunError):
            self.w.call("proof.previous")
        self.assertNotIn("anchor", json.dumps(self.w.call("proof.read")))

    def test_noop_reset_and_newer_legacy_slot(self):
        self.edit(LONG)
        a = self.aux("one")
        same = self.edit(LONG)
        self.assertLess(self.previous()["previous"]["revision"], a["revision"])
        flat = self.w.call("leanblock.reset")
        self.matched(same)
        self.edit("short")
        self.assertEqual(self.previous()["previous"]["revision"], flat["revision"])
        self.assertNotIn("source_hash", self.previous())

    def test_stale_race_and_rollback_both_tables(self):
        self.edit(LONG)
        a = self.aux("one")
        prior = self.previous()
        for table in ("draft_previous_bundle", "drafts"):
            for timing, failure in (("BEFORE", "IGNORE"), ("AFTER", "ABORT,'cancel'")):
                with self.db.connect(write=True) as db:
                    db.execute(
                        f"CREATE TRIGGER stop {timing} INSERT ON {table} BEGIN SELECT RAISE({failure}); END"
                    )
                with self.assertRaises((RunError, sqlite3.IntegrityError)):
                    self.aux("two")
                with self.db.connect(write=True) as db:
                    db.execute("DROP TRIGGER stop")
                self.assertEqual(self.w.call("proof.read"), a)
                self.assertEqual(self.previous(), prior)
        with self.assertRaises(DraftChanged):
            self.w.call("proof.edit", proof="wrong", revision=a["revision"], base="changed")
        original = self.w._save_draft

        def compete(*args, **kwargs):
            with self.supervisor._session(self.job["agent"], self.job) as b:
                confirmed(b, proof="winner")
            return original(*args, **kwargs)

        with patch.object(self.w, "_save_draft", side_effect=compete), self.assertRaises(DraftChanged):
            self.edit("loser")
        self.matched(a)
        self.assertEqual(self.w.call("proof.read")["proof"], "winner")

    def test_corruption_does_not_fall_back_to_legacy(self):
        self.edit("old" + LONG)
        self.edit(LONG)
        self.aux("one")
        self.edit("short")
        with self.db.connect(write=True) as db:
            db.execute("UPDATE draft_previous_bundle SET source=source||' '")
        with self.assertRaises(RunError):
            self.previous()

    def test_interrupted_after_history_and_before_commit(self):
        from tenon_runtime import state

        self.edit(LONG)
        self.aux("first")
        head = self.w._saved("lhs")
        memo = self.previous()
        original = state._write_boundary
        stopped = False

        def interrupt(db, *, begin):
            nonlocal stopped
            if not begin and not stopped and db.execute("SELECT proof FROM drafts").fetchone()[0] == "short":
                stopped = True
                raise InterruptedError
            original(db, begin=begin)

        with (
            patch.object(state, "_write_boundary", side_effect=interrupt),
            self.assertRaises(InterruptedError),
        ):
            self.edit("short")
        self.assertTrue(stopped)
        self.assertEqual(self.w._saved("lhs"), head)
        self.assertEqual(self.previous(), memo)

    def test_fixed_module_bodies_use_the_same_slot(self):
        target = fixture.claim("rhs")
        helper = fixture.helper("theorem")
        target["modules"] = [helper]
        target["header"] = "import Main.Shared\n" + target["header"]
        self.project.declare("rhs", target)
        self.db.job(self.job, "rejected")
        (job,) = self.db.assign([self.jobs[1]])
        with self.supervisor._session(job["agent"], job) as w:
            first = w.call("proof.edit", proof=LONG, parts=[dict(decl=helper["decl"], body="one")])
            confirmed(w, proof=LONG, parts=[dict(decl=helper["decl"], body="two")])
        with Session._cli(self.db) as owner:
            prior = owner.call("proof.previous", task="rhs")["previous"]
        self.assertEqual(prior["preset"], [helper])
        self.assertEqual(prior["parts"], first["parts"])
        self.assertEqual(prior["modules"], [])

    def test_cross_commission_and_grant_boundaries(self):
        self.edit(LONG)
        self.aux("one")
        self.edit("short")
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.revision',2)")
        self.assertIsNone(self.previous()["previous"])


class ReuseHistoryTests(unittest.TestCase):
    setUp = reuse.StatementReuseTests.setUp
    batch = reuse.StatementReuseTests.batch
    audit = reuse.StatementReuseTests.audit

    def test_reuse_and_helper_are_same_revision(self):
        w, names = self.batch()
        w.call("proof.edit", proof=LONG)
        one = w.call("leanblock.use", decls=names[:2])
        two = w.call("leanblock.use", decl=names[2])
        with Session._cli(self.db) as owner:
            p = owner.call("proof.previous", task="problem")["previous"]
            self.assertEqual(p["reuse"], one["reuse"])
            self.assertEqual(p["revision"], one["revision"])
            three = w.call("claim.create", decl="Main.unit", signature=": True", body="trivial")
            self.assertEqual(
                owner.call("proof.previous", task="problem")["previous"]["revision"], two["revision"]
            )
            confirmed(w, proof="short")
            p = owner.call("proof.previous", task="problem")["previous"]
            for key in ("proof", "base", "parts", "modules", "reuse"):
                self.assertEqual(p[key], three[key])
