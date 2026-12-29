"""Synthetic protocol and transaction tests only. No project, Journal, client or checker."""
import json
import sqlite3
import unittest
from contextlib import ExitStack, contextmanager
from types import SimpleNamespace
from unittest.mock import patch

from tenon_runtime import RunError, Session, draft_history, draft_intent, flash, model_view, session
from tenon_runtime.codex import _matches
from tenon_runtime.protocol import bounded_result, proof_request
from tenon_runtime.session import DraftChanged
from tenon_runtime.tools import TOOLS, SerializedEdit, validate


class Memory:
    id = "R"

    def __init__(self):
        self.c = sqlite3.connect(":memory:")
        self.c.row_factory = sqlite3.Row
        self.c.executescript("""
            CREATE TABLE run(id,config,state);
            INSERT INTO run VALUES('R','{}','paused');
            CREATE TABLE jobs(id,agent,goal,state);
            INSERT INTO jobs VALUES(1,'U','T','assigned');
        """)

    @contextmanager
    def connect(self, write=False):
        with self.c:
            if write:
                self.c.execute("BEGIN IMMEDIATE")
            yield self.c


class Writer:
    _save_draft = Session._save_draft
    _draft = Session._draft
    _saved = Session._saved
    read_draft = staticmethod(Session.read_draft)
    _revision = 1
    _taking = _edit_source = _submission = None


class IntentTests(unittest.TestCase):
    def setUp(self):
        self.w = Writer()
        self.w._lean_timing = {}
        self.w.db = Memory()
        self.c = self.w.db.c
        self.addCleanup(self.c.close)
        self.w.actor = SimpleNamespace(name="U", role="prover", kind="program", job_id=1)
        self.t = dict(decl="ID", workspace="W", file="F", header="H", modules=[dict(decl="x")])
        self.env = SimpleNamespace(
            targets={"T": self.t}, premises=lambda *a: [], base=lambda *a: "B",
            extended=lambda *a, **k: self.t, _new_claim=lambda *a, **k: None, _validate=lambda *a, **k: None,
        )
        stack = ExitStack()
        self.addCleanup(stack.close)
        stack.enter_context(patch.object(session, "render", return_value={}))
        stack.enter_context(patch.object(session, "preview", return_value=""))
        self.parts = [dict(decl="x", body="📍\r\n")]
        self.long = "甲\r\n" * 1024 + "乙" + "\n丙" * 1024

    def edit(self, proof, **kw):
        args = dict(proof=proof, **kw)
        validate("proof.edit", args)
        return self.w._draft(self.env, "proof.edit", "T", "W", args, None)

    def head(self):
        return self.w._saved("T")

    def challenge(self, proof, **kw):
        before = self.snapshot()
        with self.assertRaises(draft_intent.ReplacementRequired) as ctx:
            self.edit(proof, **kw)
        self.assertEqual(self.snapshot(), before)
        return ctx.exception

    def snapshot(self):
        return {t: [tuple(r) for r in self.c.execute("SELECT * FROM " + t + " ORDER BY rowid")]
                for t, in self.c.execute("SELECT name FROM sqlite_master WHERE type='table'")}

    def archive(self):
        rows = self.c.execute("SELECT source,source_hash FROM draft_bundle_archive ORDER BY commission,revision")
        items = []
        for raw, sha in rows:
            self.assertEqual(draft_history.digest(raw), sha)
            items.append(json.loads(raw))
        return items

    def previous(self):
        return draft_history.previous(self.c, "R", self.w._revision, "T", "W", "ID")["previous"]

    def test_observed_revision_on_a_rejected_replace_is_the_intact_head(self):
        self.edit("one")
        self.assertEqual(self.w._lean_timing["input_revision"], 0)
        self.challenge("two")
        self.assertEqual(self.w._lean_timing["input_revision"], self.head()["revision"])

    def test_short_single_replacement_requires_exact_consent(self):
        self.t.pop("modules")
        self.edit("a" * 2000)
        request = self.challenge("x" * 500)
        with self.assertRaises(RunError):
            self.edit("y", **request.review)
        self.assertEqual(self.head()["proof"], "a" * 2000)
        self.edit("x" * 500, **request.review)
        self.assertEqual(self.head()["proof"], "x" * 500)
        self.assertEqual(self.previous()["proof"], "a" * 2000)
        self.edit("x")
        self.assertFalse(draft_intent.large_reduction("a"*1999, "x"))
        self.assertFalse(draft_intent.large_reduction("a"*2000, "x"*501))

    def test_structural_only(self):
        self.edit("☂", parts=self.parts)
        before = self.snapshot()
        for item in ({"revision": 4, "changes": []}, {"α": None}, [{"!": 0}], {"nested": [False]}):
            raw = json.dumps(item)
            for value in (raw, " \n\ufeff" + raw, json.dumps(raw)):
                with self.subTest(value=value):
                    with self.assertRaises(SerializedEdit):
                        self.edit(value, check=True)
                    with self.assertRaises(SerializedEdit):
                        self.edit("☂", parts=[dict(decl="x", body=value)])
                    for name in ("claim.create", "definition.create"):
                        with self.assertRaises(SerializedEdit):
                            validate(name, dict(decl="x", signature="s", body=value))
        for text in ('{ α }', '{"incomplete":', 'α\n{"changes":[]}', '[1,2]', "keep revision changes"):
            validate("proof.edit", dict(proof=text))
        self.assertEqual(self.snapshot(), before)

    def test_no_length_or_ratio_exception(self):
        for old, new in [("a", "b"), ("a", self.long), (self.long, "x"), (self.long, self.long[::-1])]:
            with self.subTest(sizes=(len(old), len(new))):
                self.c.execute("DROP TABLE IF EXISTS drafts")
                self.edit(old, parts=self.parts)
                x = self.challenge(new, check=True)
                self.assertEqual(x.summary["before_bytes"], len(old.encode()))
                self.assertTrue(x.summary["main_changed"])
                self.assertNotIn(old if len(old) > 1 else "📍", str(x))
                self.assertEqual(self.head()["proof"], old)
                with self.assertRaises(RunError):
                    self.edit(new, **x.review, check=False)

    def test_first_write_local_noop_and_plain(self):
        self.assertEqual(self.edit("x", parts=self.parts)["revision"], 1)
        self.edit("x")
        self.assertNotIn("draft_bundle_archive", self.snapshot())
        self.t["modules"] = []
        self.c.execute("DELETE FROM drafts")
        self.edit("a")
        self.assertEqual(self.edit("b")["proof"], "b")
        with self.assertRaises(RunError):
            self.edit("   ")
        with self.assertRaises(RunError):
            self.edit("c", revision=2, base="B", confirm="bogus")

    def test_confirm_once_no_body_leak_or_replay(self):
        self.edit("AAA", parts=self.parts)
        proposal = dict(proof="CONFIDENTIAL-BODY", check=False)
        x = self.challenge(**proposal)
        self.assertNotIn(proposal["proof"], str(x))
        pending = x.review, proposal
        for wrong in (dict(x.review, proof="X"), dict(x.review, revision=True), {}, dict(x.review, base="x")):
            with self.assertRaises(RunError):
                draft_intent.confirm_once(pending, wrong)
        with self.assertRaises(RunError):
            draft_intent.confirm_once(None, x.review)
        confirmed = draft_intent.confirm_once(pending, x.review)
        self.assertEqual(self.edit(**confirmed)["proof"], proposal["proof"])
        with self.assertRaises(DraftChanged):
            self.edit(**confirmed)
        self.assertEqual(self.archive()[0]["proof"], "AAA")

    def test_missing_blank_and_replaced_aux(self):
        self.edit("text", parts=self.parts)
        for parts in ([], [dict(decl="x", body=" ")], [dict(decl="y", body="text")]):
            with self.assertRaisesRegex(RunError, "辅助正文"):
                self.edit("text", parts=parts)
        new = [dict(decl="x", body="Ω")]
        x = self.challenge("text", parts=new)
        self.assertEqual(x.summary["helpers_changed"], 1)
        self.assertFalse(x.summary["main_changed"])
        self.edit("text", parts=new, **x.review)
        self.assertEqual(self.archive()[0]["parts"], self.parts)
        self.assertEqual(self.head()["parts"], new)

    def test_stale_scope_actor_payload_and_prior_image(self):
        self.edit("x", parts=self.parts)
        token = self.challenge("y").review
        for args in (dict(proof="z"), dict(proof="y", parts=[dict(decl="x", body="Z")])):
            with self.assertRaises(RunError):
                self.edit(**args, **token)
        for obj, key, value in [(self.w.actor, "name", "other"), (self.w.db, "id", "new")]:
            with patch.object(obj, key, value), self.assertRaises(RunError):
                self.edit("y", **token)
        for field in ("workspace", "decl", "modules"):
            with patch.dict(self.t, {field: "other"}), self.assertRaises(RunError):
                self.edit("y", **token)
        with patch.object(self.env, "base", return_value="NEW"), self.assertRaises(DraftChanged):
            self.edit("y", **token)
        self.c.execute("UPDATE drafts SET proof='different'")
        with self.assertRaises(RunError):
            self.edit("y", **token)
        self.assertEqual(self.head()["proof"], "different")

    def test_assignment_or_commission_change(self):
        self.edit("x", parts=self.parts)
        token = self.challenge("y").review
        self.c.execute("UPDATE jobs SET state='delivered'")
        with self.assertRaisesRegex(RunError, "分工"):
            self.edit("y", **token)
        self.c.execute("UPDATE jobs SET state='assigned'")
        self.c.execute("UPDATE run SET config=?", (json.dumps(dict(revision=2)),))
        with self.assertRaisesRegex(RunError, "委托"):
            self.edit("y", **token)
        self.w._revision = 2
        with self.assertRaises(RunError):
            self.edit("y", **token)
        self.assertEqual(self.head()["revision"], 1)

    def test_winning_revision_blocks_stale_confirmation(self):
        self.edit("x", parts=self.parts)
        a = self.challenge("y").review
        b = self.challenge("z").review
        self.edit("z", **b)
        before = self.snapshot()
        with self.assertRaises(DraftChanged):
            self.edit("y", **a)
        self.assertEqual(before, self.snapshot())

    def test_history_short_long_short_no_rotation_or_loss(self):
        self.edit(self.long, parts=self.parts)
        for value in ("A", "B", self.long[::-1], "C"):
            self.edit(value, **self.challenge(value).review)
        items = self.archive()
        self.assertEqual([x["proof"] for x in items], [self.long, "A", "B", self.long[::-1]])
        for item in items:
            self.assertEqual(item["parts"], self.parts)
            self.assertEqual(item["preset"], self.t["modules"])
            self.assertEqual([item["author"], item["base"], item["commission"]], ["U", "B", 1])
            self.assertNotIn("diagnostics", item)
        self.assertEqual(self.previous()["revision"], 4)

    def test_dynamic_or_reuse_only(self):
        self.t["modules"] = []
        self.edit("p")
        for blocks in (dict(modules=[dict(decl="x")], reuse=[]), dict(modules=[], reuse=["a", "b"])):
            self.c.execute("UPDATE drafts SET blocks=?", (json.dumps(blocks),))
            self.edit("q", **self.challenge("q").review)
            item = self.archive()[-1]
            self.assertEqual((item["modules"], item["reuse"]), (blocks["modules"], blocks["reuse"]))
            self.c.execute("UPDATE drafts SET proof='p'")

    def test_upgrade_legacy_and_commission_isolation(self):
        self.edit(self.long, parts=self.parts)
        self.edit(self.long[::-1], **self.challenge(self.long[::-1]).review)
        self.c.execute("DROP TABLE draft_bundle_archive")
        self.edit("x", **self.challenge("x").review)
        self.assertEqual([x["revision"] for x in self.archive()], [1, 2])
        self.c.execute("DELETE FROM drafts")
        self.c.execute("UPDATE run SET config=?", (json.dumps(dict(revision=2)),))
        self.w._revision = 2
        self.edit(self.long, parts=self.parts)
        self.edit("x", **self.challenge("x").review)
        self.assertEqual([(x["commission"], x["revision"]) for x in self.archive()], [(1, 1), (1, 2), (2, 1)])

    def test_corrupt_slot_aborts(self):
        self.edit(self.long, parts=self.parts)
        self.edit(self.long[::-1], **self.challenge(self.long[::-1]).review)
        self.c.execute("UPDATE draft_previous_bundle SET source=source||' '")
        before = self.snapshot()
        with self.assertRaises(RunError):
            self.edit("a", **self.challenge("a").review)
        self.assertEqual(self.snapshot(), before)

    def test_transaction_failure_does_not_move_any_slot(self):
        self.edit(self.long, parts=self.parts)
        self.edit(self.long[::-1], **self.challenge(self.long[::-1]).review)
        token = self.challenge("a").review
        for table in ("drafts", "draft_previous_bundle", "draft_bundle_archive"):
            for when, mode in (("BEFORE", "IGNORE"), ("AFTER", "ABORT,'fail'")):
                self.c.execute(f"CREATE TRIGGER stop {when} INSERT ON {table} BEGIN SELECT RAISE({mode}); END")
                before = self.snapshot()
                with self.assertRaises((RunError, sqlite3.IntegrityError)):
                    self.edit("a", **token)
                self.assertEqual(self.snapshot(), before)
                self.c.execute("DROP TRIGGER stop")

    def test_changes_cannot_disguise_full_replacement(self):
        draft = dict(revision=3, task="T", base="B", author="U", text="T", proof=self.long, parts=self.parts)
        self.assertEqual(model_view.apply_changes(draft, 3, [dict(old="乙", new="δ")]), self.long.replace("乙", "δ"))
        for pieces in ([self.long], self.long.split("乙")[:1] + ["乙" + self.long.split("乙")[1]]):
            with self.assertRaisesRegex(RunError, "整份"):
                model_view.apply_changes(draft, 3, [dict(old=old, new="δ") for old in pieces])

    def test_helper_only_upgrade_before_next_long_slot_rotation(self):
        self.edit(self.long, parts=self.parts)
        self.edit("short", **self.challenge("short").review)
        self.c.execute("DROP TABLE draft_bundle_archive")
        self.edit("tiny", **self.challenge("tiny").review)
        self.assertEqual([x["proof"] for x in self.archive()], [self.long, "short"])
        self.assertEqual(self.previous()["proof"], self.long)
        self.edit("tiny")
        self.assertEqual(len(self.archive()), 2)

    def test_last_dynamic_module_removed_without_losing_old_registry(self):
        self.t["modules"] = []
        self.edit("A")
        old = dict(modules=[dict(decl="x")], reuse=["z"])
        self.c.execute("UPDATE drafts SET parts=?,blocks=?", (json.dumps(self.parts), json.dumps(old)))
        self.w._can_extend = lambda *a: True
        self.w._edit_block = Session._edit_block.__get__(self.w)
        self.w._draft(self.env, "leanblock.reset", "T", "W", {}, None)
        prior, = self.archive()
        self.assertEqual([prior[k] for k in ("proof","parts","modules","reuse")],
                         ["A", self.parts, old["modules"], old["reuse"]])
        self.assertFalse(self.head()["parts"])

    def test_archive_collision_fails_closed(self):
        self.edit("a", parts=self.parts)
        self.edit("b", **self.challenge("b").review)
        self.c.execute("UPDATE draft_bundle_archive SET revision=2")
        before = self.snapshot()
        with self.assertRaisesRegex(RunError, "冲突"):
            self.edit("c", **self.challenge("c").review)
        self.assertEqual(before, self.snapshot())

    def test_initial_archive_creation_interrupted_rolls_back_ddl(self):
        self.edit("a", parts=self.parts)
        x = self.challenge("b")
        @contextmanager
        def interrupt(write=False):
            with self.c:
                if write:
                    self.c.execute("BEGIN IMMEDIATE")
                yield self.c
                if write:
                    self.assertEqual(self.c.execute("SELECT proof FROM drafts").fetchone()[0], "b")
                    raise InterruptedError
        before = self.snapshot()
        with patch.object(self.w.db, "connect", interrupt), self.assertRaises(InterruptedError):
            self.edit("b", **x.review)
        self.assertEqual(before, self.snapshot())

    def test_stale_prior_input_requires_full_parts_and_current_base(self):
        self.edit("a", parts=self.parts)
        self.env.base = lambda *a: "NEW"
        with self.assertRaises(DraftChanged):
            self.edit("b")
        x = self.challenge("b", parts=self.parts)
        self.assertEqual(x.review["base"], "NEW")
        self.c.execute("UPDATE drafts SET diagnostics='{}'")
        result = self.edit("b", parts=self.parts, **x.review)
        self.assertEqual(result["base"], "NEW")
        self.assertEqual(self.archive()[0]["base"], "B")
        self.assertIsNone(self.head()["diagnostics"])

    def test_foreign_scope_and_job_confirmation_fails(self):
        self.edit("before", parts=self.parts)
        token = self.challenge("after").review
        self.c.execute("UPDATE jobs SET id=2")
        with patch.object(self.w.actor, 'job_id', 2), self.assertRaises(RunError):
            self.edit("after", **token)
        self.assertEqual(self.head()["proof"], "before")

    def test_cli_round_trip_keeps_confirmation_explicit(self):
        from tenon_runtime.cli import parser
        from tenon_runtime.tool_cli import _params

        self.edit("A", parts=self.parts)
        token = self.challenge("B").review
        params = _params(parser().parse_args([
            "proof", "edit", "--proof", "B", "--confirm", token["confirm"],
            "--revision", str(token["revision"]), "--base", token["base"],
        ]))
        self.assertEqual(params, dict(proof="B", **token))
        self.assertEqual(self.edit(**params)["revision"], 2)
        with self.assertRaises(RunError):
            validate("proof.edit", dict(proof="a", confirm=token["confirm"]))

    def test_protocol_full_compact_and_continuation(self):
        self.edit("AAA", parts=self.parts)
        x = self.challenge("NEW-TEXT")
        value = bounded_result("edit_bundle", dict(saved=False, review=x.review, **x.summary))
        ctx = dict(task=dict(id="T"), target=self.t)
        tools = [TOOLS["proof.edit"].public()]
        confirm = dict(kind="proof.edit", **x.review)
        for continuation in (False, True):
            for native in (False, True):
                for allowed, active in ((tools, True), ([], True), (tools, False)):
                    request = proof_request(ctx, dict(instruction=""), "", "", tools=allowed, result=value,
                                            continuation=continuation, native=native, replacing=active)
                    reads = flash.ProofReads()
                    reads.count = reads.limit
                    for text, shape in (request, reads.prepare(request)):
                        visible = bool(allowed and active)
                        self.assertEqual(visible, _matches(confirm, shape["properties"]["proof"]))
                        self.assertNotIn("NEW-TEXT", text)
                        if visible:
                            self.assertIn("confirm:string", flash.instructions(shape))
                            self.assertIn(x.review["confirm"], text)
                            self.assertFalse(_matches(dict(confirm, proof="z"), shape["properties"]["proof"]))

    def test_exact_miss_never_returns_an_earlier_body(self):
        self.edit(self.long, parts=self.parts)
        self.edit("short", **self.challenge("short").review)
        self.edit("next", **self.challenge("next").review)
        self.c.execute("DELETE FROM draft_bundle_archive WHERE revision=2")
        before = self.snapshot()
        args = self.c, "R", 1, "T", "W", "ID"
        old = draft_history.previous(*args)
        self.assertEqual((old["history"], old["previous"]["revision"], old["immediate"]), ("bundle", 1, False))
        missing = draft_history.previous(*args, revision=2)
        self.assertEqual((missing["requested_revision"], missing["current_revision"]), (2, 3))
        self.assertEqual((missing["history"], missing["previous"], missing["immediate"]),
                         ("not_archived", None, False))
        self.assertNotIn("source_hash", missing)
        self.assertEqual(self.snapshot(), before)

    def test_unreadable_history_blocks_replacement_even_with_valid_checksum(self):
        self.edit(self.long, parts=self.parts)
        self.edit(self.long[::-1], **self.challenge(self.long[::-1]).review)
        self.c.execute("DROP TABLE draft_bundle_archive")
        raw = json.loads(self.c.execute("SELECT source FROM draft_previous_bundle").fetchone()[0])
        raw.pop("parts")
        partial = json.dumps(raw)
        self.c.execute("UPDATE draft_previous_bundle SET source=?,source_hash=?",
                       (partial, draft_history.digest(partial)))
        review = self.challenge("short").review
        before = self.snapshot()
        with self.assertRaises(RunError):
            self.edit("short", **review)
        self.assertEqual(self.snapshot(), before)


if __name__ == "__main__":
    unittest.main()
