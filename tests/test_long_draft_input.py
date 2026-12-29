"""Offline long-body edits. No subprocess, Lean, model or external project."""
import json
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime import RunError, model_view
from tenon_runtime.codex import _matches
from tenon_runtime.flash import ProofReads, instructions
from tenon_runtime.lean import LeanTools
from tenon_runtime.protocol import bounded_result, proof_request
from tenon_runtime.runtime import Supervisor
from tenon_runtime.session import Session
from tenon_runtime.tools import TOOLS

from . import test_runtime_conditional as conditional


class LongDraftTests(unittest.TestCase):
    def setUp(self):
        conditional.ConditionalRuntimeTests.setUp(self)
        # Start with a single goal, then open a premise without changing the body.
        plan = self.project.load_plan()
        del plan.data["goals"]["child"]
        plan.data["goals"]["problem"] = dict(kind="leaf", statement="parent")
        Plan(plan.path, plan.data).save()
        self.assertEqual(self.project.premises("problem"), [])
        (self.job,) = self.db.assign(
            [dict(goal="problem", workspace="main", agent="prover:problem", instruction="edit")]
        )
        self.sup = Supervisor(self.db)
        self.sup.project = self.project
        sampler = patch.object(self.sup.queue, "sample_lean")
        sampler.start()
        self.addCleanup(sampler.stop)
        self.body = "-- " + ("x汉" * 25000) + "\n-- chosen\n  skip"
        with self.writer() as w, patch.object(LeanTools, "check", return_value=dict(ok=False, diagnostics=[])):
            self.first = w.call("proof.edit", proof=self.body, revision=0, check=True)
            self.assertTrue(w._saved("problem")["diagnostics"])
        self.project.split("problem", "use the child", [dict(id="child", kind="leaf", statement="child")])
        self.assertEqual(self.project.premises("problem"), ["child"])
        with self.writer() as w:
            self.current = w.call("proof.read")
        self.assertTrue(self.current["stale"])
        self.assertNotEqual(self.first["base"], self.current["base"])

    def writer(self):
        return self.sup._session(self.job["agent"], self.job)

    def change_input(self):
        plan = self.project.load_plan()
        plan.data["goals"]["child"]["statement"] += " updated"
        Plan(plan.path, plan.data).save()

    def keep(self, draft):
        return dict(kind="proof.edit", keep="body", revision=draft["revision"], base=draft["base"])

    def request(self, draft, *names, continuation=False):
        return proof_request(
            dict(task=dict(id="problem", premises=["child"]), target={}, draft=draft),
            self.job, "", "", tools=[TOOLS[n].public() for n in names],
            continuation=continuation, native=True, draft=draft,
        )

    def test_stale_snapshot_has_an_explicit_pinned_resave_not_a_partial_edit(self):
        draft = self.current
        item = self.keep(draft)

        def accepts(request, value):
            return _matches(value, request[1]["properties"]["proof"])

        for cont in (False, True):
            request = self.request(draft, "proof.edit", "proof.read", continuation=cont)
            self.assertTrue(accepts(request, item))
            self.assertIn('keep:"body"', instructions(request[1]))
            self.assertIn('offset:integer', instructions(request[1]))
            self.assertFalse(accepts(request, dict(item, proof="replacement")))
            self.assertFalse(accepts(request, dict(kind="proof.edit", revision=1, changes=[])))
            reads = ProofReads()
            reads.count = reads.limit
            self.assertTrue(accepts(reads.prepare(request), item))
        self.assertFalse(accepts(self.request(draft, "proof.read"), item))
        for args in [(0, draft["base"], "body"), (1, "old", "body"), (1, draft["base"], "all")]:
            with self.assertRaises(RunError):
                model_view.keep_body(draft, *args)
        for fields in (
            dict(task="other"), dict(stale=False), dict(proof="short"), dict(parts=[{}]), dict(modules=[{}]),
            dict(deferred={"revision": 1}), dict(reuse=["A"]), dict(unavailable_reuse=["A"]),
        ):
            self.assertFalse(accepts(self.request(dict(draft, **fields), "proof.edit"), item))

    def test_read_pages_are_exact_and_pinned(self):
        draft = self.current
        self.assertTrue(bounded_result("proof.read", draft)["truncated"])
        request = self.request(draft, "proof.read")
        action = dict(kind="proof.read", offset=0, revision=1, base=draft["base"])
        self.assertTrue(_matches(action, request[1]["properties"]["proof"]))
        restored, offset = [], 0
        while offset is not None:
            page = model_view.body_page(draft, 1, draft["base"], offset)
            self.assertFalse(bounded_result("proof.read", page)["truncated"])
            restored.append(page["body"])
            offset = page["next_offset"]
        self.assertEqual("".join(restored), self.body)
        escaped = dict(draft, proof=chr(1) * 50000)
        page = model_view.body_page(escaped, 1, draft["base"], 0)
        self.assertFalse(bounded_result("proof.read", page)["truncated"])
        self.assertEqual(page["body"], escaped["proof"][:page["next_offset"]])
        for revision, base, offset in [(0, draft["base"], 0), (1, "wrong", 1), (1, draft["base"], -1)]:
            with self.assertRaises(RunError):
                model_view.body_page(draft, revision, base, offset)

    def test_worker_reads_tail_without_resaving_or_returning_a_truncated_preview(self):
        draft = self.current
        start = len(self.body) - 24
        read = dict(kind="proof.read", offset=start, revision=1, base=draft["base"])
        actions = [read, ""]

        def turn(agent, goal, request, **kwargs):
            value = actions.pop(0)
            self.assertTrue(_matches(value, request[1]["properties"]["proof"]))
            if not value:
                self.assertIn('"body":' + json.dumps(self.body[start:], ensure_ascii=False), request[0])
                self.assertIn('"next_offset":null', request[0])
                self.assertIn('"truncated":false', request[0])
                self.assertNotIn(self.body[:500], request[0])
            return dict(proof=value, message="ok")

        with self.writer() as w:
            before = w._saved("problem")

        with patch.object(self.sup.agents, "turn", side_effect=turn), patch.object(LeanTools, "check") as check:
            self.sup._propose(self.job)
            check.assert_not_called()
        self.assertFalse(actions)
        with self.db.connect() as conn:
            self.assertEqual(before, Session.read_draft(conn, "problem"))

    def test_stale_revision_cannot_overwrite_competing_save(self):
        item = self.keep(self.current)
        actions = [item, ""]

        def turn(agent, goal, request, **kwargs):
            value = actions.pop(0)
            if value:
                self.assertTrue(_matches(value, request[1]["properties"]["proof"]))
                with self.writer() as w:
                    from .test_draft_bundle_history import confirmed
                    confirmed(w, proof="skip", revision=1, base=item["base"])
                    self.winner = w._saved("problem")
            return dict(proof=value, message="done")

        with patch.object(self.sup.agents, "turn", side_effect=turn), patch.object(LeanTools, "check") as check:
            self.sup._propose(self.job)
            check.assert_not_called()
        with self.db.connect() as conn:
            self.assertEqual(self.winner, Session.read_draft(conn, "problem"))
        conflicts = [e["data"] for e in self.db.events() if e["data"].get("error_type") == "DraftChanged"]
        self.assertEqual([e["draft_changed"] for e in conflicts], [["revision"]])

    def test_structured_keep_is_not_json_body(self):
        with self.writer() as w:
            before = w._saved("problem")
            with self.assertRaises(RunError):
                w.call("proof.edit", proof=json.dumps(self.keep(self.current)), revision=1)
            self.assertEqual(before, w._saved("problem"))
        last = [e["data"] for e in self.db.events() if e["kind"] == "tool_call"][-1]
        self.assertEqual(last["error_type"], "SerializedEdit")
        self.assertEqual(last["edit_stage"], "validation")
        self.assertNotIn("execute_ms", last)
        self.assertNotIn("auth_ms", last)
        self.assertNotIn(self.body, json.dumps(last))
        with self.writer() as w:
            with self.assertRaises(RunError):
                w.call("proof.edit", proof=json.dumps(dict(revision=1, changes=[])), revision=1)
            with self.assertRaises(RunError):
                w.call("proof.edit", proof="x" * 200001, revision=1)
            self.assertEqual(before, w._saved("problem"))
        patch_data, invalid = [e["data"] for e in self.db.events() if e["kind"] == "tool_call"][-2:]
        self.assertEqual((patch_data["edit_stage"], patch_data["error_type"]), ("validation", "SerializedEdit"))
        self.assertEqual((invalid["edit_stage"], invalid["error_type"]), ("validation", "RunError"))

    def test_conditional_worker_resaves_then_edits_against_new_revision(self):
        item = self.keep(self.current)
        local = dict(kind="proof.edit", revision=2, changes=[dict(old="-- chosen", new="-- changed")])
        actions = [item, local, ""]

        def turn(agent, goal, request, **kwargs):
            value = actions.pop(0)
            self.assertTrue(_matches(value, request[1]["properties"]["proof"]))
            with self.writer() as w:
                if value == local:
                    saved = w._saved("problem")
                    self.assertEqual((saved["proof"], saved["revision"]), (self.body, 2))
                    self.assertFalse(saved["diagnostics"])
            return dict(proof=value, message="ok")

        with patch.object(self.sup.agents, "turn", side_effect=turn), patch.object(
            LeanTools, "check", return_value=dict(ok=False, diagnostics=[])
        ) as check:
            self.sup._propose(self.job)
            check.assert_called_once()
        with self.db.connect() as conn:
            r = conn.execute("SELECT * FROM drafts WHERE task='problem'").fetchone()
        self.assertEqual((r["revision"], r["proof"]), (3, self.body.replace("-- chosen", "-- changed")))
        self.assertEqual(r["base"], self.current["base"])
        self.assertFalse(self.project.load_plan().items["problem"].get("proof"))

    def test_conditional_change_during_local_check_never_reuses_success(self):
        actions = [
            self.keep(self.current),
            dict(kind="proof.edit", revision=2, changes=[dict(old="-- chosen", new="-- changed")]),
            "",
        ]

        def turn(agent, goal, request, **kwargs):
            value = actions.pop(0)
            self.assertTrue(_matches(value, request[1]["properties"]["proof"]))
            return dict(proof=value, message="ok")

        def race(*args, **kwargs):
            self.change_input()
            return dict(ok=True, diagnostics=[])

        with patch.object(self.sup.agents, "turn", side_effect=turn), patch.object(
            LeanTools, "check", side_effect=race
        ) as check:
            self.sup._propose(self.job)
            check.assert_called_once()
        self.assertFalse(actions)
        with self.db.connect() as conn:
            saved = Session.read_draft(conn, "problem")
        self.assertEqual(saved["revision"], 3)
        self.assertEqual(saved["proof"], self.body.replace("-- chosen", "-- changed"))
        self.assertFalse(saved["diagnostics"])
        self.assertNotEqual(saved["base"], self.project.base("problem"))
        self.assertFalse(self.project.load_plan().items["problem"].get("proof"))
        conflicts = [e["data"] for e in self.db.events() if e["data"].get("error_type") == "DraftChanged"]
        self.assertEqual([e["draft_changed"] for e in conflicts], [["base"]])

    def test_changed_again_during_keep_fails_without_replay(self):
        item = self.keep(self.current)

        def turn(agent, goal, request, **kwargs):
            if not getattr(self, "attempted", False):
                self.attempted = True
                self.assertTrue(_matches(item, request[1]["properties"]["proof"]))
                self.change_input()
                return dict(proof=item, message="ok")
            self.assertFalse(getattr(self, "stopped", False))
            self.stopped = True
            return dict(proof="", message="done")
        with self.writer() as w:
            before = w._saved("problem")

        with patch.object(self.sup.agents, "turn", side_effect=turn) as turns, patch.object(LeanTools, "check") as check:
            self.sup._propose(self.job)
            check.assert_not_called()
            self.assertEqual(turns.call_count, 2)
        with self.db.connect() as conn:
            self.assertEqual(before, Session.read_draft(conn, "problem"))
        conflicts = [e["data"] for e in self.db.events() if e["data"].get("error_type") == "DraftChanged"]
        self.assertEqual([e["draft_changed"] for e in conflicts], [["base"]])
