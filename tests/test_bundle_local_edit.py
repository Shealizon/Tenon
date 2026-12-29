"""Real edit protocol on synthetic bundles. The checker and responses are offline doubles."""

import json
import unittest
from unittest.mock import patch

from tenon_runtime import RunError, model_view
from tenon_runtime.codex import _matches
from tenon_runtime.lean import LeanTools
from tenon_runtime.protocol import proof_request
from . import test_runtime_parallel as fixture

BODY = "-- " + ("ab中文" * 14000) + "\n-- unique anchor\nexact Main.aux"


class BundleEdits(unittest.TestCase):
    def setUp(self):
        fixture.ParallelTests.setUp(self)
        self.project.declare("lhs", fixture.claim("lhs"))
        (job,) = self.db.assign([self.jobs[0]])
        with self.supervisor._session(job["agent"], job) as original:
            original.call("claim.create", decl="Main.aux", signature=": True", body="exact True.intro")
            self.first = original.call("proof.edit", proof=BODY)
        self.db.job(job, "rejected", "handoff")
        (self.job,) = self.db.assign([dict(self.jobs[0], agent="worker-2")])
        self.w = self.supervisor._session(self.job["agent"], self.job)
        self.addCleanup(self.w.close)
        self.draft = self.w.call("proof.read")
        self.head = self.w._saved("lhs")
        self.args = dict(
            revision=self.first["revision"], changes=[dict(old="-- unique anchor", new="-- adjusted")]
        )
        sampler = patch.object(self.supervisor.queue, "sample_lean")
        sampler.start()
        self.addCleanup(sampler.stop)

    def test_failing_bundle_can_be_edited_and_new_failure_is_not_accepted(self):
        reads = dict(
            kind="proof.read", revision=self.first["revision"], base=self.first["base"], offset=len(BODY) - 40
        )
        actions = [reads, dict(kind="proof.edit", **self.args), ""]

        def turn(agent, goal, request, **kwargs):
            action = actions.pop(0)
            self.assertTrue(_matches(action, request[1]["properties"]["proof"]))
            if action and action.get("changes"):
                self.assertIn("-- unique anchor", request[0])
            return dict(proof=action, message="fixture")

        with (
            patch.object(self.supervisor.agents, "turn", side_effect=turn),
            patch.object(LeanTools, "check", return_value=dict(ok=False, diagnostics=[])) as check,
            patch.object(self.project, "submit") as submit,
        ):
            self.supervisor._propose(self.job)
            check.assert_called_once()
            submit.assert_not_called()
        self.assertFalse(actions)
        head = self.w._saved("lhs")
        self.assertEqual(head["revision"], self.head["revision"] + 1)
        self.assertEqual(head["proof"], BODY.replace("-- unique anchor", "-- adjusted"))
        self.assertEqual(head["author"], self.job["agent"])
        self.assertFalse(json.loads(head["diagnostics"])["ok"])
        for k in ("parts", "modules", "reuse", "base"):
            self.assertEqual(head[k], self.head[k])
        self.assertFalse(self.project.load_plan().goals["lhs"].get("proof"))
        rows = self.db.rows("SELECT source FROM draft_handoff_history")
        self.assertEqual(len(rows), 1)
        self.assertEqual(json.loads(rows[0]["source"])["author"], self.head["author"])
        self.assertEqual(json.loads(rows[0]["source"])["proof"], BODY)
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='draft_edited'")), 1)

    def test_exact_handoff_stays_closed_and_bad_edits_never_save(self):
        with self.assertRaisesRegex(RunError, "超出回读上限"):
            self.w._read_bundle()
        with self.assertRaises(RunError):
            self.w._keep_bundle({})
        with patch.object(LeanTools, "check") as check:
            for fields in (
                dict(stale=True),
                dict(deferred={"x": 1}),
                dict(unavailable_reuse=["lost"]),
                dict(parts=[]),
                dict(parts=[{"decl": "Main.aux", "body": False}]),
                dict(modules=[None]),
                dict(reuse=["other"]),
                dict(author="different"),
                dict(proof="X" + BODY),
                dict(base="wrong"),
                dict(task="rhs"),
            ):
                with self.assertRaises(RunError):
                    self.w._edit_changes(dict(self.draft, **fields), **self.args)
            for old, new in [("missing", "x"), ("ab", "x"), (BODY, BODY), (BODY, " "), (BODY, BODY + " ")]:
                with self.assertRaises(RunError):
                    self.w._edit_changes(self.draft, self.first["revision"], [dict(old=old, new=new)])
            check.assert_not_called()
        self.assertEqual(self.w._saved("lhs"), self.head)

    def test_wrong_actor_or_changed_source_never_attaches(self):
        call = self.w._save_draft

        def interrupt(*args, **kwargs):
            self.db.job(self.job, "rejected")
            return call(*args, **kwargs)

        with patch.object(self.w, "_save_draft", side_effect=interrupt), self.assertRaises(RunError):
            self.w._edit_changes(self.draft, **self.args)
        self.assertEqual(self.w._saved("lhs"), self.head)

    def test_changed_aux_rejects_old_edit(self):
        self.w.call("claim.create", decl="Main.aux", signature=": True", body="trivial")
        with self.assertRaises(RunError):
            self.w._edit_changes(self.draft, **self.args)
        self.assertEqual(self.w._saved("lhs")["proof"], BODY)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='draft_edited'"))

    def test_archive_failure_is_atomic(self):
        with self.db.connect(write=True) as db:
            db.execute("""CREATE TRIGGER bad BEFORE INSERT ON events WHEN new.kind='draft_edited'
                       BEGIN SELECT RAISE(IGNORE); END""")
        with self.assertRaises(RunError):
            self.w._edit_changes(self.draft, **self.args)
        self.assertEqual(self.w._saved("lhs"), self.head)
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_handoff_history'"))

    def test_permissions_shape_and_atomic_replacement(self):
        def permitted(names, **task):
            tools = [x for x in self.w.tools() if x["name"] in names]
            _, schema = proof_request(
                dict(task=task, target={}), self.job, "", "", tools=tools, native=True, draft=self.draft
            )
            return _matches(dict(kind="proof.edit", **self.args), schema["properties"]["proof"])

        full = ("proof.edit", "proof.read")
        self.assertTrue(permitted(full, id="lhs"))
        self.assertFalse(permitted(full, id="rhs"))
        self.assertFalse(permitted(full, id="lhs", premises=["rhs"]))
        for name in full:
            self.assertFalse(permitted((name,), id="lhs"))
        self.assertEqual(
            model_view.apply_changes(self.draft, **self.args), BODY.replace("-- unique anchor", "-- adjusted")
        )
