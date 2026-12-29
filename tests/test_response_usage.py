"""Native event schema with only in-memory synthetic records."""

from contextvars import Context
import json
import sqlite3
import unittest
from unittest.mock import patch

from tenon_runtime.response_usage import response_usage
from tenon_runtime.state import model_attempt, model_receipt, record, task_scope


class ResponseAccounting(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data)")
        self.a = "prover:a"

    def emit(self, kind, rid=None, agent=None, **fields):
        if rid:
            fields["model_request_id"] = rid
        record(self.db, kind, agent or self.a, **fields)

    def usage(self, rid, n, *, thread="one", turn="t", agent=None):
        self.emit(
            "token_usage",
            rid,
            agent,
            thread_id=thread,
            turn_id=turn,
            total=n * 10,
            input_tokens=n * 8,
            cached_input_tokens=n * 3,
            output_tokens=n * 2,
        )

    def test_action_receipts_and_retry(self):
        with task_scope("prove:a"):
            for attempt in [0, 1]:
                with model_attempt("r", self.a, "a", attempt=attempt, trigger="retry" if attempt else None):
                    self.emit("model_request", task="a", prompt="SECRET")
                    self.emit("turn_started", thread_id="one", turn_id=str(attempt))
                    self.usage(None, attempt + 1, turn=str(attempt))
                    self.emit("model_result", success=bool(attempt))
                    self.assertFalse(model_receipt("r", self.a))
                    if not attempt:
                        self.emit("model_retry")
                tags = model_receipt("r", self.a)
                self.assertEqual(bool(tags), bool(attempt))
            self.assertFalse(model_receipt("other", self.a) or model_receipt("r", "other"))
            self.assertFalse(Context().run(model_receipt, "r", self.a))
            with task_scope("prove:other"):
                self.assertFalse(model_receipt("r", self.a))
            self.emit(
                "tool_call",
                origin="model",
                tool="proof.edit",
                call_id="c",
                revision=5,
                input_revision=4,
                outcome="success",
                ok=False,
                body="SECRET",
                **tags,
            )
            self.emit("tool_call", origin="automatic", tool="proof.submit", call_id="z", **tags)
        self.assertFalse(model_receipt("r", self.a))
        result = response_usage(self.db)
        self.assertNotIn("SECRET", json.dumps(result))
        self.assertTrue(result["accounted"])
        first, second = result["requests"]
        self.assertEqual(first["next_request"], second["event"])
        self.assertEqual(second["previous_request"], first["event"])
        self.assertEqual(second["trigger"], "retry")
        self.assertEqual(second["usage"]["uncached_input"], 5)
        self.assertEqual(second["receipts"][0]["action"], "draft_changed")
        self.assertFalse(second["receipts"][0]["ok"])
        self.assertEqual(result["by_task"]["a"]["tools"], 1)
        self.assertEqual(result["usage"]["total"], 20)

    def test_parallel_interleaving_and_cumulative_samples(self):
        for k in ["x", "y"]:
            self.emit("model_request", k, k, task=k)
            self.emit("turn_started", k, k, thread_id=k, turn_id="t")
        self.usage("y", 1, thread="y", agent="y")
        self.usage("x", 2, thread="x", agent="x")
        self.usage("x", 2, thread="x", agent="x")
        self.usage("y", 2, thread="y", agent="y")
        self.emit("model_result", "y", "y", success=True)
        self.emit("model_result", "x", "x", success=True)
        for k in ["y", "x"]:
            self.emit("tool_call", k, k, origin="model", tool="proof.read", call_id=k, outcome="success")
        result = response_usage(self.db)
        self.assertEqual(result["linked_tokens"], 40)
        self.assertFalse(result["unmatched"])
        self.assertEqual(result["counts"]["duplicate_meter"], 1)
        for row in result["requests"]:
            self.assertEqual(row["usage"]["total"], 20)
            self.assertEqual(row["receipts"][0]["call"], row["agent"])

    def test_unknown_duplicate_and_missing_links(self):
        self.emit("model_request", task="a")
        self.emit("turn_started", thread_id="one", turn_id="t")
        self.usage(None, 3)
        self.emit("model_result", success=True)
        self.emit("tool_call", tool="proof.read", call_id="old", origin="model")
        self.emit("model_request", "b", task="a")
        self.emit("turn_started", "b", thread_id="two", turn_id="x")
        self.emit("model_result", "b", success=True)
        self.emit("tool_started", "b", origin="model", tool="lean.check", call_id="none")
        self.emit("tool_call", "b", "someone", origin="model", tool="proof.edit", call_id="other")
        self.usage("b", 2, thread="two", turn="y")
        for _ in range(2):
            self.emit("model_request", "duplicate", task="b")
        self.emit("turn_started", "duplicate", thread_id="other", turn_id="c")
        self.usage("duplicate", 4, thread="other", turn="c")
        result = response_usage(self.db)
        self.assertTrue(result["accounted"])
        self.assertEqual(result["counts"]["unlinked_tokens"], 90)
        self.assertFalse(result["linked_tokens"])
        legacy, missing, *ambiguous = result["requests"]
        self.assertIn("legacy_no_request_id", legacy["flags"])
        self.assertIn("missing_tool_receipt", missing["flags"])
        self.assertTrue(all("duplicate_request" in x["flags"] for x in ambiguous))
        self.assertFalse(any(e["receipts"] for e in result["requests"]))

    def test_incomplete_or_decreasing_meter_is_not_cost_saving(self):
        self.emit("model_request", "a", task="x")
        self.emit("turn_started", "a", thread_id="one", turn_id="t")
        self.emit("token_usage", "a", thread_id="one", turn_id="t", total=100, charged_tokens=100)
        self.usage("a", 1)
        result = response_usage(self.db)
        self.assertFalse(result["accounted"])
        self.assertEqual(result["counts"]["invalid_meter"], 1)
        self.assertIn("incomplete_counters", result["requests"][0]["flags"])
        self.assertNotIn("cached_input_tokens", result["usage"])

    def test_review_switch_is_read_only(self):
        from tenon_runtime import cli
        from contextlib import nullcontext
        from types import SimpleNamespace as NS

        opts = cli.parser().parse_args(["review", "--responses", "--json"])
        opts.home = opts.run = None
        from unittest.mock import Mock

        db = NS(connect=Mock(return_value=nullcontext(self.db)))
        self.db.execute("PRAGMA query_only = ON")
        with patch.object(cli.Journal, "select", return_value=db) as select, patch("builtins.print") as out:
            self.assertEqual(cli.command(opts), 0)
        self.assertEqual(select.call_args.kwargs, {"recover": False})
        db.connect.assert_called_once_with(read_only=True)
        self.assertEqual(json.loads(out.call_args.args[0])["requests"], [])

    def test_rpc_and_session_trace_from_production_entry_points(self):
        from contextlib import nullcontext
        from threading import Condition
        from types import SimpleNamespace as NS
        from tenon_runtime.runtime import Agents
        from tenon_runtime.session import Session

        def begin(agent, task, **kwargs):
            self.emit("model_request", agent=agent, task=task)
            return "lease"

        db = NS(
            id="dry",
            info=lambda: dict(config=dict(revision=12)),
            begin_turn=begin,
            event=lambda kind, agent, **kw: record(self.db, kind, agent, **kw),
        )
        sender = Agents.__new__(Agents)
        sender.db = db
        sender._slot = lambda *a, **kw: nullcontext((1, None, None))
        sender.pruned = set()
        sender.issued = set()
        sender.condition = Condition()
        actor = NS(name=self.a, kind="llm", role="prover", job_id=None)
        workspace = NS(
            load_plan=lambda: object(), operation=lambda **kw: nullcontext({}), premises=lambda *a: []
        )
        session = Session(NS(journal=db), actor, task="a", workspace="w", project=workspace)
        session._authorize = lambda *a, **kw: "w"
        session._check_assignment = lambda *a: None
        session._saved = lambda task: dict(revision=6, diagnostics=None)

        def call(model_tool):
            with sender._admit(self.a, "a", ("SECRET", {}), "prover", False, "a", 1, proving=True) as lease:
                self.assertEqual(lease, "lease")
                turn = str(model_tool)
                db.event("turn_started", self.a, thread_id="one", turn_id=turn)
                self.usage(None, model_tool, turn=turn)
                db.event("model_result", self.a, success=True)

        with task_scope("prove:a"):
            call(1)
            # Real draft read, no source, no journal and no Lean subprocess.
            session._execute = lambda p, t, k, w, requested, args, plan: session._draft(
                p, t, k, w, args, plan
            )
            session._model_call("lean.diagnostics")
            call(2)

            def edit(*args):
                session._lean_timing["input_revision"] = 6
                return dict(revision=7)

            session._execute = edit
            session._model_call("proof.edit", revision=6, proof="SECRET")
            session.call("proof.edit", revision=6, proof="SECRET")
        result = response_usage(self.db)
        self.assertNotIn("SECRET", json.dumps(result))
        first, second = result["requests"]
        self.assertTrue(result["complete"], result["unmatched"])
        self.assertEqual(first["next_trigger"], "continued")
        self.assertEqual(second["previous_actions"], ["tool_returned"])
        self.assertEqual(len(second["receipts"]), 1)
        self.assertEqual(second["receipts"][0]["requested_revision"], 6)
        self.assertEqual(second["receipts"][0]["revision"], 7)
        (version,) = result["by_revision"]
        self.assertEqual((version["commission_revision"], version["input_revision"]), (12, 6))
        self.assertEqual(version["draft_changes"], 1)
        self.assertEqual(version["total"], 20)

    def test_no_receipt_after_interrupted_scope_or_forged_run(self):
        with task_scope("prove:a"):
            with model_attempt("one", self.a, "a"):
                self.emit("model_result", success=True)
            self.assertTrue(model_receipt("one", self.a))
            with model_attempt("one", self.a, "a"):
                self.emit("model_result", run_id="two", success=True)
            self.assertFalse(model_receipt("one", self.a))
        self.assertNotIn(
            "model_request_id",
            json.loads(self.db.execute("SELECT data FROM events ORDER BY id DESC LIMIT 1").fetchone()[0]),
        )

    def test_duplicate_result_or_call_taints_earlier_receipt(self):
        for mistake in ["failed", "twice", "duplicate", "start"]:
            rid = mistake
            self.emit("model_request", rid, task="t")
            self.emit("turn_started", rid, thread_id=rid, turn_id="t")
            self.usage(rid, 1, thread=rid)
            self.emit("model_result", rid, success=True)
            call = dict(
                tool="proof.edit",
                origin="model",
                input_revision=6,
                revision=7,
                outcome="success",
                call_id=rid,
            )
            self.emit("tool_call", rid, **call)
            if mistake == "twice":
                self.emit("model_result", rid, success=False)
            elif mistake == "failed":
                self.emit("turn_failed", rid)
            elif mistake == "duplicate":
                self.emit("tool_call", rid, **call)
            elif mistake == "start":
                self.emit("tool_started", rid, **call)
        result = response_usage(self.db)
        self.assertTrue(all(not r["receipts"] for r in result["requests"]))
        self.assertFalse(result["complete"])
        self.assertEqual(result["linked_tokens"], 40)

    def test_multiple_revisions_and_partial_sample_not_allocated_twice(self):
        self.emit("model_request", "a", task="k")
        self.emit("turn_started", "a", thread_id="one", turn_id="t")
        self.emit(
            "token_usage",
            "a",
            thread_id="one",
            turn_id="t",
            total=140,
            last=11,
            input_tokens=110,
            cached_input_tokens=90,
            output_tokens=30,
        )
        self.emit("model_result", "a", success=True)
        for x in [1, 2]:
            self.emit(
                "tool_call",
                "a",
                origin="model",
                tool="proof.edit",
                call_id=str(x),
                input_revision=x,
                revision=x + 1,
                outcome="success",
            )
        result = response_usage(self.db)
        self.assertEqual(result["usage"]["uncached_tokens"], 50)
        self.assertFalse(result["complete"])
        (sample,) = result["requests"][0]["samples"]
        self.assertEqual(sample["last"], 11)
        (group,) = result["by_revision"]
        self.assertIsNone(group["input_revision"])
        self.assertEqual(group["total"], 140)
        self.assertEqual(group["draft_changes"], 2)
        self.assertIn("multiple_input_revisions", result["requests"][0]["flags"])

    def test_missing_meter_not_charged_to_next_reply(self):
        for n in (1, 2, 3, 4):
            key = str(n)
            self.emit("model_request", key, task=key)
            self.emit("turn_started", key, thread_id="one", turn_id=key)
            if n != 2:
                self.usage(key, n, turn=key)
            self.emit("model_result", key, success=True)
        result = response_usage(self.db)
        self.assertEqual(result["usage"]["total"], 40)
        self.assertEqual([r["usage"]["total"] for r in result["requests"]], [10, 0, 0, 10])
        self.assertEqual(result["unmatched"][0]["reason"], "meter_gap")
        self.assertEqual(result["counts"]["unlinked_tokens"], 20)
        self.assertTrue(result["accounted"])
        self.assertFalse(result["complete"])
