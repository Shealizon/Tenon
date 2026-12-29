"""Marker-only, in-memory model receipts and scoped requests. No project or client."""

from contextlib import nullcontext
from copy import deepcopy
from dataclasses import replace
import json
import sqlite3
from types import SimpleNamespace as NS
import unittest
from unittest.mock import patch

from tenon_runtime import runtime as rt
from tenon_runtime.declarations import negative_target
from tenon_runtime.proof import ProofProject
from tenon_runtime.roles import Roles
from tenon_runtime.session import Session
from tenon_runtime.state import RunError, record


SOURCE = "A"
KEY = SOURCE + "-refutation"
TAG = "marker_51e2"
HIDDEN = "unrelated_8d7"


class Stop(Exception):
    pass


def noop(*a, **k):
    pass


class Fixture(unittest.TestCase):
    def setUp(self):
        conn = self.conn = sqlite3.connect(":memory:")
        self.addCleanup(conn.close)
        conn.row_factory = sqlite3.Row
        conn.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time TEXT,kind TEXT,agent TEXT,data TEXT)")
        self.cfg = dict(management="layered", revision=7, attempts=4)
        self.db = NS(
            id="R", home=None, database=":memory:",
            rows=lambda sql, args=(): [dict(r) for r in conn.execute(sql, args)],
            info=lambda: dict(config=self.cfg),
            event=lambda kind, agent, **kw: record(conn, kind, agent, **kw),
            connect=lambda: nullcontext(conn), frontier=noop,
            pending=lambda: [], reply=noop, decisions=lambda: [],
        )
        self.roles = object.__new__(Roles)
        self.roles.journal = self.db
        self.roles._run = lambda db: dict(id=self.db.id, config=json.dumps(self.cfg))
        self.plan = NS(
            goals={SOURCE: dict(statement="marker_b", kind="leaf", source="VV")}, retired=set(),
            parents={SOURCE: ["G"]}, states={SOURCE: "prove"}, premises=lambda k: [],
            contains=lambda g, k: k in self.plan.goals,
        )
        self.targets = {SOURCE: dict(
            workspace="w", file="Main/A.lean", decl="Main.A", header="theorem Main.A : Marker := by"
        )}
        self.proj = NS(
            workspaces=["w"], targets=self.targets, goal="G", show=lambda: dict(goals=self.plan.goals), load_plan=lambda: deepcopy(self.plan),
            operation=lambda **kwargs: nullcontext({}), refute=self.freeze,
        )
        self.proj._negative = lambda plan, key: ProofProject._negative(self.proj, plan, key)
        self.sender = self.session(SOURCE)
        self.reader = self.session(KEY)
        self.sender._model_call("task.refute", task=SOURCE, reason=TAG)
        self.context = dict(
            task=dict(id=KEY, action="prove", source="VV", statement=self.plan.goals[KEY]["statement"]),
            target=deepcopy(self.targets[KEY]), manager=dict(goal=KEY, refutes=SOURCE, level=1, version=1, parent="G", parents=["G"]),
        )

    def session(self, key):
        session = object.__new__(Session)
        session.__dict__.update(
            actor=self.roles.internal("manager:" + key), db=self.db, roles=self.roles,
            _project=self.proj, _closed=False, _queue=None, _channel="codex", _revision=7, _outer_wait_ms=0,
            _lean_timing={}, task=None, workspace=None,
        )
        return session

    def freeze(self, key, reason):
        self.targets[KEY] = dict(negative_target(self.targets[key]), refutes=key)
        self.plan.goals[KEY] = dict(kind="leaf", statement="原命题的否定 · marker_b", source="VV")
        self.plan.parents[KEY] = ["G"]
        self.plan.states.update({SOURCE: "blocked", KEY: "prove"})
        self.plan.goals[key]["blocked"] = f"另立否定检验 {KEY}。{reason}"
        return {}

    def wire(self, compact=False, after_first=noop):
        host = object.__new__(rt.Supervisor)
        prompts = []

        def turn(name, role, req, **kwargs):
            prompts.append(req[0])
            if len(prompts) == 2:
                prompts.append(kwargs["refresh"]()[0])
                raise Stop
            after_first()
            return dict(message="x", action=dict(kind="marker"))

        host.__dict__.update(
            db=self.db, config=self.cfg, _brief_cursor=0, scope=None,
            agents=NS(manager="manager", contact="owner", turn=turn, manuscript=noop),
            queue=NS(read=nullcontext, commit=nullcontext), paper=None, project=self.proj,
            control=NS(checkpoint=noop), _recent=lambda: [], delegated=False, layered=True,
            _retry_header=lambda *a: False, _feedback=noop, _superseded=lambda *a: False,
            _act=lambda *a, **k: dict(tool="marker", result={}),
        )
        blocked = [dict(id=SOURCE, reason=self.plan.goals[SOURCE]["blocked"] or ""), dict(id="Z", reason=HIDDEN)]
        report = dict(goal="G", state="waiting", ready=[self.context["task"]], blocked=blocked)
        self.reader.call = lambda *a, **k: deepcopy(self.context)
        self.reader.tools = lambda: []
        with (
            patch.object(rt, "latest", return_value={}),
            patch.object(rt.role_models, "selected", return_value="synthetic"),
            patch.object(rt.flash, "selected", return_value=compact),
            patch.object(rt.connections, "is_api", return_value=compact),
            self.assertRaises(Stop),
        ):
            host._plan(self.reader, report, report["ready"], 0)
        self.assertEqual(len(prompts), 3)
        for prompt in prompts:
            self.assertNotIn(HIDDEN, prompt)
            self.assertNotIn("另立否定检验", prompt)
        return prompts

    def event(self):
        return json.loads(self.conn.execute("SELECT data FROM events WHERE id=1").fetchone()[0])

    def rewrite(self, data):
        self.conn.execute("UPDATE events SET data=? WHERE id=1", (json.dumps(data),))

    def hidden(self):
        for prompt in self.wire():
            self.assertNotIn(TAG, prompt)

    def test_initial_continuation_refresh(self):
        saved = self.event()
        self.assertNotIn(TAG, json.dumps(saved))
        for compact in (False, True):
            for prompt in self.wire(compact):
                self.assertEqual(prompt.count(TAG), 1)
                self.assertIn("待核实陈述", prompt)
        self.assertEqual(saved, self.event())
        self.assertEqual(self.conn.execute("SELECT count(*) FROM events").fetchone()[0], 1)
        self.assertNotIn("objection", self.context)

    def test_missing_duplicate_and_old_receipt(self):
        saved = self.event()
        self.rewrite({k: v for k, v in saved.items() if k != "refutation_digest"})
        for prompt in self.wire():
            self.assertIn("来源不可用", prompt)
            self.assertNotIn(TAG, prompt)
        self.rewrite(saved)
        self.db.event("tool_call", "manager:A", **saved)
        self.hidden()
        self.conn.execute("UPDATE events SET agent='manager:B' WHERE id=2")
        self.hidden()
        self.conn.execute("DELETE FROM events")
        self.hidden()
        self.conn.execute("INSERT INTO events(kind,data) VALUES('tool_call','{task.refute')")
        self.hidden()

    def test_prover_receipt_and_pending_check_are_both_bound(self):
        from tenon_runtime.refutation_notice import for_review, for_prover
        from tenon_runtime.protocol import proof_request

        name = "prover:" + KEY
        self.conn.execute("CREATE TABLE jobs(id, agent, goal, workspace, state)")
        self.conn.execute("INSERT INTO jobs VALUES(1, ?, ?, 'w', 'assigned')", (name, KEY))
        self.reader.actor = self.roles.internal(name, dict(id=1, agent=name, goal=KEY, workspace="w"))
        self.context["assignment"] = dict(id=1, agent=name, state="assigned")
        notice = for_prover(self.reader, KEY, self.context)
        self.assertEqual(notice["reason"], TAG)
        for follow in (False, True):
            prompt, _ = proof_request(dict(self.context, objection=notice), dict(instruction=""),
                                      "", "", continuation=follow)
            self.assertEqual(prompt.count(TAG), 1)
        self.context["assignment"]["id"] = 2
        self.assertIsNone(for_prover(self.reader, KEY, self.context))
        self.plan.states[KEY] = "blocked"
        self.plan.goals[KEY]["blocked"] = "pending"
        self.assertEqual(for_review(self.db, self.proj, self.plan, KEY, 7)["reason"], TAG)
        self.assertIsNone(for_review(self.db, self.proj, self.plan, KEY, 8))
        self.plan.goals[KEY]["proof"] = "elsewhere"
        self.assertIsNone(for_review(self.db, self.proj, self.plan, KEY, 7))

    def test_confirmed_replan_visits_only_the_authenticated_unfinished_check(self):
        from tenon_runtime.blocked import requested_replan

        self.plan.detached = set()
        self.plan.order = [SOURCE, KEY, "G"]
        self.plan.goals["G"] = dict(children=[SOURCE, KEY])
        self.plan.parents["G"] = []
        self.plan.items = self.plan.goals
        self.plan.walk = lambda scope: [(k, 0, False) for k in self.plan.order]
        self.plan.states[KEY] = "blocked"
        self.plan.goals[KEY]["blocked"] = "pending"
        def replan():
            return requested_replan(self.db, self.proj, self.plan, set(), "G", 9)
        self.assertEqual(replan(), {})
        self.db.event("tool_call", "manager:" + KEY, role="manager", actor_type="llm",
                      actor="manager:" + KEY, task=KEY, tool="task.block", outcome="success",
                      reason="pending", channel="codex", origin="model", workspace="w",
                      call_id="1"*24, run_id="R")
        self.assertEqual(set(replan()), {KEY})
        self.cfg["revision"] += 1
        self.assertEqual(replan(), {})

    def test_source_identity(self):
        saved = self.event()
        for field in ("task", "actor", "actor_type", "role", "channel", "origin", "run_id",
                      "outcome", "tool", "workspace", "refutation_digest", "call_id"):
            with self.subTest(field=field):
                self.rewrite(dict(saved, **{field: "0" * 24}))
                self.hidden()
        self.rewrite(saved)
        self.conn.execute("UPDATE events SET agent='manager:B'")
        self.hidden()

    def test_reader_scope(self):
        for identity in ("manager:A", "manager:Z", "manager", "doctor:" + KEY):
            self.reader.actor = self.roles.internal(identity)
            self.hidden()
        self.reader.actor = replace(self.roles.internal("manager:" + KEY), _seal="changed")
        with self.assertRaises(RunError):
            self.wire()

    def test_expired_records(self):
        for obj, field, value in (
            (self.cfg, "revision", 8), (self.cfg, "management", "other"),
            (self.cfg, "fixed", [KEY]), (self.cfg, "fixed", [SOURCE]),
            (self.context["manager"], "version", 2), (self.context["manager"], "version", True),
            (self.context["manager"], "parent", "G2"), (self.context["manager"], "parents", []),
            (self.plan.parents, SOURCE, ["G", "G2"]), (self.plan.goals[SOURCE], "blocked", None),
            (self.context["manager"], "refutes", "B"), (self.context["task"], "source", "changed"),
            (self.plan.goals[KEY], "proof", "slot"), (self.plan.parents, KEY, ["G", "G2"]),
            (self.context["target"], "header", "changed"), (self.targets[SOURCE], "decl", "Main.B"),
            (self.targets[KEY], "header", "changed"), (self.plan.parents, KEY, ["G2"]),
            (self.plan.states, KEY, "done"), (self.plan.states, SOURCE, "prove"),
            (self.plan.goals[SOURCE], "blocked", TAG), (self.plan.goals[SOURCE], "statement", "changed"),
            (self.plan.goals[SOURCE], "blocked", f"另立否定检验 {KEY}。{TAG}_changed"),
        ):
            with self.subTest(field=field), patch.dict(obj, {field: value}):
                self.hidden()
        self.plan.retired = {KEY}
        self.hidden()
        self.plan.retired.clear()
        self.plan.contains = lambda root, key: key != SOURCE
        self.hidden()

    def test_revision_changes_in_same_dialogue(self):
        first, follow, refresh = self.wire(after_first=lambda: self.cfg.update(revision=8))
        self.assertEqual(first.count(TAG), 1)
        self.assertNotIn(TAG, follow + refresh)

    def test_unrelated_events_and_private_fields(self):
        self.db.event("tool_call", "manager:Z", **dict(self.event(), task="Z", reason=HIDDEN))
        self.rewrite(dict(self.event(), detail=HIDDEN, message=HIDDEN))
        for prompt in self.wire():
            self.assertEqual(prompt.count(TAG), 1)

    def test_no_receipt_on_refusal(self):
        self.conn.execute("DELETE FROM events")
        with self.assertRaises(RunError):
            self.sender._model_call("task.refute", task=SOURCE, reason="")
        self.assertNotIn("refutation_digest", self.event())
        self.hidden()

    def test_nonmodel_call_does_not_issue_receipt(self):
        self.conn.execute("DELETE FROM events")
        self.sender.call("task.refute", task=SOURCE, reason=TAG)
        self.assertNotIn("refutation_digest", self.event())
        self.hidden()


if __name__ == "__main__":
    unittest.main()
