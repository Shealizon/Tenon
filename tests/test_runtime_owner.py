"""Delegation tests only. No user home, AI calls or model-supplied proofs."""

import json
from pathlib import Path
import tempfile
from threading import Event
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime import ProofError, RunError, Session
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.report import save_review
from tenon_runtime.roles import Roles
from tenon_runtime.runtime import Halt, Supervisor
from tenon_runtime.scope import delivery, digest, document, mandate, materialize
from tenon_runtime.state import Journal


class OwnerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="owner tests ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()

    def create(self, *, limit=3, paper=None, template=None, owner="llm"):
        db = Journal.new(self.home)
        source = db.path / "input"
        if template:
            prepare(template, source)
        else:
            source = new_input(
                source, None if paper else "Task", paper, None, "leanprover/lean4:v4.35.0", inventory=True
            )
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                owner=owner,
                inventory=not template,
                max_agents=limit,
                max_turns=16,
                plan="plan.json",
                codex="disabled",
                timeout=5,
                attempts=2,
                lean_timeout=60,
            ),
        )
        db.frontier(project.next())
        self.db, self.p = db, project
        return db

    def owner(self):
        session = Session._internal(self.db, self.p, "owner")
        self.addCleanup(session.close)
        return session

    def item(self, key="answer", line=0, end=None):
        return dict(goal=key, statement="Claim " + key, start=line, end=line if end is None else end)

    def assign(self, items):
        return self.owner().call("scope.assign", items=items, assumptions="given", instruction="deliver")

    def test_model_cannot_administer_or_submit(self):
        db = self.create()
        model = self.owner()
        names = {s["name"] for s in model.tools()}
        self.assertIn("scope.assign", names)
        self.assertNotIn("role.grant", names)
        for tool in (
            "role.list",
            "actor.register",
            "role.grant",
            "decision.resolve",
            "run.control",
            "task.assign",
            "proof.submit",
            "verify.run",
            "plan.split",
        ):
            with self.subTest(tool=tool), self.assertRaises(RunError):
                model.call(tool)
        with self.assertRaises(RunError):
            Roles(db).authenticate("owner", "owner")
        self.create(owner="human")
        with self.assertRaises(RunError):
            self.owner()

    def test_idle_owner_and_director_do_not_reserve_slots(self):
        for limit in (1, 2, 4):
            db = self.create(limit=limit)
            workers = [f"worker-{i + 1}" for i in range(limit)]
            self.assertEqual(Supervisor(db).agents.workers, workers)
            r = Roles(db)
            self.assertEqual(
                {a["name"] for a in r.list(r.authenticate(), include_internal=True)},
                {"local", "director", "owner", "system:verifier", *workers},
            )
            self.assertTrue(r.can_prove(workers[-1], "a", "main"))
            self.assertFalse(r.can_prove(f"worker-{limit + 1}", "a", "main"))
            self.assertTrue(r.can_prove("prover:a", "a", "main"))
            self.assertFalse(r.can_prove("prover:b", "a", "main"))

    def test_mandate_persisted_before_dispatch_and_idempotent(self):
        db = self.create()
        scope = self.assign([self.item(), self.item("later")])
        self.assertEqual(scope, mandate(db))
        self.assertFalse(self.p.targets)
        self.assertEqual(delivery(db)["counts"], {"pending": 2})
        materialize(db, self.p, scope)
        materialize(db, self.p, scope)
        self.assertEqual(len(self.p.next()["ready"]), 2)
        with self.assertRaises(RunError):
            self.assign([self.item()])
        self.p.block("later", "No evidence")
        self.assertEqual(delivery(db)["counts"], {"pending": 1, "blocked": 1})
        save_review(db)
        self.assertEqual(json.loads((db.path / "scope.json").read_text()), scope)
        summary = json.loads((db.path / "delivery.json").read_text())
        self.assertFalse(summary["accepted"])
        self.assertIn("No evidence", (db.path / "delivery.md").read_text())

    def test_resume_of_unchanged_manual_block_skips_verifier_and_owner(self):
        db = self.create()
        materialize(db, self.p, self.assign([self.item()]))
        self.p.block("answer", "needs a decision")
        with patch.object(Supervisor, "_deliver") as deliver:
            for _ in range(3):
                db.start()
                Supervisor(db).run()
                self.assertEqual(db.info()["state"], "blocked", db.info()["detail"])
            deliver.assert_called_once()
        self.assertEqual(len(db.rows("SELECT id FROM events WHERE kind='partial_verified'")), 1)
        self.assertEqual(len(db.rows("SELECT id FROM events WHERE kind='partial_unchanged'")), 2)
        self.assertFalse(db.rows("SELECT id FROM events WHERE kind='verified'"))
        self.assertFalse(delivery(db)["accepted"])

    def test_scope_guards_and_source_coverage(self):
        doc = self.home / "mini.tex"
        doc.write_text(
            "\\begin{lemma}\nA\n\\end{lemma}\n% \\begin{lemma}\n\\begin{theorem}\nB\n\\end{theorem}\n"
        )
        db = self.create(paper=doc)
        for bad in [
            [],
            [self.item()],
            [self.item(line=1, end=3)],
            [self.item(line=1, end=8)],
            [self.item("paper", 1, 7)],
            [self.item("same", 1), self.item("same", 5)],
            [dict(self.item(line=1, end=7), proof="invented")],
        ]:
            with self.subTest(bad=bad), self.assertRaises(RunError):
                self.assign(bad)
        scope = self.assign([self.item("a", 1, 3), self.item("b", 5, 7)])
        self.assertEqual(scope["document"]["statements"], [1, 5])
        doc.write_text("outside")
        materialize(db, self.p, scope)
        (db.path / "input/paper.tex").write_text("tampered")
        self.assertEqual(delivery(db)["counts"], {"blocked": 2})
        with self.assertRaises(RunError):
            materialize(db, self.p, scope)

    def test_zero_tex_spans_reuse_matching_archived_commission(self):
        doc = self.home / "archived.tex"
        doc.write_text("\\begin{lemma}\nA\n\\end{lemma}\n% gap\n\\begin{theorem}\nB\n\\end{theorem}\n")
        db = self.create(paper=doc)
        config = db.info()["config"]
        request = config.get("request") or self.p.show()["goals"][self.p.goal]["statement"]
        saved = dict(
            document=document(db),
            request_sha256=digest(request),
            items=[
                dict(goal="firstClaim", statement="Canonical A", start=1, end=3),
                dict(goal="secondClaim", statement="Canonical B", start=5, end=7),
            ],
        )
        archive = db.path / "revisions/v1"
        archive.mkdir(parents=True)
        (archive / "scope.json").write_text(json.dumps(saved), encoding="utf-8")
        scope = self.assign(
            [
                dict(goal="first_claim", statement="Model wording A", start=0, end=0),
                dict(goal="second_claim", statement="Model wording B", start=0, end=0),
            ]
        )
        self.assertEqual(
            [(item["goal"], item["statement"], item["start"], item["end"]) for item in scope["items"]],
            [("firstClaim", "Canonical A", 1, 3), ("secondClaim", "Canonical B", 5, 7)],
        )

    def test_short_label_does_not_replace_the_actual_statement(self):
        db = self.create()
        for value in (None, "", "x\ny", "too long " * 10):
            with self.subTest(value=value), self.assertRaises(RunError):
                self.assign([dict(self.item("first"), short_name=value)])
        entry = dict(self.item("first"), short_name="第一项")
        scope = self.assign([entry])
        self.assertEqual(scope["items"][0]["short_name"], "第一项")
        materialize(db, self.p, scope)
        self.assertEqual(self.p.show()["goals"]["first"]["statement"], entry["statement"])

    def test_steering_uses_checked_evidence_and_cannot_approve(self):
        db = self.create()
        materialize(db, self.p, self.assign([self.item()]))
        supervisor = Supervisor(db)
        supervisor._open()
        db.send("Status?")
        actions = [
            dict(message="read", action=dict(kind="delivery.show")),
            dict(message="pending", action=dict(kind="reply")),
        ]
        with patch.object(supervisor.agents, "turn", side_effect=actions) as calls:
            supervisor._owner("steering")
        self.assertEqual(db.messages(pending=False)[0]["reply"], "pending")
        self.assertFalse(db.messages())
        self.assertIn('"counts":{"pending":1}', calls.call_args[0][2][0])
        response = dict(message="Need clarification", action=dict(kind="decision"))
        with patch.object(supervisor.agents, "turn", return_value=response), self.assertRaises(Halt) as h:
            supervisor._owner("escalation", "unclear")
        self.assertEqual(h.exception.state, "waiting")
        self.assertEqual(db.decisions()[0]["state"], "pending")
        with self.assertRaises(RunError):
            self.owner().call("decision.resolve", number=1, state="approved")
        with self.assertRaises(RunError):
            db.start()
        self.assertEqual(mandate(db)["items"][0]["goal"], "answer")

    def test_message_reserves_the_next_turn_before_the_owner_ticket_exists(self):
        db = self.create(limit=1)
        materialize(db, self.p, self.assign([self.item()]))
        supervisor = Supervisor(db)
        supervisor._open()
        agents = supervisor.agents
        self.addCleanup(agents.close)
        second_queued = Event()
        event, handle_owner = db.event, supervisor._handle_owner

        def log(kind, agent=None, **data):
            event(kind, agent, **data)
            if kind == "task_queued" and agent == "prover:next":
                second_queued.set()

        def prepare_owner(phase, detail):
            # Force the next worker to compete before the Owner has a ticket.
            self.assertTrue(second_queued.wait(3))
            return handle_owner(phase, detail)

        def worker(*args):
            with agents._slot("prover:first", "first", 3, False):
                db.send("Status?")
            # The same long-running task wants another model turn immediately.
            with agents._slot("prover:next", "next", 0, False):
                self.assertTrue(
                    any(e["kind"] == "model_request" and e["agent"] == "owner" for e in db.events())
                )
            supervisor.failures["answer"] = 2

        response = dict(message="working", action=dict(kind="reply"))
        with (
            patch.object(supervisor, "_direct", worker),
            patch.object(db, "event", log),
            patch.object(supervisor, "_handle_owner", prepare_owner),
            patch("tenon_runtime.codex.Codex.turn", return_value=("owner", response)) as model,
        ):
            supervisor._advance()
        self.assertEqual(model.call_count, 1)
        self.assertEqual(db.messages(pending=False)[0]["reply"], "working")
        self.assertFalse(agents.inbox_open or agents.active or agents.waiting)

    def test_owner_can_request_a_pause_while_a_worker_is_still_running(self):
        db = self.create(limit=2)
        materialize(db, self.p, self.assign([self.item()]))
        supervisor = Supervisor(db)
        supervisor._open()
        agents = supervisor.agents
        self.addCleanup(agents.close)
        saw_pause = Event()

        def worker(*args):
            with agents._slot("prover:first", "first", 3, False):
                db.send("Pause")
                if supervisor.control.cancel_workers.wait(4):
                    saw_pause.set()
            supervisor.failures["answer"] = 2

        response = dict(message="paused", action=dict(kind="pause"))
        with (
            patch.object(supervisor, "_direct", worker),
            patch("tenon_runtime.codex.Codex.turn", return_value=("owner", response)),
            self.assertRaises(Halt) as halt,
        ):
            supervisor._advance()
        self.assertEqual(halt.exception.state, "paused")
        self.assertTrue(saw_pause.is_set())
        self.assertEqual(db.messages(pending=False)[0]["reply"], "paused")
        self.assertFalse(agents.inbox_open or agents.active or agents.waiting)

    def test_exhausted_narrative_budget_does_not_change_status(self):
        db = self.create()
        materialize(db, self.p, self.assign([self.item()]))
        before = delivery(db)
        supervisor = Supervisor(db)
        supervisor._open()
        with patch.object(supervisor.agents, "turn", side_effect=RunError("budget")):
            supervisor._deliver()
        self.assertEqual(delivery(db), before)
        self.assertEqual(len(db.rows("SELECT 1 FROM events WHERE kind='delivery_note_skipped'")), 1)

    def test_case_scope_and_frozen_claim_route(self):
        db = self.create(template="nat")
        target = self.p.targets["nat"]
        with self.assertRaises(RunError):
            self.assign([self.item()])
        items = self.assign([])["items"]
        self.assertEqual([i["goal"] for i in items], ["nat"])
        db = self.create()
        materialize(db, self.p, self.assign([self.item()]))
        self.assertEqual(self.p.next()["ready"][0]["action"], "split")
        self.p.declare("answer", target)
        self.assertEqual(self.p.next()["ready"][0]["action"], "prove")
        with Session._internal(db, self.p, "director") as director:
            job = director.call("task.assign", task="answer", agent="worker-1", instruction="test")
            self.assertEqual(job["goal"], "answer")

    def test_negative_request_is_not_yet_a_refutation(self):
        db = self.create()
        scope = self.assign([self.item(), self.item("later")])
        materialize(db, self.p, scope)
        # Use the existing fixture's signature. Do not supply a proof.
        fixtures = self.home / "fixtures"
        prepare("nat", fixtures)
        fixed = json.loads((fixtures / "case.json").read_text())["targets"]["nat"]
        with Session._internal(db, self.p, "director") as director:
            director.call(
                "proof.declare",
                task="answer",
                **{k: fixed[k] for k in ("workspace", "decl", "file", "header")},
            )
            before = dict(self.p.targets["answer"])
            director.call("task.refute", task="answer", reason="investigate")
            self.assertIn("¬ (∀ ", self.p.targets["answer-refutation"]["header"])
            self.assertEqual(self.p.targets["answer"], before)
            self.assertEqual(delivery(db)["counts"], {"blocked": 1, "pending": 1})
            with self.assertRaises(ProofError):
                director.call("task.refute", task="answer", reason="again")
        self.assertEqual([i["goal"] for i in mandate(db)["items"]], ["answer", "later"])
        self.assertNotIn("refuted", delivery(db)["counts"])
        self.assertEqual(set(ProofProject.open(db.project).targets), {"answer", "answer-refutation"})

    def test_failed_declaration_pair_never_changes_the_original(self):
        db = self.create()
        materialize(db, self.p, self.assign([self.item()]))
        fixtures = self.home / "fixtures"
        prepare("nat", fixtures)
        target = json.loads((fixtures / "case.json").read_text())["targets"]["nat"]
        self.p.declare("answer", target)
        from tenon_runtime.proof import negative_target

        collision = db.project / "main" / negative_target(target)["file"]
        collision.parent.mkdir(parents=True, exist_ok=True)
        collision.write_text("reserved")
        saved = self.p.plan.read_bytes()
        with self.assertRaises(ProofError):
            self.p.refute("answer", "conflict")
        self.assertEqual(saved, self.p.plan.read_bytes())
        self.assertEqual(collision.read_text(), "reserved")
        self.assertFalse((db.project / ".proof-pending.json").exists())
