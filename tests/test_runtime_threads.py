"""Task conversations over a local stdio peer; no Codex account or network."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from queue import Queue
import tempfile
from threading import Event
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime.codex import Codex, CodexError
from tenon_runtime.runtime import Agents, Control, Halt
from tenon_runtime.state import BudgetExhausted, Journal, RunError, task_scope

if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


if __package__:
    from .test_runtime_codex import _SERVER, SCHEMA
else:
    from test_runtime_codex import _SERVER, SCHEMA


class ThreadTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        (root / "mode").write_text("")
        peer = root / "peer"
        peer.write_text(PREAMBLE + _SERVER)
        peer.chmod(0o700)
        self.db = Journal.new(root)
        self.config = dict(owner="llm", max_agents=4, max_turns=20, codex=str(peer), timeout=5)
        self.db.init(SimpleNamespace(goal="goal"), "source", self.config)
        self.restart()

    def restart(self):
        if hasattr(self, "agents"):
            self.agents.close()
        self.agents = Agents(Journal(self.db.path), None, self.config)
        self.addCleanup(self.agents.close)

    def turn(self, name, goal, proving=False, message="hello", *, reuse=None):
        response = self.agents.turn(name, goal, (message, SCHEMA), proving=proving, reuse=reuse)
        self.assertEqual(response, {"reply": message})
        return self.agents.clients[name]._thread

    def test_tasks_follow_goal_and_release_on_acceptance(self):
        with self.assertRaises(RunError):
            self.turn("worker-1", "plan")
        with self.assertRaises(RunError):
            self.turn("owner", "first", True)
        self.assertEqual(self.db.agents(), [])
        (job,) = self.db.assign([dict(agent="worker-1", goal="first", workspace="main", instruction="test")])
        with self.agents.proof_session("worker-1"):
            first = self.turn("worker-1", "first", True)
            process = self.agents.clients["worker-1"]._process
            self.assertEqual(first, self.turn("worker-1", "first", True))
            self.assertIs(process, self.agents.clients["worker-1"]._process)
        self.assertIsNotNone(process.poll())
        self.db.job(job, "rejected")
        with self.agents.proof_session("worker-1"):
            second = self.turn("worker-1", "second", True)
        self.assertNotEqual(first, second)
        self.restart()
        (retry,) = self.db.assign([dict(job, agent="worker-2")])
        with self.agents.proof_session("worker-2"):
            self.assertEqual(first, self.turn("worker-2", "first", True))
        self.db.job(retry, "accepted")
        self.assertEqual(self.db.rows("SELECT task FROM prover_threads"), [dict(task="second")])
        self.assertEqual(second, self.turn("worker-1", "second", True))
        audit = [
            (e["agent"], e["data"]["thread_id"]) for e in self.db.events() if e["kind"] == "thread_resumed"
        ]
        self.assertEqual(audit, [("worker-2", first), ("worker-1", second)])

    def branch_jobs(self, *goals):
        self.config["context_scope"] = "branch"
        with self.db.connect(write=True) as db:
            db.execute("""UPDATE run SET config=json_set(config, '$.context_scope', 'branch')""")
        return self.db.assign(
            [dict(agent="prover:" + goal, goal=goal, workspace="main", instruction="test") for goal in goals]
        )

    def proof_turn(self, job, *choices):
        with self.agents.proof_session(job["agent"]):
            return self.turn(job["agent"], job["goal"], True, reuse=(job, *choices) if choices else None)

    def test_only_accepted_related_prover_can_pass_on_a_thread(self):
        a, b, c = self.branch_jobs("left", "right", "extra")
        (other,) = self.db.assign(
            [dict(agent="prover:foreign", goal="foreign", workspace="other", instruction="test")]
        )
        tid = self.proof_turn(a)
        self.db.job(a, "conditional")
        self.assertIsNone(self.db.continue_prover(b, {"left"}))
        self.db.job(a, "accepted")
        self.assertIsNone(self.db.continue_prover(other, {"left"}))
        self.assertIsNone(self.db.continue_prover(dict(other, workspace="main"), {"left"}))
        self.assertIsNone(self.db.continue_prover(dict(b, run_id="another"), {"left"}))
        self.assertIsNone(self.db.continue_prover(c, {"unknown"}))
        self.assertEqual(self.db.continue_prover(b, {"left"}), "left")
        self.assertIsNone(self.db.continue_prover(c, {"left", "right"}))
        self.restart()
        with self.agents.proof_session(b["agent"]):
            self.assertEqual(self.turn(b["agent"], b["goal"], True), tid)
        self.db.job(b, "accepted")
        self.assertEqual(self.db.continue_prover(c, {"right"}), "right")
        self.assertEqual(self.turn(c["agent"], c["goal"], True), tid)
        self.assertEqual([r["task"] for r in self.db.rows("SELECT task FROM prover_threads")], ["extra"])

    def test_queued_prover_selects_the_latest_accepted_thread_on_admission(self):
        self.config["max_agents"] = 1
        self.restart()
        old, recent, target = self.branch_jobs("old", "recent", "target")
        self.proof_turn(old)
        self.db.job(old, "accepted")
        latest = self.proof_turn(recent)
        self.db.job(recent, "delivered")
        with ThreadPoolExecutor(1) as pool:
            with self.agents._slot("owner", None, 0, False):
                call = pool.submit(self.proof_turn, target, {"old", "recent"})
                self.wait_queued(4)
                self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='context_reused'"))
                self.db.job(recent, "accepted")
            self.assertEqual(call.result(timeout=5), latest)
        events = [e for e in self.db.events() if e["agent"] == target["agent"]]
        self.assertEqual(
            [
                e["kind"]
                for e in events
                if e["kind"] in ("task_queued", "context_reused", "model_request", "thread_resumed")
            ],
            ["task_queued", "context_reused", "model_request", "thread_resumed"],
        )
        self.assertEqual([e["data"]["previous"] for e in events if e["kind"] == "context_reused"], ["recent"])

    def test_preference_only_ranks_available_related_threads(self):
        child, sibling, other, first, second = self.branch_jobs("child", "sibling", "other", "one", "two")
        threads = {}
        for source in (child, sibling, other):
            threads[source["goal"]] = self.proof_turn(source)
            self.db.job(source, "accepted")
        choices = ({"child", "sibling"}, {"child", "other"})
        self.assertEqual(self.proof_turn(first, *choices), threads["child"])
        self.assertEqual(self.proof_turn(second, *choices), threads["sibling"])

    def test_denied_admission_does_not_move_a_thread(self):
        source, target = self.branch_jobs("left", "right")
        self.proof_turn(source)
        self.db.job(source, "accepted")
        with self.db.connect(write=True) as db:
            db.execute("""UPDATE run SET config=json_set(config, '$.max_turns', 1)""")
        with self.assertRaises(BudgetExhausted):
            self.proof_turn(target, {"left"})
        self.assertEqual(self.db.rows("SELECT task FROM prover_threads"), [dict(task="left")])
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='context_reused'"))

    def test_competing_first_turns_claim_an_idle_thread_only_once(self):
        source, first, second = self.branch_jobs("source", "one", "two")
        tid = self.proof_turn(source)
        self.db.job(source, "accepted")
        self.db.begin_turn(source["agent"], "source", proving=True)
        self.assertIsNone(self.db.continue_prover(first, {"source"}))
        self.db.end_turn(source["agent"], 1, True)
        with ThreadPoolExecutor(2) as pool:
            calls = [pool.submit(self.proof_turn, target, {"source"}) for target in (first, second)]
            actual = [call.result(timeout=5) for call in calls]
        self.assertEqual(actual.count(tid), 1)
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='context_reused'")), 1)

    def test_retry_and_thread_reset_never_claim_a_second_conversation(self):
        first, spare, target, fresh = self.branch_jobs("first", "spare", "target", "fresh")
        original = self.proof_turn(first)
        self.db.job(first, "accepted")
        spare_id = self.proof_turn(spare)
        self.db.job(spare, "accepted")
        responses = [CodexError("lost", "thread_missing"), (None, {"reply": "hello"})]
        with patch.object(Codex, "turn", side_effect=responses) as model:
            self.proof_turn(target, {"first", "spare"}, {"first"})
        self.assertEqual([call.kwargs["thread_id"] for call in model.call_args_list], [original, None])
        self.assertNotIn(self.proof_turn(target, {"spare"}), (original, spare_id))
        self.db.job(target, "accepted")
        self.db.assign([target])
        self.assertIsNone(self.db.continue_prover(fresh, {"target"}))
        self.db.job(fresh, "rejected")
        (retried,) = self.db.assign([fresh])
        self.assertIsNone(self.db.continue_prover(retried, {"spare"}))
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='context_reused'")), 1)

    def test_reset_after_legacy_handoff_before_first_request_starts_fresh(self):
        first, spare, target = self.branch_jobs("first", "spare", "target")
        original = self.proof_turn(first)
        self.db.job(first, "accepted")
        spare_id = self.proof_turn(spare)
        self.db.job(spare, "accepted")
        self.assertEqual(self.db.continue_prover(target, {"first"}), "first")
        self.db.reset_task(target["agent"])
        self.restart()
        self.assertNotIn(self.proof_turn(target, {"spare"}), (original, spare_id))

    def test_director_dual_role_and_fresh_agents(self):
        self.config["max_agents"] = 2
        self.restart()
        owner = self.turn("owner", "intake")
        planner = self.turn("director", "plan")
        with self.agents.proof_session("director"):
            proof = self.turn("director", "plan", True)
        self.assertEqual(len({owner, planner, proof}), 3)
        self.assertEqual(planner, self.turn("director", "conflict"))
        reporter = self.turn("owner", "delivery")
        self.assertNotIn(reporter, (owner, planner, proof))
        self.assertEqual(owner, self.turn("owner", "steering"))
        self.assertEqual(len(self.db.agents()), 2)
        self.db.reset_threads()
        self.restart()
        self.assertNotEqual(proof, self.turn("director", "plan", True))
        self.assertNotEqual(planner, self.turn("director", "plan"))
        self.assertNotEqual(owner, self.turn("owner", "intake"))

    def test_transport_failure_keeps_task_conversation(self):
        with self.assertRaises(CodexError), self.agents.proof_session("worker-1"):
            self.turn("worker-1", "first", True, message="crash")
        self.assertFalse(self.agents.clients)
        tid = self.db.agents()[0]["thread_id"]
        self.assertTrue(tid)
        self.restart()
        self.assertEqual(tid, self.turn("worker-1", "first", True))

    def test_branch_and_proof_reopen_separate_threads(self):
        turns = [
            ("director:alpha", "plan", False),
            ("director:beta", "plan", False),
            ("prover:alpha", "alpha", True),
            ("director", "plan", False),
        ]
        original = [self.turn(*args) for args in turns]
        self.assertEqual(len(set(original)), 4)
        for client in self.agents.clients.values():
            self.assertEqual(client.cwd.parent, self.db.path / "sessions")
        self.restart()
        self.assertEqual(original, [self.turn(*args) for args in turns])
        queued = [e["data"] for e in self.db.events() if e["kind"] == "task_queued"]
        self.assertEqual(
            [(e["role"], e.get("goal")) for e in queued[:4]],
            [("director", "alpha"), ("director", "beta"), ("prover", "alpha"), ("director", None)],
        )
        for args in (
            ("director:alpha", "intake"),
            ("director:alpha", "alpha", True),
            ("prover:alpha", "beta", True),
            ("prover:alpha", "plan"),
        ):
            with self.assertRaises(RunError):
                self.turn(*args)

    def wait_queued(self, count):
        deadline = time.monotonic() + 5
        while time.monotonic() < deadline:
            if len(self.db.rows("SELECT id FROM events WHERE kind='task_queued'")) >= count:
                return
            time.sleep(0.01)
        self.fail(f"expected {count} task_queued events")

    def test_four_running_turns_across_roles_refill_without_batch_barrier(self):
        starts = Queue()
        owner_done, finish = Event(), Event()

        def slow(prompt, schema, **kwargs):
            starts.put(prompt)
            self.assertTrue((owner_done if prompt == "owner" else finish).wait(5))
            return None, {}

        jobs = [("owner", "intake"), ("director:one", "plan"), ("director:two", "plan")]
        jobs += [(f"prover:p{i}", f"p{i}") for i in range(9)]

        def run(name, task):
            with task_scope("work:" + name):
                return self.agents.turn(name, task, (name, SCHEMA), proving=name.startswith("prover:"))

        with patch.object(Codex, "turn", side_effect=slow), ThreadPoolExecutor(len(jobs)) as pool:
            try:
                calls = [pool.submit(run, *job) for job in jobs[:4]]
                self.assertEqual({starts.get(timeout=5) for _ in range(4)}, {n for n, _ in jobs[:4]})
                calls += [pool.submit(run, *job) for job in jobs[4:]]
                self.wait_queued(12)
                self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='model_request'")), 4)
                owner_done.set()
                self.assertTrue(starts.get(timeout=5).startswith("prover:"))
                self.assertEqual(len(self.db.rows("SELECT name FROM agents WHERE status='busy'")), 4)
            finally:
                owner_done.set()
                finish.set()
            for call in calls:
                call.result()
        active = 0
        for event in self.db.events():
            if event["kind"] in ("task_queued", "model_request", "model_result"):
                self.assertEqual(event["data"]["task_id"], "work:" + event["agent"])
            active += {"model_request": 1, "model_result": -1}.get(event["kind"], 0)
            self.assertTrue(0 <= active <= 4)
        self.assertEqual(active, 0)

    def test_priority_and_aging_in_a_single_slot(self):
        self.config["max_agents"] = 1
        self.restart()
        starts = Queue()
        advance = Queue()

        def slow(prompt, schema, **kwargs):
            starts.put(prompt)
            advance.get(timeout=5)
            return None, {}

        with patch.object(Codex, "turn", side_effect=slow), ThreadPoolExecutor(3) as pool:

            def submit(name, task, label):
                return pool.submit(
                    self.agents.turn, name, task, (label, SCHEMA), proving=name.startswith("prover:")
                )

            calls = [submit("owner", "intake", "initial")]
            self.assertEqual(starts.get(timeout=5), "initial")
            calls.append(submit("prover:x", "x", "ordinary"))
            self.wait_queued(2)
            try:
                for i in range(4):
                    calls.append(submit("director", "conflict", i))
                    self.wait_queued(i + 3)
                    advance.put(None)
                    self.assertEqual(starts.get(timeout=5), i if i < 3 else "ordinary")
            finally:
                for _ in calls:
                    advance.put(None)
            for call in calls:
                call.result()
        self.assertEqual(starts.get(timeout=5), 3)

    def test_user_message_leads_a_proof_and_conflict_at_capacity(self):
        starts = Queue()
        release = Event()
        finish = Event()

        def slow(prompt, schema, **kwargs):
            starts.put(prompt)
            self.assertTrue((release if prompt == "first" else finish).wait(5))
            return None, {}

        with patch.object(Codex, "turn", side_effect=slow), ThreadPoolExecutor(7) as pool:

            def submit(name, task, label, **options):
                return pool.submit(self.agents.turn, name, task, (label, SCHEMA), **options)

            try:
                calls = [submit("director:" + key, "plan", key) for key in ("first", "b", "c", "d")]
                self.assertEqual({starts.get(timeout=5) for _ in range(4)}, {"first", "b", "c", "d"})
                calls.append(submit("prover:x", "x", "proof", proving=True))
                self.wait_queued(5)
                calls.append(submit("director", "conflict", "conflict"))
                self.wait_queued(6)
                calls.append(submit("owner", "steering", "user"))
                self.wait_queued(7)
                self.assertTrue(starts.empty())
                release.set()
                self.assertEqual(starts.get(timeout=5), "user")
                self.assertEqual(self.agents.active, {"owner", "director:b", "director:c", "director:d"})
                self.assertTrue(starts.empty())
            finally:
                release.set()
                finish.set()
            for call in calls:
                call.result()
        self.assertCountEqual([starts.get(timeout=1), starts.get(timeout=1)], ["proof", "conflict"])

    def test_pause_cancels_waiter_without_charging_a_model_turn(self):
        self.config["max_agents"] = 1
        self.restart()
        self.agents.control = Control(self.db)
        started, finish = Event(), Event()

        def blocked(*args, **kwargs):
            started.set()
            self.assertTrue(finish.wait(5))
            return None, {}

        with patch.object(Codex, "turn", side_effect=blocked), ThreadPoolExecutor(2) as pool:
            try:
                first = pool.submit(self.agents.turn, "director:a", "plan", ("a", SCHEMA))
                self.assertTrue(started.wait(5))
                second = pool.submit(self.agents.turn, "director:b", "plan", ("b", SCHEMA))
                self.wait_queued(2)
                self.agents.control.signal.set()
                with self.assertRaises(Halt) as halt:
                    second.result(timeout=3)
                self.assertEqual(halt.exception.state, "paused")
            finally:
                finish.set()
            first.result()
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='model_request'")), 1)
        self.agents.control.signal.clear()
        self.assertTrue(self.turn("director:b", "plan"))

    def test_legacy_journal_retains_only_unambiguous_threads(self):
        with self.db.connect(write=True) as db:
            db.execute("DROP TABLE prover_threads")
            for name in ("owner", "director", "worker-1", "worker-2"):
                db.execute("INSERT INTO agents VALUES(?,?, 'idle', NULL, 1, 'then')", (name, "old-" + name))
        self.db.event("model_request", "owner", role="owner", task="intake")
        self.db.event("model_request", "director", role="director", task="plan")
        self.db.event("model_request", "director", role="prover", task="other")
        self.db.event("model_request", "worker-1", role="prover", task="first")
        self.db.event("model_request", "worker-2", role="prover", task="second")
        self.db.event("model_request", "worker-2", role="prover", task="third")
        self.assertEqual(self.db.begin_turn("worker-2", "first", proving=True), ("old-worker-1", "worker-1"))
        self.assertEqual(self.db.begin_turn("worker-1", "second", proving=True), (None, None))
        self.assertEqual(self.db.begin_turn("owner", "delivery"), ("old-owner", "owner"))
        self.assertEqual(self.db.begin_turn("director", "plan"), (None, "director"))
