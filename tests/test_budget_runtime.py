"""Offline admission, recovery and metering through real Agents and journal transactions."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import json
import time
from threading import Barrier, Event
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import budget
from tenon_runtime.codex import Codex, CodexError, CodexTimeout
from tenon_runtime.runtime import Halt, Supervisor
from tenon_runtime.state import BudgetExhausted, Journal


def windows(left, *, reset=None):
    return [dict(name="primary", remaining=left, minutes=300, resets_at=reset)]


class BudgetRuntimeTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.db = Journal.new(Path(folder.name).resolve())
        self.db.init(
            SimpleNamespace(goal="example"),
            "problem",
            dict(management="layered", max_agents=4, max_turns=30, codex="offline", timeout=5),
        )
        self.on_reply = None
        peer = patch.object(Codex, "turn", autospec=True, side_effect=self.reply)
        self.calls = peer.start()
        self.addCleanup(peer.stop)
        quota = patch("tenon_runtime.codex.read_rate_limits", return_value=windows(70))
        self.read = quota.start()
        self.addCleanup(quota.stop)
        self.start()

    def start(self):
        self.db.start()
        self.runner = Supervisor(self.db)
        self.agents = self.runner.agents
        self.agents.RETRY_DELAYS = (0,)
        self.addCleanup(self.agents.close)

    def reply(self, client, prompt, schema, *, thread_id, **kwargs):
        client._thread, client._turn = thread_id or client.cwd.name, None
        if not thread_id:
            client._event("thread_started")
        client._turn = "turn-" + prompt
        client._event("turn_started")
        client._event("token_usage", total=int(prompt), last=1)
        if self.on_reply:
            self.on_reply(client)
        client._event("turn_completed")
        return client._thread, {"reply": prompt}

    def ask(self, goal, total=10, proving=False):
        name, task = ("prover:" + goal, goal) if proving else ("manager:" + goal, "plan")
        return self.agents.turn(name, task, (str(total), {}), proving=proving)

    def view(self):
        with self.db.connect() as db:
            return budget.snapshot(db)

    def events(self, kind):
        return [e["data"] for e in self.db.events() if e["kind"] == kind]

    def test_live_resize_admits_waiting_calls_then_drains_without_cancellation(self):
        # Long turns with no tool events should not delay a settings change.
        def resize(model, lean):
            with self.db.connect(write=True) as db:
                db.execute(
                    "UPDATE run SET config=json_set(config,'$.max_agents',?,'$.lean_slots',?)", (model, lean)
                )

        def until(predicate):
            deadline = time.monotonic() + 6
            while time.monotonic() < deadline:
                if predicate():
                    return
                time.sleep(0.02)
            self.fail(str(self.runner._resources()))

        stopped, release = Event(), Event()
        self.on_reply = lambda client: release.wait(15)
        with ThreadPoolExecutor(10) as pool:
            observer = pool.submit(self.runner._observe, stopped)
            calls = [pool.submit(self.ask, key) for key in "abcdefghi"]
            try:
                until(lambda: self.agents.snapshot()["running"] == 4)
                resize(8, 3)
                until(lambda: self.agents.snapshot()["running"] == 8)
                resize(1, 1)
                path = self.db.path / "resources.json"
                until(lambda: path.exists() and json.loads(path.read_text())["lean"]["limit"] == 1)
                current = self.runner._resources()
                self.assertEqual(current["model"]["limit"], 1)
                self.assertEqual(current["model"]["running"], 8)
                self.assertEqual(current["model"]["waiting"], 1)
                self.assertEqual(self.view()["turns"], 8)
            finally:
                release.set()
                stopped.set()
            observer.result(timeout=5)
            for future in calls:
                future.result(timeout=6)
        self.assertEqual(self.view()["turns"], 9)
        self.assertEqual(self.agents.snapshot()["running"], 0)
        self.assertEqual(self.agents.snapshot()["waiting"], 0)

    def test_refresh_holds_no_lease(self):
        budget.update(self.db, dict(min_remaining_percent=20))

        def check(*args, **kwargs):
            self.assertFalse(self.agents.active)
            self.assertEqual(self.agents.snapshot()["running"], 0)
            return windows(70)

        self.read.side_effect = check
        self.ask("cost")
        self.assertEqual(self.view()["turns"], 1)
        self.assertEqual(len([e for e in self.db.events() if e["kind"] == "task_queued"]), 1)

    def test_last_estimated_turn_serializes_without_a_debit(self):
        budget.update(self.db, dict(max_tokens=25))
        self.ask("a", 10)
        self.db.begin_turn("manager:b", "plan")
        with self.assertRaises(budget.AwaitResponse):
            self.db.begin_turn("manager:c", "plan")
        self.assertEqual(self.view()["turns"], 2)
        self.db.event("token_usage", "manager:b", thread_id="other", total=10)
        self.db.end_turn("manager:b", 1, True)
        self.ask("c", 5)
        self.assertEqual(self.view()["tokens"], 25)

    def test_managers_and_provers_share_the_last_two_responses(self):
        budget.update(self.db, dict(max_responses=2))
        ready, finish = Barrier(3), Event()

        def hold(client):
            ready.wait(5)
            self.assertTrue(finish.wait(5))

        self.on_reply = hold
        with ThreadPoolExecutor(4) as pool:
            calls = [pool.submit(self.ask, key, 10, key in "bd") for key in "abcd"]
            try:
                ready.wait(5)
                view = self.view()
                self.assertEqual((view["in_flight"], view["turns"], view["responses"]), (2, 2, 0))
                self.assertEqual(view["tokens"], 20)
            finally:
                finish.set()
            failures = [task.exception(timeout=6) for task in calls]
        self.assertCountEqual([type(e) for e in failures if e], [BudgetExhausted] * 2)
        self.assertEqual(self.calls.call_count, 2)
        view = self.view()
        self.assertEqual((view["responses"], view["in_flight"], view["hit"]), (2, 0, ["max_responses"]))
        self.assertFalse(self.agents.active)
        self.assertFalse(self.agents.waiting)

    def test_live_token_reduction_keeps_an_admitted_reply_and_blocks_new_calls(self):
        budget.update(self.db, dict(max_tokens=100))
        started, finish = Event(), Event()

        def hold(client):
            if client._turn == "turn-16":
                started.set()
                self.assertTrue(finish.wait(5))

        self.on_reply = hold
        with ThreadPoolExecutor(1) as pool:
            admitted = pool.submit(self.ask, "a", 16)
            try:
                self.assertTrue(started.wait(5))
                budget.update(self.db, dict(max_tokens=16))
                with self.assertRaises(BudgetExhausted):
                    self.ask("b")
            finally:
                finish.set()
            self.assertEqual(admitted.result(timeout=6), {"reply": "16"})
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["tokens"]), (1, 1, 16))

    def test_retry_releases_the_reservation_but_keeps_spent_tokens(self):
        budget.update(self.db, dict(max_responses=1, max_tokens=100))

        def transient(client):
            if self.calls.call_count == 1:
                raise CodexError("offline", "api_connection")
            client._event("token_usage", total=24, last=2)

        self.on_reply = transient
        self.assertEqual(self.ask("a", 15), {"reply": "15"})
        with self.assertRaises(BudgetExhausted):
            self.ask("b")
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["tokens"]), (2, 1, 24))
        self.assertTrue(view["token_complete"])
        self.assertEqual([e["success"] for e in self.events("model_result")], [False, True])

    def test_waiting_prover_uses_a_response_released_by_a_failing_manager(self):
        budget.update(self.db, dict(max_responses=1))
        started, waiting = Event(), Event()
        begin = self.db.begin_turn

        def observe(*args, **kwargs):
            try:
                return begin(*args, **kwargs)
            except budget.AwaitResponse:
                waiting.set()
                raise

        def finish(client):
            if client._turn == "turn-10":
                started.set()
                self.assertTrue(waiting.wait(5))
                raise CodexError("rejected", "invalid_request")

        self.on_reply = finish
        with patch.object(self.db, "begin_turn", observe), ThreadPoolExecutor(2) as pool:
            manager = pool.submit(self.ask, "a")
            self.assertTrue(started.wait(5))
            prover = pool.submit(self.ask, "b", 15, True)
            with self.assertRaises(CodexError):
                manager.result(timeout=6)
            self.assertEqual(prover.result(timeout=6), {"reply": "15"})
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["tokens"]), (2, 1, 25))

    def test_manual_chat_advances_the_thread_baseline_without_using_automatic_budget(self):
        budget.update(self.db, dict(max_tokens=25, max_responses=2))
        name = self.agents.contact
        self.agents.turn(name, "plan", ("15", {}))
        self.agents.turn(name, "chat", ("90", {}), chat=True)
        self.agents.turn(name, "plan", ("100", {}))
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["tokens"]), (2, 2, 25))
        self.assertCountEqual(view["hit"], ["max_tokens", "max_responses"])
        self.assertEqual(len(self.events("chat_request")), 1)

    def test_budget_stop_finishes_the_queued_task_as_paused(self):
        budget.update(self.db, dict(max_turns=1))
        self.ask("a")
        with self.assertRaises(BudgetExhausted):
            with self.runner._task("manager:a", "plan", "plan:a", "a"):
                self.ask("a")
        event = self.events("task_finished")[-1]
        self.assertEqual(event["status"], "paused")
        self.assertEqual(event["reason"], self.view()["reason"])
        self.assertEqual(self.calls.call_count, 1)
        with self.assertRaises(CodexError):
            with self.runner._task("manager:a", "plan", "plan:a", "a"):
                raise CodexError("offline", "api_connection")
        self.assertEqual(self.events("task_finished")[-1]["status"], "failed")

    def test_supervisor_blocks_retry_at_token_cap_then_resumes_the_same_thread(self):
        budget.update(self.db, dict(max_tokens=15, max_responses=1))

        def failed(client):
            raise CodexError("offline", "api_connection")

        def cycle():
            self.ask("a", 15 if self.on_reply else 22)
            raise Halt("completed", "done")

        self.on_reply = failed
        with patch.object(self.runner, "_cycle", side_effect=cycle):
            self.runner.run()
        self.assertEqual(self.db.info()["state"], "paused")
        self.assertEqual(len(self.events("budget_exhausted")), 1)
        self.assertEqual(self.calls.call_count, 1)
        self.assertEqual(self.view()["hit"], ["max_tokens"])
        budget.update(self.db, dict(max_tokens=30))
        self.on_reply = None
        self.start()
        with patch.object(self.runner, "_cycle", side_effect=cycle):
            self.runner.run()
        self.assertEqual(self.db.info()["state"], "completed")
        self.assertEqual(
            self.calls.call_args.kwargs["thread_id"], self.events("thread_started")[0]["thread_id"]
        )
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["tokens"]), (2, 1, 22))

    def test_crashed_request_frees_the_slot_without_inventing_a_token_balance(self):
        budget.update(self.db, dict(max_tokens=100, max_responses=1))
        self.db.begin_turn("manager:a", "plan")
        self.db.event("turn_started", "manager:a", thread_id="lost", turn_id="lost")
        self.start()
        self.assertEqual(self.view()["in_flight"], 0)
        self.assertFalse(self.view()["token_complete"])
        with self.assertRaises(BudgetExhausted):
            self.ask("b")
        self.calls.assert_not_called()
        budget.update(self.db, dict(max_tokens=None))
        self.start()
        self.ask("b")
        view = self.view()
        self.assertEqual((view["turns"], view["responses"], view["in_flight"]), (2, 1, 0))
        self.assertFalse(view["token_complete"])

    def quota_wave(self):
        ready = Barrier(4)

        def work(goal):
            ready.wait(5)
            return self.ask(goal)

        with ThreadPoolExecutor(4) as pool:
            calls = [pool.submit(work, key) for key in "abcd"]
            return [task.exception(timeout=6) for task in calls]

    def test_quota_retries_once_for_all_workers_without_charging_a_turn(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = [CodexTimeout("TEST_SECRET"), windows(21)]
        with patch.object(self.agents, "_backoff") as wait:
            self.assertEqual(self.quota_wave(), [None] * 4)
        wait.assert_called_once_with(1, False)
        self.assertEqual(self.read.call_count, 2)
        self.assertEqual(self.calls.call_count, 4)
        self.assertEqual(self.view()["turns"], 4)
        self.assertEqual(self.events("quota_read_failed")[0]["category"], "timeout")
        self.assertNotIn("TEST_SECRET", str(self.db.events()))

    def test_quota_failure_blocks_the_whole_wave_until_restart(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = [
            CodexTimeout("TEST_SECRET"),
            [],
            CodexError("TEST_SECRET", "transport"),
            windows(80),
        ]
        with patch.object(self.agents, "_backoff") as wait:
            errors = self.quota_wave()
        self.assertTrue(all(isinstance(error, BudgetExhausted) for error in errors), errors)
        self.assertNotIn("TEST_SECRET", str(errors) + str(self.db.events()))
        self.assertIn("已尝试 3 次，Codex 连接中断", str(errors[0]))
        self.assertEqual(self.read.call_count, 3)
        self.assertEqual([call.args[0] for call in wait.call_args_list], [1, 2])
        self.assertEqual(
            [(d["attempt"], d["category"], d["delay_ms"]) for d in self.events("quota_read_failed")],
            [(1, "timeout", 1000), (2, "empty", 2000), (3, "transport", 0)],
        )
        self.calls.assert_not_called()
        self.assertEqual(self.view()["turns"], 0)
        self.start()
        self.ask("a")
        self.assertEqual(self.read.call_count, 4)
        self.assertEqual(self.view()["responses"], 1)

    def test_auth_failure_is_actionable_and_never_retried(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = CodexError("TEST_SECRET", "authentication")
        with self.assertRaisesRegex(BudgetExhausted, "账号验证失败"):
            self.ask("a")
        self.read.assert_called_once_with("offline", home=self.db.home)
        self.calls.assert_not_called()
        self.assertNotIn("TEST_SECRET", str(self.db.events()))

    def test_expired_query_retries_but_never_bypasses_floor(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = [windows(80, reset=1), windows(20)]
        with patch.object(self.agents, "_backoff"), self.assertRaisesRegex(BudgetExhausted, "订阅剩余 20%"):
            self.ask("a")
        self.assertEqual(self.events("quota_read_failed")[0]["category"], "expired")
        self.assertEqual(self.view()["hit"], ["min_remaining_percent"])
        self.calls.assert_not_called()

    def test_notification_before_retry_still_wins_and_does_not_refresh_by_itself(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = [[], windows(80)]

        def notify(delay, chat):
            self.db.event("rate_limits", "manager:b", windows=windows(9))
            self.assertFalse(self.view()["quota_fresh"])

        with (
            patch.object(self.agents, "_backoff", side_effect=notify),
            self.assertRaisesRegex(BudgetExhausted, "订阅剩余 9%"),
        ):
            self.ask("a")
        self.assertEqual(self.read.call_count, 2)
        self.calls.assert_not_called()

    def test_pause_interrupts_quota_backoff_before_another_query(self):
        budget.update(self.db, dict(min_remaining_percent=20))

        def interrupted(executable, *, home):
            self.runner.control.signal.set()
            raise CodexTimeout("offline")

        self.read.side_effect = interrupted
        with self.assertRaises(Halt):
            self.ask("a")
        self.read.assert_called_once_with("offline", home=self.db.home)
        self.calls.assert_not_called()

    def test_cached_quota_expires_at_reset_and_equality_blocks_the_next_request(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        self.read.side_effect = [windows(80, reset=1005), windows(20, reset=2000)]
        now = 1000
        with patch.object(budget, "time", SimpleNamespace(time=lambda: now)):
            self.ask("a")
            self.ask("b")
            self.read.assert_called_once_with("offline", home=self.db.home)
            now = 1005
            with self.assertRaises(BudgetExhausted):
                self.ask("c")
            self.assertEqual(self.view()["hit"], ["min_remaining_percent"])
        self.assertEqual(self.read.call_count, 2)
        self.assertEqual(self.calls.call_count, 2)

    def test_stale_quota_rpc_cannot_undo_a_newer_in_flight_notification(self):
        budget.update(self.db, dict(min_remaining_percent=20))
        active, reading, notified = Event(), Event(), Event()

        def in_flight(client):
            active.set()
            self.assertTrue(reading.wait(5))
            client._event("rate_limits", windows=windows(9))
            notified.set()

        def read(executable, *, home):
            if self.read.call_count > 1:
                reading.set()
                self.assertTrue(notified.wait(5))
            return windows(80)

        self.on_reply = in_flight
        self.read.side_effect = read
        now = 1000
        with patch.object(budget, "time", SimpleNamespace(time=lambda: now)), ThreadPoolExecutor(1) as pool:
            first = pool.submit(self.ask, "a")
            try:
                self.assertTrue(active.wait(5))
                now += budget.QUOTA_TTL + 1
                with self.assertRaises(BudgetExhausted):
                    self.ask("b")
            finally:
                reading.set()
            self.assertEqual(first.result(timeout=6), {"reply": "10"})
            self.assertEqual(self.view()["windows"][0]["remaining"], 9)
        self.assertEqual(self.calls.call_count, 1)
