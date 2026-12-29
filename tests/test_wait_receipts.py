"""Synthetic receipts only. Never initialize a run, ask a model, or open a feedback store."""

from contextlib import nullcontext
import json
import sqlite3
from types import SimpleNamespace as Box
from unittest import TestCase
from unittest.mock import Mock, patch

from tenon_runtime import doctor, idle_retry, runtime, state


class WaitReceipts(TestCase):
    def setUp(self):
        c = self.c = sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory = sqlite3.Row
        c.executescript("""
            CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data);
            CREATE TABLE run(request);
            INSERT INTO run VALUES ('run');
            CREATE TABLE decisions(state);
            CREATE TABLE messages(reply);
            CREATE TABLE jobs(id INTEGER PRIMARY KEY,state,goal,detail);
        """)
        self.db = Box(id="synthetic", home=None, info=lambda: {"config": {}},
                      connect=lambda **kw: c, rows=lambda q, a=(): list(c.execute(q, a)),
                      event=lambda *a, **kw: state.record(c, *a, **kw), pending=lambda: [])
        self.host = Box(db=self.db, agents=Mock(), control=Mock(), _task=lambda *a: nullcontext())

    def diagnose(self, response, stamp="fingerprint", *, apply=True):
        self.host.agents.diagnose.return_value = response
        data = dict(previous=[], allowed=["stop", "replan"], error="blocked", blocked_dependencies=[{}])
        action, text = runtime.Supervisor._doctor_advice(self.host, "g", data, stamp, "version")
        if apply:
            runtime.Supervisor._publish_caller(self.host, "g", [], (action, text, "version", stamp))

    def reports(self):
        return list(doctor._stalls(self.db, "g"))

    def test_invalid_diagnosis_is_neither_a_wait_nor_a_previous_review(self):
        self.diagnose({"decision": "unknown", "message": "invalid payload"})
        self.assertIsNone(idle_retry.current_stop(self.db, "g", 0, "fingerprint", "version"))
        self.diagnose({"decision": "stop", "message": "valid"}, "another")
        bad, valid = self.reports()
        self.assertIn("格式异常", bad["title"])
        self.assertNotIn("invalid payload", str(bad))
        self.assertIn("等待依赖", valid["title"])
        self.assertNotIn("上次调用方", valid["detail"])

    def test_incomplete_invalid_advice_stays_silent_after_read(self):
        self.diagnose(None, apply=False)
        self.assertEqual(self.reports(), [])
        self.diagnose({"decision": "stop", "message": "not called"})
        self.host.agents.diagnose.assert_called_once()
        self.assertIn("格式异常", self.reports()[0]["title"])

    def test_same_words_in_a_valid_response_do_not_change_classification(self):
        self.diagnose({"decision": "stop", "message": "诊断结果无效，保留原失败记录。blocked"})
        self.assertIn("等待依赖", self.reports()[0]["title"])
        self.assertEqual(idle_retry.current_stop(self.db, "g", 0, "fingerprint", "version"), 3)
        self.assertIsNone(idle_retry.current_stop(self.db, "g", 1, "fingerprint", "version"))
        self.assertIsNone(idle_retry.current_stop(self.db, "g", 0, "fingerprint", "old"))

    def test_duplicate_bad_decisions_do_not_mask_valid_stop_on_same_interface(self):
        for response in (None, {"decision": "stop", "message": " "}, {"decision": "stop", "message": "ok"}):
            self.diagnose(response)
        bad, good = self.reports()
        self.assertNotEqual(bad["fingerprint"], good["fingerprint"])
        self.assertIn("格式异常", bad["title"])
        self.assertIn("等待依赖", good["title"])
        self.assertNotIn("上次调用方", good["detail"])
        self.assertEqual(self.reports(), [bad, good])

    def test_explicit_timeout_and_output_failure_are_preserved(self):
        for reason in ("caller_timeout", "invalid_output"):
            self.diagnose(None, reason, apply=False)
            self.db.event("doctor_applied", "doctor:g", goal="g", fingerprint=reason,
                          decision="stop", reason=reason)
        timeout, protocol = self.reports()
        self.assertIn("超时", timeout["title"])
        self.assertIn("模型回复格式异常", protocol["title"])

    def test_wrong_type_or_cancelled_marker_is_not_a_malformed_diagnosis(self):
        self.diagnose(None, apply=False)
        self.db.event("doctor_applied", "doctor:g", goal="g", fingerprint="fingerprint", decision="replan")
        self.db.event("doctor_applied", "doctor:g", goal="g", fingerprint="fingerprint", decision="stop",
                      invalid="true", caller_review=True, dependency_review=True, idle=True)
        self.assertIn("等待依赖", self.reports()[0]["title"])

    def gate(self):
        # Simulate the last scheduler transaction, without creating a journal.
        self.host.layered = True
        self.host.policy = Box(serial=False)
        self.host._check_wait = False
        self.host.queue = Box(commit=nullcontext)
        self.host._brief_cursor = 0
        self.host._review_interrupted = Mock(return_value=False)
        self.host._review_trace = Mock()
        self.host._diagnosis_version = Mock(return_value="version")
        self.host.fixed, self.host.given, self.host._watches = (), (), {}
        self.plan = Box(premises=lambda _: ["leaf"], states={"leaf": "held"},
                        items={"g": {}, "leaf": {"blocked": True}})
        self.host.project = Box(targets={}, frontier=lambda: (self.plan, dict(ready=[], blocked=["leaf"])))
        self.diagnose({"decision": "stop", "message": "wait"})
        self.c.commit()
        self.scope = Box(unresolved={"leaf"}, callers={"g"})
        reports = [Box(public={"source": "leaf"})]
        for name, response in (
            ("blocked.paired_waits", {"g": reports}), ("idle_retry.reviewable", []),
            ("idle_retry.review_scope", self.scope), ("idle_retry.review_fingerprint", "fingerprint"),
            ("stagnation.assess", {"prolonged": False}), ("budget.snapshot", {"reason": None}),
        ):
            p = patch("tenon_runtime." + name, return_value=response)
            p.start()
            self.addCleanup(p.stop)
        return lambda: runtime.Supervisor._return_idle_wait(self.host)

    def opened(self):
        return [json.loads(r["data"]) for r in self.db.rows("SELECT data FROM events WHERE kind='issue_opened'")]

    def test_one_transaction_does_not_reopen_frozen_work_or_repeat(self):
        eligible = self.gate()
        self.assertTrue(eligible())
        self.assertEqual([i["source"] for i in self.opened()], ["leaf"])
        self.assertTrue(self.plan.items["leaf"]["blocked"])
        self.db.event("issue_handled", "manager:g", goal="g", source="leaf")
        self.assertFalse(eligible())
        self.assertEqual(len(self.opened()), 1)
        self.host.agents.diagnose.assert_called_once()

    def test_missing_receipt_external_hold_and_concurrent_message_are_protected(self):
        eligible = self.gate()
        self.plan.premises = lambda _: ["leaf", "extra"]
        self.plan.states["extra"] = "held"
        self.assertFalse(eligible())
        self.plan.premises = lambda _: ["leaf"]
        self.db.event("progress_report", "manager:leaf", obstacle="resource")
        self.assertFalse(eligible())
        self.db.event("progress_report", "manager:leaf", obstacle="")
        self.c.execute("INSERT INTO messages VALUES (NULL)")
        self.assertFalse(eligible())
        self.c.execute("UPDATE messages SET reply=1")
        with patch("tenon_runtime.stagnation.assess", return_value=dict(prolonged=True)):
            self.assertFalse(eligible())
        self.assertEqual(self.opened(), [])
        self.assertTrue(eligible())

    def test_expired_inputs_and_budget_cannot_publish(self):
        eligible = self.gate()
        with patch("tenon_runtime.budget.snapshot", return_value=dict(reason="exhausted")):
            with self.assertRaises(state.BudgetExhausted):
                eligible()
        self.host._diagnosis_version.side_effect = lambda *a, **kw: (
            self.db.event("control", "user") or "version"
        )
        self.assertFalse(eligible())
        self.assertEqual(self.opened(), [])
