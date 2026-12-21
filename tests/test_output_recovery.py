"""Offline API calls. Exercise real slots, accounting, resume and the proof queue."""

import json
import unittest
from unittest.mock import patch

from tenon_runtime import api_client as api
from tenon_runtime.codex import CodexError
from tenon_runtime.protocol import obj
from tenon_runtime.runtime import OutputDeferred
from tenon_runtime.state import BudgetExhausted, Halt, encode

if __package__:
    from . import test_mode_policy as policy
else:
    import test_mode_policy as policy


class OutputRecoveryTests(unittest.TestCase):
    reopen = policy.SchedulingJournalTests.reopen

    def setUp(self):
        policy.SchedulingJournalTests.setUp(self)
        self.model = "api:0123456789abcdef:demo"
        (self.db.home / "connections.json").write_text(
            encode(
                dict(
                    version=1,
                    defaults=dict(model=self.model),
                    connections=[
                        dict(
                            id="0123456789abcdef",
                            provider="deepseek",
                            name="Offline",
                            limit=1,
                            key_id=None,
                            base_url="https://example.invalid",
                            models=[
                                dict(model="demo", format="json", efforts=[], input_price=1, output_price=4)
                            ],
                        )
                    ],
                )
            )
        )
        with self.db.connect(write=True) as db:
            config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            config.update(max_agents=1, max_turns=30, model=self.model, mode="economy")
            db.execute("UPDATE run SET config=?", (encode(config),))
        self.sup = self.reopen()
        self.addCleanup(self.sup.agents.close)
        self.sent = []
        self.answers = []
        peer = patch.object(api, "_complete", side_effect=self.complete)
        peer.start()
        self.addCleanup(peer.stop)

    def complete(self, config, key, body, schema, timeout, cancel, usage, *args):
        self.sent.append(body["messages"])
        usage(dict(prompt_tokens=30, completion_tokens=10, prompt_cache_hit_tokens=20))
        return api._result(self.answers.pop(0), schema)

    def turn(self):
        schema = obj(message=str)
        return self.sup.agents.turn(
            "prover:child",
            "child",
            ("short", schema),
            proving=True,
            refresh=lambda: ("full with saved draft", schema),
        )

    def events(self, event):
        return [r["data"] for r in self.db.events(limit=1000) if r["kind"] == event]

    def test_correct_then_rebuild_bills_every_rpc_and_keeps_no_malformed_history(self):
        self.answers = ['{"other":"do not echo"}', "not JSON", '{"message":"recovered"}']
        self.assertEqual(self.turn(), dict(message="recovered"))
        self.assertEqual([e["repair"] for e in self.events("model_retry")], ["correct", "rebuild"])
        self.assertEqual(len(self.events("thread_started")), 2)
        self.assertEqual(len(self.events("thread_resumed")), 1)
        self.assertIn("short", self.sent[1][-1]["content"])
        self.assertNotIn("full with saved draft", self.sent[1][-1]["content"])
        self.assertIn("schema/", self.sent[1][-1]["content"])
        self.assertIn("full with saved draft", self.sent[2][-1]["content"])
        self.assertNotIn("do not echo", str(self.sent) + str(self.db.events()))
        self.assertEqual(self.db.info()["config"]["meter"]["tokens"], 120)
        self.assertFalse(self.events("tool_call"))

    def test_repair_respects_budget(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.max_turns',1)")
        self.answers = ["bad"]
        with self.assertRaises(BudgetExhausted):
            self.turn()
        self.assertEqual(len(self.sent), 1)

    def test_split_preserves_assignments_and_cannot_grant_proof(self):
        self.answers = ["bad"] * 3
        with self.assertRaises(OutputDeferred) as error:
            self.turn()
        self.db.assign([self.assignment])
        before = self.db.pending()
        self.assertTrue(self.sup._recover_output(["child", "problem"], error.exception))
        self.assertEqual(self.db.pending(), before)
        self.assertEqual(self.reopen().individual, {"problem", "child"})
        self.assertFalse(self.events("accepted"))

    def test_unavailable_doctor_does_not_commit_a_decision_or_replan_a_refutation(self):
        self.answers = ["bad"] * 6 + ["bad doctor reply"]
        self.db.assign([dict(self.assignment, agent="prover:child", goal="child")])
        self.sup.project.targets["child"]["refutes"] = "problem"
        for expected in (True, False):
            with self.assertRaises(OutputDeferred) as error:
                self.turn()
            self.assertEqual(self.sup._recover_output(["child"], error.exception), expected)
        self.assertNotIn("replan", self.events("doctor_requested")[0]["allowed"])
        self.assertFalse(self.events("doctor_applied"))
        self.assertEqual(self.events("model_recovery")[-1]["stage"], "pause")

    def test_untrusted_response_never_retried(self):
        bad = CodexError("invalid action", "invalid_output")
        with patch.object(api, "_complete", side_effect=bad) as complete:
            with self.assertRaises(OutputDeferred) as error:
                self.turn()
        self.assertEqual(complete.call_count, 1)
        self.assertFalse(self.sup._recover_output(["child"], error.exception))
        self.assertFalse(self.events("model_retry") or self.events("doctor_requested"))

    def test_provider_limit_keeps_checkpoint_without_retry_or_proof_failure(self):
        with (
            patch.object(self.sup, "_cycle", side_effect=self.turn),
            patch.object(api, "_complete", side_effect=CodexError("HTTP 402", "usage_limit")),
        ):
            self.sup.run()
        self.assertEqual(self.db.info()["state"], "paused")
        self.assertIn("服务商余额", self.db.info()["detail"])
        self.assertEqual(self.events("model_service_paused")[0]["category"], "usage_limit")
        self.assertFalse(self.events("model_retry") or self.events("budget_exhausted"))
        self.assertFalse(self.events("accepted") or self.events("rejected"))

    def test_scheduler_requeues_then_pauses_without_touching_the_lean_gate(self):
        # Keep the only active assignment pinned while the provider fails.
        self.db.assign([dict(self.assignment, agent="prover:child", goal="child")])
        self.answers = ["bad"] * 6 + ['{"decision":"retry_format","message":"one action"}'] + ["bad"] * 3
        with (
            patch.object(self.sup, "_propose", side_effect=lambda job: self.turn()),
            patch.object(self.sup, "_frontier", return_value=(None, dict(ready=[]))),
            patch("tenon_runtime.runtime.layered_frontier", return_value=[]),
            patch.object(self.sup.project, "build", return_value=False),
            patch.object(self.sup.project, "repair_imports", return_value=False),
            patch.object(self.sup.project, "_run"),
            self.assertRaises(Halt) as halt,
        ):
            self.sup._advance()
        self.assertEqual(halt.exception.state, "paused")
        self.assertEqual(len(self.events("doctor_requested")), 1)
        self.assertEqual(
            [e["stage"] for e in self.events("model_recovery")], ["retry", "doctor", "retry", "pause"]
        )
        self.assertEqual(len(self.sent), 10)
        self.assertIn("one action", self.sent[-3][-1]["content"])
        self.assertEqual(self.db.pending()[0]["state"], "assigned")
        self.assertFalse(self.events("accepted") or self.events("rejected") or self.events("conditional"))
