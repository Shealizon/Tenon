"""In-memory native event ordering. No client startup, project, transport or checker."""

import json
import unittest
from contextlib import ExitStack, nullcontext
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

from tenon_runtime import runtime as rt
from tenon_runtime.codex import Codex

if __package__:
    from . import test_intent_loop as fx
else:
    import test_intent_loop as fx


def noop(*args, **kwargs):
    pass


class InflightTests(unittest.TestCase):
    def drive(self, scenario, *, check=True, kind="proof.edit", expect=2):
        with ExitStack() as stack:
            loop = fx.Loop(stack, "native")
            events, actions, requests = [], [], []
            agents = loop.host.agents = object.__new__(rt.Agents)

            def admit(*args, **kw):
                number = len(actions) + 1
                thread = "A"
                if (scenario == "initial" and number == 1) or (scenario == "fresh" and number == 2):
                    thread = None
                elif scenario == "different" and number >= 2:
                    thread = "B"
                model = "new" if scenario == "model" and number >= 2 else "synthetic"
                return nullcontext((thread, "slot", model, "low"))

            db = SimpleNamespace(
                id="R", home=Path("/__absent__"), path=Path("/__absent__"), thread=noop, end_turn=noop,
                event=lambda k, n, **d: events.append((k, n, d.get("turn_id"))),
            )
            agents.__dict__.update(
                db=db, manager="manager", contact="owner", config={"codex": "synthetic", "timeout": 1},
                control=None, clients={}, format_guidance={}, manuscripts={}, compacted=set(), _success=noop,
                proof_session=lambda *a: nullcontext(), _admit=admit,
            )

            class Script:
                # The real native parser, including early buffering and thread and turn filtering.
                _event = Codex._event
                _rpc = Codex._rpc
                _run_turn = Codex._run_turn
                on_search = None
                close = noop
                _remaining = noop

                def __init__(self, directory, *, on_event, model, **kw):
                    self.cwd, self.on_event, self.model = directory, on_event, model

                def _request(self, method, params):
                    assert method == "turn/start"
                    return 1

                def _receive(self):
                    return next(self.packets)

                def turn(self, prompt, schema, *, thread_id, **kw):
                    n = len(actions) + 1
                    requests.append((prompt, schema))
                    if n > (4 if scenario == "again" else 2):
                        raise fx.StopLoop
                    if n == 1 or (scenario == "again" and n == 3):
                        action = fx.offer(kind=kind, check=check)
                    elif fx.payload(requests[-1]).get("review"):
                        action = fx.confirm(requests[-1], {})
                    else:
                        action = dict(kind="proof.read")
                    actions.append("confirm" if "confirm" in action else action["kind"])
                    self._turn = None
                    self._thread = thread_id or ("A" if n == 1 else "B")
                    if not thread_id or scenario == "resumed":
                        self._event("thread_started" if not thread_id else "thread_resumed")
                    turn = "turn-" + str(n)
                    answer = dict(type="agentMessage", phase="final_answer",
                                  text=json.dumps(dict(proof=action, message="fixture", progress=None)))
                    compact = dict(type="contextCompaction")

                    def item(value, thread=self._thread, tid=turn, method="item/completed"):
                        return dict(method=method, params=dict(threadId=thread, turnId=tid, item=value))

                    packets = [dict(id=1, result=dict(turn=dict(id=turn)))]
                    items = []
                    if scenario == "first" and n == 1:
                        packets.append(item(compact))
                    if n == 2:
                        if scenario == "early":
                            packets.insert(0, item(compact))
                        if scenario in ("before", "again"):
                            packets.append(item(compact))
                        if scenario == "after":
                            packets.extend([item(answer), item(compact)])
                        if scenario == "foreign_thread":
                            packets.append(item(compact, thread="other"))
                        if scenario == "foreign_turn":
                            packets.append(item(compact, tid="prior"))
                        if scenario == "refreshed":
                            self._event("context_compacted", refreshed=True)
                        if scenario == "other_agent":
                            other = agents._client("prover:Z", "slot2", "Z", "synthetic")
                            other.on_event("context_compacted", dict(thread_id="foreign"))
                        if scenario == "final":
                            items = [answer, compact]
                        if scenario == "multiple":
                            packets.append(item(compact))
                            items = [compact, answer, compact]
                    if not items and not (scenario == "after" and n == 2):
                        packets.append(item(answer))
                    packets.append(dict(method="turn/completed", params=dict(
                        threadId=self._thread, turn=dict(id=turn, items=items, status="completed"),
                    )))
                    self.packets = iter(packets)
                    received, reply = self._run_turn(prompt, schema, None, "low")
                    if n == 2 and scenario == "returned_other":
                        received = "unexpected"
                    return received, reply

            stack.enter_context(patch.object(rt, "Codex", Script))
            stack.enter_context(patch.object(rt, "private_dir", noop))
            with self.assertRaises(fx.StopLoop):
                loop.host._propose(fx.JOB.copy())
            self.assertEqual(loop.head()["revision"], expect)
            self.assertEqual(loop.head()["proof"], fx.NEXT if expect == 2 else fx.BODY)
            self.assertEqual(loop.head()["parts"], fx.AUX)
            self.assertFalse(loop.db.sent)
            self.assertEqual(len(loop.checks), int(expect == 2 and check))
            self.assertEqual(len(loop.db.edits("tool_started")), len(loop.checks))
            self.assertEqual(sum(bool(x.get("replacement_confirmed")) for x in loop.db.edits()), expect - 1)
            if expect == 1:
                self.assertEqual([x["outcome"] for x in loop.db.edits()], ["waiting"])
                self.assertFalse(loop.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_bundle_archive'"))
                self.assertFalse(rt.draft_intent.without_offer(requests[-1][1]))
            if scenario == "other_agent":
                self.assertIn("prover:Z", agents.compacted)
            return actions, events, requests

    def test_compaction_in_confirmation_invalidates_before_writer(self):
        for where in ("early", "before", "after", "final", "multiple"):
            for check in (False, True):
                with self.subTest(where=where, check=check):
                    actions, events, requests = self.drive(where, check=check, expect=1)
                    self.assertEqual(actions, ["proof.edit", "confirm"])
                    kinds = [kind for kind, _, turn in events if turn == "turn-2"]
                    self.assertLess(kinds.index("context_compacted"), kinds.index("turn_completed"))
                    self.assertIn("未保存", fx.payload(requests[-1])["error"])

    def test_bundle_cannot_confirm_after_final_compaction(self):
        self.drive("final", kind="edit_bundle", expect=1)

    def test_first_turn_refresh_still_expires(self):
        actions, _, requests = self.drive("first", expect=1)
        self.assertEqual(actions[1], "proof.read")
        self.assertTrue(fx.payload(requests[1])["expired"])

    def test_normal_refreshed_and_other_sessions(self):
        for case in ("ordinary", "refreshed", "foreign_thread", "foreign_turn", "other_agent"):
            with self.subTest(case=case):
                actions, _, _ = self.drive(case)
                self.assertEqual(actions[1], "confirm")

    def test_initial_thread_start_and_same_thread_resume(self):
        for case in ("initial", "resumed"):
            with self.subTest(case=case):
                self.drive(case)

    def test_unrelated_or_fresh_lease_gets_no_offer(self):
        for case in ("fresh", "different", "model"):
            with self.subTest(case=case):
                actions, _, requests = self.drive(case, expect=1)
                self.assertEqual(actions[1], "proof.read")
                self.assertTrue(fx.payload(requests[1])["expired"])
                self.assertFalse(rt.draft_intent.without_offer(requests[1][1]))

    def test_changed_reply_thread_fails_closed(self):
        self.drive("returned_other", expect=1)

    def test_loss_is_not_sticky(self):
        actions, _, requests = self.drive("again")
        self.assertEqual(actions, ["proof.edit", "confirm"] * 2)
        self.assertNotEqual(fx.confirm(requests[1], {}), fx.confirm(requests[3], {}))


if __name__ == "__main__":
    unittest.main()
