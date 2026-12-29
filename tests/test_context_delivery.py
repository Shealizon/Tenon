"""In-memory interleavings of manuscript delivery and draft confirmation."""

from contextlib import ExitStack, nullcontext
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import runtime as rt, source
from tenon_runtime.codex import _matches

if __package__:
    from . import test_intent_loop as fx, test_paper_delivery as papers
else:
    import test_intent_loop as fx
    import test_paper_delivery as papers


def noop(*args, **kwargs):
    pass


class DeliveryAndIntent(unittest.TestCase):
    def drive(self, case, *, valid=False, check=True):
        with ExitStack() as stack:
            loop = fx.Loop(stack, "native")
            agent = fx.JOB["agent"]
            agents = loop.host.agents = object.__new__(rt.Agents)
            choices, sent = [], []
            path = SimpleNamespace(is_file=lambda: True, is_symlink=lambda: False)
            doc = source._Document("neutral\nline")
            stack.enter_context(patch.object(source, "_document", return_value=doc))

            def paper():
                return rt.owner_request(dict(max_turns=3, max_agents=1), {}, agents.manuscript("owner", path),
                                        None, [], [], "", phase="intake")

            def send_paper():
                agents.turn("owner", "intake", paper(), refresh=paper)

            def replace():
                agents._client(agent, "slot", "T", "different")

            def compact(name, refreshed=False):
                agents.clients[name].event("context_compacted", dict(refreshed=refreshed))

            def admit(name, *args, **kwargs):
                if name == agent and len(choices) == 1 and case == "admission":
                    compact(agent)
                return nullcontext(("O" if name == "owner" else "T", "slot", "synthetic", "low"))

            def finish(name, *args):
                if name == agent and len(choices) == 2:
                    if case == "finish":
                        compact(agent)
                    elif case == "consumed":
                        # A refresh can consume the shared marker, not revive a pending edit.
                        agents.compacted.discard(agent)
                    elif case == "finish_switch":
                        replace()

            def feedback(*args, **kwargs):
                if len(choices) == 2 and case == "feedback":
                    compact(agent)

            loop.host._feedback = feedback
            agents.__dict__.update(
                db=SimpleNamespace(home=Path("/__absent__"), path=Path("/__absent__"), event=noop,
                                   end_turn=finish, id="fixture"),
                manager="manager", contact="owner", config=dict(codex="disabled", timeout=1), control=None,
                clients={}, manuscripts={}, compacted=set(), format_guidance={}, _admit=admit,
                _success=noop, proof_session=lambda name: nullcontext(),
            )

            class Capture:
                close = noop

                def __init__(self, directory, *, on_event, model, **kwargs):
                    self.cwd, self.model, self.event = directory, model, on_event

                def turn(self, text, schema, *, thread_id, **kwargs):
                    self._thread = thread_id
                    if thread_id == "O":
                        key = '"manuscript":'
                        item = json.JSONDecoder().raw_decode(text[text.rindex(key)+len(key):].lstrip())[0]
                        sent.append("same" if item.get("unchanged") else "full")
                        if len(sent) == 2 and case == "proof_loss":
                            compact(agent)
                        return thread_id, {"message": ""}
                    if len(choices) == 2:
                        raise fx.StopLoop
                    if not choices:
                        action = fx.offer(check=check)
                        if case == "first_switch":
                            replace()
                    else:
                        action = (fx.confirm((text, schema), {}) if rt.draft_intent.without_offer(schema)
                                  else dict(kind="proof.read"))
                        if case == "replace":
                            replace()
                            self.event("context_compacted", {})
                        elif case == "thread":
                            self._thread = "Q"
                        elif case == "model":
                            self.model = "new"
                        elif case == "consumed":
                            compact(agent)
                        elif case == "paper_loss":
                            compact("owner")
                        elif case == "refreshed":
                            compact("owner", True)
                            compact(agent, True)
                        send_paper()
                    assert _matches(action, schema["properties"]["proof"])
                    choices.append("confirm" if "confirm" in action else action["kind"])
                    return thread_id, dict(message="neutral", progress=None, proof=action)

            stack.enter_context(patch.object(rt, "Codex", Capture))
            stack.enter_context(patch.object(rt, "private_dir", noop))
            send_paper()
            with self.assertRaises(fx.StopLoop):
                loop.host._propose(fx.JOB.copy())
            send_paper()
            self.assertEqual(sent, ["full", "full" if case == "paper_loss" else "same", "same"])
            self.assertEqual(choices[0], "proof.edit")
            self.assertEqual(choices[1], "proof.read" if case in ("first_switch", "admission") else "confirm")
            self.assertEqual(loop.head()["revision"], 2 if valid else 1)
            self.assertEqual(loop.head()["proof"], fx.NEXT if valid else fx.BODY)
            self.assertEqual(loop.head()["parts"], fx.AUX)
            self.assertEqual(len(loop.checks), int(valid and check))
            self.assertEqual(len(loop.db.edits("tool_started")), int(valid and check))
            self.assertEqual(sum(bool(row.get("replacement_confirmed")) for row in loop.db.edits()), int(valid))
            self.assertFalse(loop.db.sent)

    def test_other_role_and_refreshed_are_independent(self):
        for case in ("normal", "paper_loss", "refreshed"):
            with self.subTest(case=case):
                self.drive(case, valid=True)

    def test_expire_before_exposing_confirmation(self):
        for case in ("first_switch", "admission"):
            with self.subTest(case=case):
                self.drive(case)

    def test_old_reply_cannot_confirm_current_client(self):
        for case in ("replace", "model", "thread", "finish_switch"):
            for check in (False, True):
                with self.subTest(case=case, check=check):
                    self.drive(case, check=check)

    def test_loss_after_client_return_or_during_other_role(self):
        for case in ("finish", "feedback", "proof_loss", "consumed"):
            with self.subTest(case=case):
                self.drive(case)

    def test_superseded_sender_cannot_acknowledge_paper(self):
        case = papers.PaperDeliveryTests()
        self.addCleanup(case.doCleanups)
        case.setUp()
        case.hook = lambda client, kw: case.a._client(case.name, "slot", None, "different")
        case.send()
        case.send()
        case.send()
        self.assertEqual(case.kinds(), ["full", "full", "same"])


if __name__ == "__main__":
    unittest.main()
