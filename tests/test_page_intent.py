"""Only synthetic memory records and a scripted transport. No project or checker."""
import json
from contextlib import ExitStack, nullcontext
from pathlib import Path
from types import SimpleNamespace as Box
import unittest
from unittest.mock import patch

from tenon_runtime import declarations, runtime as rt
from tenon_runtime.codex import _matches
if __package__:
    from .test_bundle_pages_memory import Memory, NAMES, keep
else:
    from test_bundle_pages_memory import Memory, NAMES, keep


def noop(*args, **kwargs):
    pass


class End(Exception):
    pass


class PageIntent(unittest.TestCase):
    def drive(self, mode):
        f = Memory(body="a" * 24000, parts=[dict(decl=x, body=x) for x in "uv"])
        self.addCleanup(f.mem.close)
        original = f.head()
        agent = "prover:t"
        root = Path("/__absent__")
        f.db.rows, f.db.home, f.db.path, f.db.end_turn = lambda *a: [], root, root, noop
        f.inputs.checked_modules = f.inputs.block_hints = lambda *a, **k: []
        call = f.s.call
        f.s.call = lambda k, **kw: (dict(task=dict(id="t"), target=f.inputs.targets["t"])
                                     if k=="task.context" else call(k, **kw))
        f.s.tools = lambda: [dict(name=n) for n in NAMES]
        host = object.__new__(rt.Supervisor)
        agents = object.__new__(rt.Agents)
        sent, state = [], {}
        offer = dict(kind="proof.edit", proof="z", check=False)
        read = dict(kind="proof.read", view="bundle")
        early = ("new_thread", "empty", "model", "admit", "page_switch", "cleared_switch", "cleared")

        def admit(name, *args, **kwargs):
            thread, model = "T", "synthetic"
            if (mode=="page_switch" and f.s._bundle_page) or (mode in early and f.s._bundle):
                state["expired"] = (f.s._bundle or f.s._bundle_page)[0]
                if mode in ("cleared_switch","cleared"):
                    f.s._forget_bundle()
                    if mode=="cleared_switch":
                        thread = "Q"
                elif mode=="admit":
                    agents.clients[name].emit("context_compacted", {})
                elif mode=="model":
                    model = "other"
                else:
                    thread = None if mode=="empty" else "Q"
            return nullcontext((thread, "slot", model, "low"))

        def feedback(*args, **kw):
            if mode=="feedback" and sent[-1]=="keep":
                agents.clients[agent].emit("context_compacted", {})

        def action(client, text, schema):
            if state.get("done"):
                self.assertIsNone(f.s._bundle_page)
                self.assertIsNone(f.s._bundle)
                raise End
            if "expired" in state:
                self.assertFalse(state["expired"] in text, "old handle in rebuilt request")
                self.assertFalse({"receipt","cursor","confirm"} & {
                    k for opt in schema["anyOf"] for k in opt.get("properties", {})})
                state["done"] = True
                return dict(kind="proof.read")
            if not sent:
                return offer if mode.startswith("offer_") else read
            data = json.loads(text[text.index('{"context"'):])["tool_result"]["result"]
            if "review" in data:
                self.assertIsNone(f.s._bundle)
                self.assertIsNone(f.s._bundle_page)
                state["review"] = data["review"]
                if mode.startswith("offer_"):
                    return read
                state["done"] = True
                args = dict(kind="proof.edit", **data["review"])
                if mode=="keep_as_offer":
                    args["confirm"] = state["receipt"]
                return args
            if data.get("cursor"):
                self.assertNotIn("receipt", data)
                return dict(read, cursor=data["cursor"])
            state["receipt"] = data["receipt"]
            self.assertGreater(data["offset"], 0)
            if mode in ("keep_as_offer","replace"):
                return offer
            state["done"] = True
            args = dict(kind="proof.edit", **keep(data))
            if mode=="offer_as_keep":
                crossed = dict(args, receipt=state["review"]["confirm"])
                self.assertFalse(_matches(crossed, schema))
                with self.assertRaises(rt.RunError):
                    f.s._keep_bundle(keep(crossed))
            elif mode=="offer_replay":
                self.assertFalse(_matches(dict(kind="proof.edit",**state["review"]),schema))
                return dict(kind="proof.read")
            elif mode=="clear":
                f.s._forget_bundle()
            elif mode=="read":
                f.s._model_call("proof.read")
            elif mode=="other":
                with self.assertRaises(rt.RunError):
                    f.s.call("proof.read", task="other")
            elif mode=="scope":
                f.mem.execute("UPDATE jobs SET state='released'")
                f.mem.commit()
            elif mode=="version":
                f.mem.execute("UPDATE drafts SET revision=9")
                f.mem.commit()
            elif mode in ("loss","refreshed"):
                client.emit("context_compacted", dict(refreshed=mode=="refreshed"))
            return args

        class Script:
            close = noop

            def __init__(self, cwd, *, on_event, model, **kwargs):
                self.cwd, self.model, self.emit = cwd, model, on_event

            def turn(self, prompt, schema, *, thread_id, **kwargs):
                self._thread = thread_id or "Q"
                choices = schema["properties"]["proof"]
                body = action(self, prompt, choices)
                assert _matches(body, choices)
                sent.append("keep" if "receipt" in body else body["kind"])
                actual = "unexpected" if mode=="return" and sent[-1]=="keep" else self._thread
                return actual, dict(proof=body, message="ok", progress=None)

        agents.__dict__.update(
            db=f.db, config=dict(codex="disabled",timeout=1), clients={}, format_guidance={}, manuscripts={},
            compacted=set(), control=None, manager="manager", contact="owner", _success=noop, _admit=admit,
            proof_session=lambda *a:nullcontext(),
        )
        host.__dict__.update(
            db=f.db, _session=lambda *a:f.s, agents=agents, queue=Box(
                read=nullcontext, checking=lambda *a, **kw:nullcontext(), forget=noop),
            project=f.inputs, config={}, _pending_reads={}, fixed=set(), scope=None,
            strategy="none", trial=None, layered=False, branch_context=False,
            control=Box(checkpoint=noop), _feedback=feedback, _explore=noop,
        )
        with ExitStack() as stack:
            stack.enter_context(patch.object(rt, "Codex", Script))
            stack.enter_context(patch.object(rt, "private_dir", noop))
            stack.enter_context(patch.object(rt.flash, "selected", return_value=False))
            stack.enter_context(patch.object(rt.role_models, "selected", return_value="synthetic"))
            stack.enter_context(patch.object(declarations, "support_modules", lambda t:t["modules"]))
            with self.assertRaises(End):
                host._propose(dict(goal="t",workspace="w",agent=agent,id=3,instruction="i"))
        self.assertTrue(state["done"])
        self.assertEqual("expired" in state, mode in early)
        handed = mode in ("offer_keep","refreshed")
        wrote = handed or mode=="replace"
        after = f.head()
        self.assertEqual(after["revision"], 9 if mode=="version" else 7+int(wrote))
        self.assertEqual(after["author"], agent if wrote else "other")
        self.assertEqual(after["proof"], "z" if mode=="replace" else original["proof"])
        for k in ("parts","modules","reuse","base"):
            self.assertEqual(original[k],after[k])
        self.assertEqual(f.check.call_count, int(handed))
        self.assertEqual(f.mem.execute("SELECT count(*) FROM events WHERE kind='draft_handoff'").fetchone()[0],
                         int(handed))
        self.assertFalse(any(kw.get("tool")=="proof.submit" for _,kw in f.events))

    def test_distinct_handles_and_ordinary_success(self):
        for mode in ("offer_keep","replace","refreshed","offer_as_keep","offer_replay","keep_as_offer"):
            with self.subTest(mode=mode):
                self.drive(mode)

    def test_refresh_before_sending_any_old_handle(self):
        for mode in ("page_switch","new_thread","empty","model","admit","cleared_switch","cleared"):
            with self.subTest(mode=mode):
                self.drive(mode)

    def test_revoke_before_keep(self):
        for mode in ("loss","return","feedback","clear","read","other","scope","version"):
            with self.subTest(mode=mode):
                self.drive(mode)


if __name__ == "__main__":
    unittest.main()
