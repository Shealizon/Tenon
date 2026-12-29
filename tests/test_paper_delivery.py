"""Synthetic request delivery. No project, real transport, credentials or model."""

from contextlib import nullcontext
import json
from pathlib import Path
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import runtime as rt, source


def noop(*args, **kw):
    pass


class Interrupted(Exception):
    pass


class PaperDeliveryTests(unittest.TestCase):
    def setUp(self):
        self.doc = source._Document("A\nneutral\n")
        self.path = SimpleNamespace(is_file=lambda: True, is_symlink=lambda: False)
        self.thread, self.model, self.name = "T", "local", "manager:q"
        self.level, self.flash = 0, False
        self.hook = self.returned = None
        self.wire = []
        owner = self

        class Capture:
            close = noop

            def __init__(self, directory, *, model, on_event, **kw):
                self.cwd, self.model, self.emit = directory, model, on_event

            def turn(self, text, schema, *, thread_id, **kw):
                owner.wire.append(owner.paper(text))
                hook, owner.hook = owner.hook, None
                if hook:
                    hook(self, kw)
                return owner.returned or thread_id or "T", {"message": "neutral"}

        for mock in (
            patch.object(rt, "Codex", Capture), patch.object(rt, "private_dir", noop),
            patch.object(rt.connections, "is_api", lambda model: False),
            patch.object(rt.flash, "selected", lambda *a: self.flash),
            patch.object(source, "_document", lambda path: self.doc),
        ):
            mock.start()
            self.addCleanup(mock.stop)
        a = self.a = object.__new__(rt.Agents)
        a.db = SimpleNamespace(id="fixture", home=Path("/__absent__"), path=Path("/__absent__"),
                               end_turn=noop, event=noop, thread_total=lambda t: 0, reset_task=noop)
        a.__dict__.update(
            config={"codex": "disabled", "timeout": 1}, manager="manager", contact="owner",
            clients={}, manuscripts={}, compacted=set(), format_guidance={}, control=None,
            _success=noop, _preview=noop, _admit=self.admit,
        )

    def admit(self, *args, **kwargs):
        return nullcontext((self.thread, "slot", self.model, "low"))

    def request(self):
        paper = self.a.manuscript(self.name, self.path)
        task = dict(id="q", kind="group", action="compose")
        return rt.manager_request(
            dict(goal="q", ready=[task], state="active"),
            dict(q=dict(task=task, manager=dict(level=self.level))), [], [], [], paper, "", native=True,
        )

    def send(self, request=None, refresh=None):
        return self.a.turn(self.name, "plan", request or self.request(), refresh=refresh or self.request)

    @staticmethod
    def paper(text):
        key = '"manuscript":'
        return json.JSONDecoder().raw_decode(text[text.rindex(key)+len(key):].lstrip())[0]

    def kinds(self):
        for row in self.wire:
            if not row.get("unchanged") and not row.get("outline"):
                self.assertEqual(set(row), {"version", "lines", "source"})
        return ["same" if r.get("unchanged") else "full" if r.get("outline") else "meta" for r in self.wire]

    def test_discarded_request_and_version_not_acknowledged(self):
        self.request()
        self.assertFalse(self.a.manuscripts)
        sent = self.request()
        self.doc = source._Document("B")
        self.request()
        self.send(sent)
        self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "full", "same"])
        self.assertNotEqual(self.wire[0]["version"], self.wire[1]["version"])

    def test_cancel_before_admission_and_failure_after_send(self):
        self.send()
        self.doc = source._Document("B")
        with patch.object(self.a, "_admit", side_effect=Interrupted):
            with self.assertRaises(Interrupted):
                self.send()

        def fail(client, kw):
            raise Interrupted

        self.hook = fail
        with self.assertRaises(Interrupted):
            self.send()
        self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "full", "full", "same"])

    def test_lost_completion_does_not_certify(self):
        with patch.object(self.a.db, "end_turn", side_effect=Interrupted):
            with self.assertRaises(Interrupted):
                self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "full"])

    def test_role_ceiling_and_model_change(self):
        for self.level in (1, 1, 0, 0, 1):
            self.send()
        self.model = "other"
        self.send()
        self.name = "manager:z"
        self.send()
        self.assertEqual(self.kinds(), ["meta", "same", "full", "same", "meta", "meta", "meta"])

    def test_absent_thread_changed_thread_and_unexpected_reply(self):
        for self.thread in (None, "T", "U", None, "T"):
            self.send()
        self.returned = "wrong"
        self.send()
        self.returned = None
        self.send()
        self.assertEqual(self.kinds(), ["full", "same", "full", "full", "same", "same", "full"])

    def test_compaction_during_admission_and_late_refresh(self):
        self.send()

        def delayed(*args, **kw):
            event = self.a.clients[self.name].emit
            for refreshed in (False, False, True):
                event("context_compacted", dict(thread_id="T", refreshed=refreshed))
            return self.admit()

        with patch.object(self.a, "_admit", delayed):
            self.send()
        self.send()
        self.assertIn("outline", self.wire[1])
        self.send()
        self.assertEqual(self.kinds()[-1], "same")

    def test_late_ack_does_not_erase_compaction_or_newer_receipt(self):
        def late(client, kw):
            client.emit("context_compacted", dict(thread_id="T"))
            self.doc = source._Document("B")
            self.send()

        self.hook = late
        self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "full", "same"])
        self.assertEqual(self.wire[2]["version"], self.doc.version)

    def test_compaction_during_reply_and_stale_client_event(self):
        self.hook = lambda c, kw: c.emit("context_compacted", {})
        self.send()
        self.send()
        old = self.a.clients[self.name]
        self.model = "next"
        self.send()
        old.emit("context_compacted", dict(thread_id="T"))
        self.a.clients[self.name].emit("context_compacted", dict(thread_id="other"))
        self.send()
        self.assertEqual(self.kinds(), ["full", "full", "full", "same"])

    def test_failed_refresh_never_reuses_a_marker(self):
        self.send()
        stale = self.request()
        self.thread = None
        with self.assertRaises(rt.RunError):
            self.send(stale, refresh=lambda: stale)
        self.assertEqual(len(self.wire), 1)

    def test_speculative_refresh_cannot_claim_changed_version(self):
        self.flash = True
        self.send()

        def speculative(client, kw):
            self.doc = source._Document("B")
            fresh = kw["snapshot"]()
            self.assertEqual(self.paper(fresh[0])["version"], self.doc.version)

        self.hook = speculative
        self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "same", "full"])

    def test_scope_and_omission_with_correction(self):
        self.a.format_guidance[self.name] = "neutral"
        self.send()
        self.send()
        self.assertEqual(self.kinds(), ["full", "same"])


if __name__ == "__main__":
    unittest.main()
