"""Multi-process checks using a local stdio stand-in, never a real model."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from tenon_runtime import pilot, presets, preset_audit
from tenon_runtime.state import RunError
from tests.test_runtime_codex import _SERVER


if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


class DetachedTests(unittest.TestCase):
    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.home = Path(root.name).resolve()
        self.peer = self.home / "peer"
        self.peer.write_text(
            PREAMBLE
            + _SERVER.replace(
                "def record(obj):",
                'assert Path(os.environ["CODEX_HOME"]) == base / "codex" / "default"\n'
                'assert not {"OPENAI_API_KEY", "CODEX_API_KEY", "DEEPSEEK_API_KEY"} & os.environ.keys()\n'
                "def record(obj):",
            )
            .replace('msg = p["input"][0]["text"]', 'msg = "owner-stream"')
            .replace(
                "time.sleep(.12)",
                "for _ in range(500):\n"
                "                if (base / 'finish').exists(): break\n"
                "                time.sleep(.02)",
            )
            .replace(
                "done(partial+suffix)",
                'done(json.dumps(dict(message="done", action=dict(kind="reply", suggestions=[]))))',
            )
        )
        self.peer.chmod(0o700)
        (self.home / "mode").write_text("")

    def client(self, **request):
        output = subprocess.check_output(
            [
                sys.executable,
                "-c",
                "import json,sys; from tenon_runtime import pilot;"
                "print(json.dumps(pilot.dispatch(sys.argv[1],json.loads(sys.argv[2]))))",
                str(self.home),
                json.dumps(request),
            ],
            cwd=Path(__file__).resolve().parents[1],
            env=dict(
                os.environ,
                TENON_CODEX=str(self.peer),
                CODEX_HOME=str(self.home / "personal"),
                OPENAI_API_KEY="personal",
                CODEX_API_KEY="personal",
                DEEPSEEK_API_KEY="protected",
            ),
            timeout=8,
        )
        return json.loads(output)

    def wait(self, thread, field, expected):
        end = time.monotonic() + 8
        while time.monotonic() < end:
            view = pilot.dispatch(self.home, dict(action="read", thread=thread))
            if view[field] == expected:
                return view
            self.assertFalse(view["error"], view)
            time.sleep(0.02)
        self.fail(view)

    def test_sender_can_exit_while_a_second_client_streams_and_finishes(self):
        thread = self.client(action="send", message="start", request_id="one")["thread"]["id"]
        try:
            view = self.wait(thread, "preview", "第")
            live = self.client(action="read", thread=thread, stream=view["stream"], offset=0)
            self.assertEqual(live["delta"], "第")
            self.assertNotIn("TEST_SECRET", json.dumps(live))
            repeat = self.client(action="send", message="start", request_id="one")
            self.assertEqual(repeat["thread"]["id"], thread)
        finally:
            (self.home / "finish").touch()
        completed = self.wait(thread, "status", "idle")
        self.assertEqual([m["text"] for m in completed["messages"]], ["start", "done"])
        self.assertEqual(completed["settings"]["calls"], 1)

    def test_cancel_from_another_process_releases_lease_without_reply(self):
        thread = self.client(action="send", message="cancel")["thread"]["id"]
        try:
            self.wait(thread, "preview", "第")
            result = self.client(action="cancel", thread=thread)
            self.assertEqual(result["status"], "idle")
            # A canceled model turn must give up its actual slot, not just disappear from the UI.
            from tenon_runtime.background import lease

            end = time.monotonic() + 5
            while time.monotonic() < end:
                with lease(self.home / ".model-slots" / "0") as available:
                    if available is not None:
                        break
                time.sleep(0.05)
            else:
                self.fail("canceled turn still holds the slot")
        finally:
            (self.home / "finish").touch()
        view = self.client(action="read", thread=thread)
        self.assertEqual([m["text"] for m in view["messages"]], ["cancel"])
        self.assertFalse(list((self.home / "pilot").glob("turn_*")))

    def test_interrupted_audit_cannot_restore_a_previous_success(self):
        project = self.home / "src"
        project.mkdir()
        (project / "lakefile.toml").write_text('name = "Main"')
        (project / "Main.lean").write_text("theorem ok : True := by trivial")
        pin = presets.dispatch(self.home, dict(action="import", source="directory", path=str(project)))
        key = dict(id=pin["id"], version=pin["version"])
        digest = preset_audit._digest(preset_audit._item(self.home, key))
        with presets._db(self.home) as db:
            db.execute(
                "INSERT INTO audits(id,version,digest,report) VALUES(?,?,?,?)",
                (*key.values(), digest, json.dumps(dict(state="passed"))),
            )
        held = []

        def hold(entry, data, *, pass_fds):
            held.append(os.dup(pass_fds[0]))
            return os.getpid()

        with patch.object(preset_audit, "spawn", side_effect=hold):
            try:
                ask = dict(action="audit", mode="target", target="ok", **key)
                running = presets.dispatch(self.home, ask)
                self.assertEqual(running["state"], "running")
                self.assertEqual(presets.dispatch(self.home, ask)["receipt"], running["receipt"])
                self.assertEqual(
                    presets.dispatch(self.home, dict(action="audit_status", receipt=1, **key))["state"],
                    "passed",
                )
                with self.assertRaises(RunError):
                    presets.dispatch(self.home, dict(ask, target="other"))
                self.assertEqual(len(held), 1)
            finally:
                for fd in held:
                    os.close(fd)
        latest = presets.dispatch(self.home, dict(action="audit_status", **key))
        self.assertEqual((latest["state"], latest["target"]), ("failed", "ok"))
