"""Exercise the login protocol through a private stdio peer, never the user's CLI."""

import json
import os
from pathlib import Path
import stat
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import codex_login, connections
from tenon_runtime.codex import Codex, CodexError, profile_path
from tenon_runtime.state import RunError, Journal


# No browser, network, external auth or user profile access.
PEER = r"""
import sys, os, json
from pathlib import Path
profile = Path(os.environ["CODEX_HOME"])
assert 'cli_auth_credentials_store="file"' in sys.argv
assert not any(k in os.environ for k in ('OPENAI_API_KEY','CODEX_API_KEY','OPENAI_BASE_URL'))
def send(x):
    print(json.dumps(x), flush=True)
for line in sys.stdin:
    call = json.loads(line)
    if 'id' not in call:
        continue
    def ok(**kw):
        send(dict(id=call["id"], result=kw))
    method = call["method"]
    if method == "initialize":
        ok()
    elif method == "account/login/start":
        kind = call["params"]["type"]
        auth = 'https://auth.openai.com/test'
        if behavior == "invalid":
            auth = 'https://auth.openai.com@invalid.test'
        if behavior not in ('missing', 'waiting'):
            (profile/'auth.json').write_text('{"tokens":"SAMPLE_ONLY"}')
            (profile/'models_cache.json').write_text('{"models":[]}')
        done = dict(method="account/login/completed", params=dict(
            loginId="session",success=behavior!="rejected",error="SAMPLE_ONLY"))
        if behavior == "early":
            send(done)
        ok(type=kind, loginId='session', authUrl=auth, verificationUrl=auth, userCode='ABCD-1234')
        if behavior not in ("waiting", "early"):
            send(dict(method=done["method"], params=dict(loginId="other",success=False)))
            send(done)
    elif method == "account/read":
        ok(account=dict(type="chatgpt",email="SAMPLE_ONLY"))
    elif method == "model/list":
        assert call["params"]["includeHidden"] is False
        if behavior == "unavailable":
            send(dict(id=call["id"], error={"code": -32601, "message": "SAMPLE_ONLY"}))
        else:
            ok(data=[dict(model="signup-model", description="SAMPLE_ONLY",
                          supportedReasoningEfforts=[dict(reasoningEffort="high"),dict(reasoningEffort="unknown")]),
                     dict(model="hidden-model", hidden=True, supportedReasoningEfforts=[]),
                     dict(model="sk-SAMPLE_ONLY", supportedReasoningEfforts=[])])
    else:
        raise SystemExit(2)
"""


class Account(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name).resolve()
        self.home = root / "home"
        self.local = root / "local"
        self.local.mkdir()
        (self.local / "auth.json").write_text("untouched")
        self.cli = root / "peer"
        self.env = patch.dict(
            os.environ,
            TENON_CODEX=str(self.cli),
            CODEX_HOME=str(self.local),
            OPENAI_API_KEY="SAMPLE_ONLY",
            CODEX_API_KEY="SAMPLE_ONLY",
            OPENAI_BASE_URL="https://invalid.test",
        )
        self.env.start()
        self.addCleanup(self.env.stop)
        self.addCleanup(self.cleanup_login)

    def cleanup_login(self):
        job = codex_login._pending.get(self.home)
        if job:
            self.call("codex_cancel", ticket=job["ticket"])
        self.assertEqual((self.local / "auth.json").read_text(), "untouched")

    def call(self, action, **params):
        view = connections.dispatch(self.home, dict(action=action, **params))
        self.assertNotIn("SAMPLE_ONLY", json.dumps(view))
        return view

    def begin(self, behavior, **params):
        self.cli.write_text(f"#!{sys.executable}\nbehavior={behavior!r}\n" + PEER)
        self.cli.chmod(0o700)
        return self.call("codex_login", version=0, **params)["ticket"]

    def wait(self, ticket, *states):
        end = time.monotonic() + 5
        while time.monotonic() < end:
            view = self.call("codex_status", ticket=ticket)
            if view["status"] in states:
                return view
            time.sleep(0.01)
        self.fail(str(view))

    def test_browser_install_is_private_and_logout_does_not_fallback(self):
        self.assertIsNone(profile_path(self.home))
        self.assertEqual(self.call("list")["codex_login"], "local")
        self.wait(self.begin("early"), "complete")
        folder = profile_path(self.home)
        auth = folder / "auth.json"
        self.assertEqual(stat.S_IMODE(folder.stat().st_mode), 0o700)
        self.assertEqual(stat.S_IMODE(auth.stat().st_mode), 0o600)
        self.assertTrue((folder / "models_cache.json").is_file())
        self.assertNotIn("SAMPLE_ONLY", (self.home / "connections.json").read_text())
        self.assertEqual(self.call("list")["codex_login"], "managed")
        view = self.call("list")
        self.assertEqual(view["codex_efforts"]["signup-model"], ["high"])
        self.assertIn("signup-model", view["choices"])
        self.assertNotIn("hidden-model", view["choices"])
        with Codex(self.home, executable=str(self.cli), home=self.home) as client:
            client._connect()
            self.assertEqual(client._rpc("account/read", {})["account"]["type"], "chatgpt")
        with self.assertRaises(RunError):
            self.call("codex_logout", version=0)
        self.assertTrue(auth.exists())
        self.assertEqual(self.call("codex_logout", version=1)["codex_login"], "signed-out")
        self.assertNotIn("signup-model", self.call("list")["choices"])
        self.assertFalse(auth.exists())
        with self.assertRaisesRegex(RunError, "登录 Codex"):
            with connections.connection_slot(self.home, "gpt-6.3-astra"):
                self.fail("admitted a signed-out account")
        with (
            Codex(self.home, executable=str(self.cli), home=self.home) as client,
            self.assertRaises(CodexError),
        ):
            client._connect()
        self.assertEqual(self.call("codex_local", version=2)["codex_login"], "local")
        self.assertIsNone(profile_path(self.home))

    def test_unavailable_model_catalog_does_not_fail_authorization(self):
        self.wait(self.begin("unavailable", device=True), "complete")
        view = self.call("list")
        self.assertEqual(view["codex_login"], "managed")
        self.assertNotIn("signup-model", view["choices"])

    def test_device_login_can_cancel_and_cannot_be_polled_by_other_ticket(self):
        ticket = self.begin("waiting", device=True)
        self.assertEqual(
            self.wait(ticket, "waiting"),
            dict(status="waiting", code="ABCD-1234", url="https://auth.openai.com/test"),
        )
        with self.assertRaises(RunError):
            self.call("codex_status", ticket="invalid")
        self.call("codex_cancel", ticket=ticket)
        with self.assertRaises(RunError):
            self.call("codex_status", ticket=ticket)
        end = time.monotonic() + 3
        while list((self.home / "codex").glob(".login-*")) and time.monotonic() < end:
            time.sleep(0.01)
        self.assertFalse(list((self.home / "codex").iterdir()))
        self.assertIsNone(profile_path(self.home))

    def test_rejection_invalid_url_and_missing_auth_never_replace_credentials(self):
        for behavior in ("invalid", "rejected", "missing"):
            self.wait(self.begin(behavior), "failed")
            self.assertEqual(self.call("list")["version"], 0)
            self.assertIsNone(profile_path(self.home))

    def test_older_running_supervisor_prevents_account_changes(self):
        db = Journal.new(self.home)
        db.init(SimpleNamespace(goal="case"), "sample", {})
        with db.lock(), self.assertRaisesRegex(RunError, "正在运行"):
            self.begin("waiting")
        self.assertFalse((self.home / "codex").exists())

    def test_credential_write_failure_and_stale_completion(self):
        src = self.home / "codex" / "source"
        src.mkdir(parents=True)
        auth = src / "auth.json"
        auth.write_text("SAMPLE_ONLY")
        with self.assertRaises(RunError):
            codex_login._install(self.home, 2, src)
        self.assertTrue(auth.exists())
        with patch.object(codex_login, "write", side_effect=OSError), self.assertRaises(OSError):
            codex_login._install(self.home, 0, src)
        self.assertFalse(list(self.home.rglob("auth.json")))
        self.assertIsNone(profile_path(self.home))
