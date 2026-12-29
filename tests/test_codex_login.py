"""Exercise the login protocol through a private stdio peer, never the user's CLI."""

import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import codex_login, connections
from tenon_runtime.codex import Codex, CodexError, checked_profile, profile_path
from tenon_runtime.state import RunError, Journal


# No browser, network, external auth or user profile access.
if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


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
        ok(account=dict(type="chatgpt", email=None if behavior == "unknown" else "SAMPLE_ONLY@example.test",
                        workspaceName="B" if behavior == "other" else None))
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
        self.cli.write_text(PREAMBLE + f"behavior={behavior!r}\n" + PEER)
        self.cli.chmod(0o700)
        return self.call("codex_login", version=self.call("list")["version"], **params)["ticket"]

    def wait(self, ticket, *states):
        end = time.monotonic() + 5
        while time.monotonic() < end:
            view = self.call("codex_status", ticket=ticket)
            if view["status"] in states:
                return view
            time.sleep(0.01)
        self.fail(str(view))

    def test_browser_install_is_private_and_logout_does_not_fallback(self):
        self.assertEqual(profile_path(self.home), self.home / "codex" / "default")
        self.assertEqual(self.call("list")["codex_login"], "signed-out")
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
        with self.assertRaises(RunError):
            self.call("codex_local", version=2)
        self.assertEqual(profile_path(self.home), self.home / "codex" / "default")

    def test_unavailable_model_catalog_does_not_fail_authorization(self):
        self.wait(self.begin("unavailable", device=True), "complete")
        view = self.call("list")
        self.assertEqual(view["codex_login"], "managed")
        self.assertNotIn("signup-model", view["choices"])

    def test_fresh_headless_cli_login(self):
        self.cli.write_text(PREAMBLE + "behavior='early'\n" + PEER)
        self.cli.chmod(0o700)

        def invoke(*args):
            result = subprocess.run(
                [
                    sys.executable,
                    "-m",
                    "tenon_runtime",
                    "--home",
                    str(self.home),
                    "--json",
                    "connection",
                    *args,
                ],
                capture_output=True,
                text=True,
                timeout=10,
                check=True,
            )
            self.assertNotIn("SAMPLE_ONLY", result.stdout + result.stderr)
            return json.loads(result.stdout)

        self.assertEqual(invoke("list")["codex_login"], "signed-out")
        self.assertEqual(invoke("login", "codex"), {"status": "complete"})
        self.assertEqual(invoke("list")["codex_login"], "managed")
        self.assertEqual(invoke("refresh")["codex_choices"], ["signup-model"])
        self.assertEqual(checked_profile(self.home).parent, self.home / "codex")
        self.assertEqual(list(self.local.iterdir()), [self.local / "auth.json"])

    def test_catalog_refresh_preserves_pinned_roles_and_never_rewrites_unchanged_results(self):
        self.wait(self.begin("early"), "complete")
        before = self.call(
            "defaults",
            version=1,
            defaults=dict(model="signup-model", roles={"pilot": "signup-model"}, efforts={"pilot": "high"}),
        )
        # A newer CLI reports numeric identities as well as the old email.
        self.cli.write_text(
            self.cli.read_text()
            .replace("signup-model", "new-model")
            .replace("ok(account=", 'ok(userId="user",workspaceRouting={"chatgptAccountId":"org"},account=')
        )
        view = self.call("codex_refresh", version=before["version"])
        self.assertEqual(view["codex_choices"], ["new-model"])
        self.assertEqual(view["defaults"], before["defaults"])
        self.assertEqual(view["codex_efforts"], {"new-model": ["high"]})
        with patch.object(codex_login, "write") as save:
            self.assertEqual(self.call("codex_refresh"), view)
            save.assert_not_called()

    def test_catalog_failure_rejected_account_and_stale_results_never_replace_good_list(self):
        with patch.object(codex_login, "Codex") as cli:
            with self.assertRaisesRegex(RunError, "请先登录"):
                self.call("codex_refresh")
            cli.assert_not_called()
        self.wait(self.begin("early"), "complete")
        path = self.home / "connections.json"
        original = path.read_bytes()
        for behavior in ("unavailable", "other", "unknown"):
            self.cli.write_text(PREAMBLE + f"behavior={behavior!r}\n" + PEER)
            with self.assertRaisesRegex(RunError, "已保留原列表"):
                self.call("codex_refresh", version=1)
            self.assertEqual(path.read_bytes(), original)
        self.cli.write_text(PREAMBLE + "behavior='early'\n" + PEER)

        def concurrent_logout(client):
            self.call("codex_logout", version=1)
            return {"late": ["low"]}

        with patch.object(codex_login, "_models", side_effect=concurrent_logout):
            with self.assertRaisesRegex(RunError, "已更新"):
                self.call("codex_refresh", version=1)
        self.assertNotIn("codex_models", connections._read(self.home))
        self.assertEqual(self.call("list")["codex_login"], "signed-out")

    def test_new_catalog_and_default_do_not_rebind_existing_projects_or_conversations(self):
        from tenon_runtime import Workspace, pilot

        self.wait(self.begin("early"), "complete")
        self.call(
            "defaults",
            version=1,
            defaults=dict(model="signup-model", roles={"prover": "signup-model"}, efforts={"prover": "high"}),
        )
        ws = Workspace.open(self.home)
        run = ws.call("project.create", problem="True", system_env="basic", request_id="preserve-original")[
            "id"
        ]
        with pilot._store(self.home) as db:
            thread = pilot._thread(db, "", None, create=True)["id"]
            db.execute(
                "UPDATE threads SET session_model=?,session_effort=?,model_thread=? WHERE id=?",
                ("signup-model", "high", "original-thread", thread),
            )
        self.cli.write_text(self.cli.read_text().replace("signup-model", "new-model"))
        refreshed = ws.call("connection.codex_refresh", version=2)
        ws.call("connection.defaults", version=refreshed["version"], defaults={"model": "new-model"})
        project = ws.call("project.snapshot", run=run)["models"]
        self.assertEqual(project["default"], "signup-model")
        self.assertEqual(project["roles"]["prover"], "signup-model")
        self.assertEqual(project["efforts"]["prover"], "high")
        session = ws.call("pilot.settings", thread=thread)["settings"]
        self.assertEqual((session["session_model"], session["session_effort"]), ("signup-model", "high"))
        with pilot._store(self.home) as db:
            self.assertEqual(pilot._thread(db, "", thread)["model_thread"], "original-thread")
        self.assertEqual(ws.call("pilot.settings")["settings"]["model"], "new-model")

    def test_incomplete_and_cyclic_model_pages_are_not_published(self):
        first = dict(data=[dict(model="first", isDefault=True)], nextCursor="next")
        for last in [first, None, {}, dict(data="bad"), dict(data=[], nextCursor=1)]:
            pages = iter([first, last])
            peer = SimpleNamespace(_deadline=time.monotonic() + 10, _rpc=lambda *args: next(pages))
            self.assertFalse(codex_login._models(peer))
        pages = iter([first, dict(data=[dict(model="second")])])
        result = codex_login._models(peer)
        self.assertEqual(list(result), ["first", "second"])
        self.assertEqual(result.recommended, "first")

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
        self.assertEqual(profile_path(self.home), self.home / "codex" / "default")

    def test_rejection_invalid_url_and_missing_auth_never_replace_credentials(self):
        for behavior in ("invalid", "rejected", "missing"):
            self.wait(self.begin(behavior), "failed")
            self.assertEqual(self.call("list")["version"], 0)
            self.assertEqual(profile_path(self.home), self.home / "codex" / "default")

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
        self.assertEqual(profile_path(self.home), self.home / "codex" / "default")

    def test_login_preserves_context_for_same_identity_and_separates_other_workspaces(self):
        self.wait(self.begin("early"), "complete")
        original = profile_path(self.home)
        history = original / "sessions"
        history.mkdir()
        (history / "rollout.jsonl").write_text("retained")
        self.wait(self.begin("early"), "complete")
        self.assertEqual(checked_profile(self.home), original)
        self.call("codex_logout", version=2)
        self.assertFalse((original / "auth.json").exists())
        self.wait(self.begin("early"), "complete")
        self.assertEqual(checked_profile(self.home), original)
        self.wait(self.begin("other"), "complete")
        other = checked_profile(self.home)
        self.assertNotEqual(other, original)
        self.assertFalse((other / "sessions").exists())
        self.assertFalse((original / "auth.json").exists())
        self.wait(self.begin("early"), "complete")
        self.assertEqual(checked_profile(self.home), original)
        self.assertFalse((other / "auth.json").exists())
        self.assertEqual((history / "rollout.jsonl").read_text(), "retained")
        self.assertNotIn("SAMPLE_ONLY", (self.home / "connections.json").read_text())

    def test_account_ids_distinguish_same_named_workspaces(self):
        data = dict(
            account=dict(type="chatgpt", workspaceName="team"),
            userId="one",
            workspaceRouting=dict(chatgptAccountId="org-a"),
        )
        client = SimpleNamespace(_rpc=lambda *args: data)
        first = codex_login._account_key(client)
        data["account"]["workspaceName"] = "renamed"
        self.assertEqual(first, codex_login._account_key(client))
        data["workspaceRouting"]["chatgptAccountId"] = "org-b"
        self.assertNotEqual(first, codex_login._account_key(client))
        data["userId"] = "two"
        data["workspaceRouting"]["chatgptAccountId"] = "org-a"
        self.assertNotEqual(first, codex_login._account_key(client))

    def test_legacy_profile_is_reused_only_when_matched_by_account_read(self):
        self.wait(self.begin("early"), "complete")
        original = checked_profile(self.home)
        state = connections._read(self.home)
        del state["codex_histories"]
        (self.home / "connections.json").write_text(json.dumps(state))
        self.wait(self.begin("early"), "complete")
        self.assertEqual(checked_profile(self.home), original)
        self.wait(self.begin("unknown"), "complete")
        self.assertNotEqual(checked_profile(self.home), original)
        self.assertFalse((original / "auth.json").exists())

    def test_relogin_write_failure_restores_previous_auth_and_catalog(self):
        self.wait(self.begin("early"), "complete")
        original = checked_profile(self.home)
        (original / "auth.json").write_text("old")
        (original / "models_cache.json").write_text('{"models":[1]}')
        with patch.object(codex_login, "write", side_effect=OSError):
            self.wait(self.begin("early"), "failed")
        self.assertEqual(checked_profile(self.home), original)
        self.assertEqual((original / "auth.json").read_text(), "old")
        self.assertEqual((original / "models_cache.json").read_text(), '{"models":[1]}')
        self.assertFalse(list(self.home.glob(".swap-*")))

    def test_legacy_install_never_uses_inherited_credentials_or_model_catalog(self):
        (self.local / "models_cache.json").write_text('{"models":[{"slug":"personal","visibility":"list"}]}')
        self.assertNotIn("personal", self.call("list")["choices"])
        private = self.home / "codex" / "default"
        self.cli.write_text(
            PREAMBLE + "behavior='test'\n"
            + PEER.replace("def send(x):", f"assert str(profile) == {str(private)!r}\ndef send(x):")
        )
        self.cli.chmod(0o700)
        with (
            patch.dict(os.environ, TENON_HOME=str(self.home)),
            Codex(self.local, executable=str(self.cli)) as client,
        ):
            client._connect()
        self.assertTrue(private.is_dir())
        self.assertFalse((private / "auth.json").exists())
        self.assertEqual(self.call("list")["codex_login"], "signed-out")

    def test_private_profile_rejects_credential_links_to_personal_auth(self):
        private = profile_path(self.home)
        private.mkdir(parents=True)
        auth = private / "auth.json"
        auth.symlink_to(self.local / "auth.json")
        with self.assertRaises(CodexError):
            checked_profile(self.home)
        auth.unlink()
        os.link(self.local / "auth.json", auth)
        with self.assertRaises(CodexError):
            checked_profile(self.home)
        auth.unlink()
        private.rmdir()
        private.symlink_to(self.local, target_is_directory=True)
        with self.assertRaises(CodexError):
            checked_profile(self.home)
