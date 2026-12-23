"""No account required. Exercise the real scheduler, child processes and local wire format."""

from concurrent.futures import ThreadPoolExecutor
from http.server import ThreadingHTTPServer
import json
import os
import secrets
import shutil
import subprocess
import sys
import threading
import time
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime import connections, session_keys
from tenon_runtime.codex import CredentialError
from tenon_runtime.runtime import Agents
from tenon_runtime.state import Journal, RunError

if __package__:
    from . import test_connections as peers
else:
    import test_connections as peers


class Peer(peers.LocalPeer):
    def do_POST(self):
        valid = self.headers.get("Authorization") == "Bearer " + self.server.expected
        self.server.valid.append(valid)
        if self.server.barrier:
            self.server.barrier.wait(timeout=10)
        super().do_POST()


class SessionKeys(unittest.TestCase):
    def setUp(self):
        peers.ConnectionTests.setUp(self)
        server = self.peer = ThreadingHTTPServer(("127.0.0.1", 0), Peer)
        server.received, server.valid, server.attempts, server.barrier = [], [], 0, None
        server.expected = self.key = secrets.token_hex(32)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.local.update(storage="session", base_url=f"http://127.0.0.1:{server.server_port}/v1", limit=4)
        self.vault = patch.object(
            connections.credentials, "access", side_effect=AssertionError("vault access")
        )
        self.vault.start()
        self.addCleanup(self.vault.stop)

    def save(self, key=None):
        info = connections.public(self.home)
        prior = next(iter(info["connections"]), self.local)
        row = connections.dispatch(
            self.home, dict(action="save", connection=dict(prior, key=key), version=info["version"])
        )["connections"][0]
        self.route = f"api:{row['id']}:unit"
        self.addCleanup(session_keys.forget, self.home, connections.resolve(self.home, self.route))
        return row

    def assert_private(self, *values):
        for path in self.home.rglob("*"):
            if path.is_file() and not path.is_symlink() and path.stat().st_size < 10_000_000:
                blob = path.read_bytes()
                self.assertFalse(any(value.encode() in blob for value in values), path.name)

    def test_agents_rotate_revoke_and_reconnect(self):
        from types import SimpleNamespace

        self.save(self.key)
        peers.ConnectionTests.defaults(self)
        db = Journal.new(self.home)
        db.init(
            SimpleNamespace(goal="goal"),
            "input",
            dict(
                model=self.route,
                role_models={},
                max_turns=20,
                max_agents=4,
                timeout=20,
                management="layered",
                codex="unused",
            ),
        )
        agents = Agents(db, None, db.info()["config"])
        self.addCleanup(agents.close)

        def ask(i):
            return agents.turn("prover:" + i, i, ("prove", {}), proving=True)

        self.peer.barrier = threading.Barrier(4)
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(ask, "abcd"))
        self.peer.barrier = None
        self.assertEqual(self.peer.valid, [True] * 4)
        original = connections.resolve(self.home, self.route)
        self.peer.expected = secrets.token_hex(24)
        current = self.save(self.peer.expected)
        with self.assertRaises(RunError):
            connections.secret(self.home, original)
        ask("e")
        self.assertEqual(self.peer.valid, [True] * 5)
        result = connections.dispatch(self.home, dict(action="revoke", version=3, id=current["id"]))
        self.assertTrue(result["connections"][0]["revoked"])
        self.assertFalse(result["connections"][0]["has_key"])
        with self.assertRaises(CredentialError):
            ask("f")
        self.assertEqual(len(self.peer.valid), 5)
        self.assertEqual(db.info()["config"]["charged_turns"], 5)
        self.assertTrue(self.save(self.peer.expected)["has_key"])
        ask("g")
        self.assertEqual(self.peer.valid, [True] * 6)
        self.assert_private(self.key, self.peer.expected)

    def test_other_process_revocation_stops_new_requests(self):
        row = self.save(self.key)
        peers.ConnectionTests.defaults(self)
        original = connections.resolve(self.home, self.route)
        result = self.cli("connection", "revoke", "--id", row["id"], "--version", "2")
        self.assertTrue(result["connections"][0]["revoked"])
        with self.assertRaises(RunError):
            connections.secret(self.home, original)
        self.assertFalse(session_keys.available(self.home, original))
        self.assertFalse(self.peer.valid)
        self.assert_private(self.key)

    def test_pilot_handoff_without_panel(self):
        from tenon_runtime import pilot

        self.save(self.key)
        peers.ConnectionTests.defaults(self)
        self.peer.pilot = True
        result = pilot.dispatch(self.home, dict(action="send", message="test", request_id="pilot-once"))
        deadline = time.monotonic() + 12
        while result["status"] != "idle" and not result["error"] and time.monotonic() < deadline:
            time.sleep(0.04)
            result = pilot.dispatch(self.home, dict(action="read", thread=result["thread"]["id"]))
        self.assertFalse(result["error"], result["error"])
        self.assertEqual(self.peer.valid, [True])
        self.assertEqual(result["messages"][-1]["text"], "OK")
        self.assert_private(self.key)

    def test_binding_and_expiry_never_send_anonymous_requests(self):
        row = self.save(self.key)
        c = connections.resolve(self.home, self.route)
        with self.assertRaises(RunError):
            connections.secret(self.home, dict(c, base_url="http://localhost"))
        with self.assertRaises(RunError):
            connections.dispatch(
                self.home, dict(action="save", version=1, connection=dict(row, storage="system"))
            )
        with self.assertRaises(RunError):
            connections.dispatch(self.home, dict(action="authorize", version=1, id=row["id"]))
        self.assertTrue(connections.public(self.home)["connections"][0]["has_key"])
        session_keys.forget(self.home, c)
        self.assertFalse(connections.public(self.home)["connections"][0]["has_key"])
        with self.assertRaisesRegex(RunError, "临时密钥"):
            connections.secret(self.home, c)
        self.assert_private(self.key)

    def test_explicit_revoke_survives_a_denied_system_vault(self):
        self.vault.stop()
        with patch.object(connections, "_vault", side_effect=[None, RunError("denied")]):
            row = connections.dispatch(
                self.home,
                dict(action="save", version=0, connection=dict(self.local, storage="system", key=self.key)),
            )["connections"][0]
            result = connections.dispatch(self.home, dict(action="revoke", version=1, id=row["id"]))
            self.assertTrue(result["remove_failed"])
            self.assertFalse(result["connections"][0]["has_key"])
            with self.assertRaises(RunError):
                connections.secret(self.home, connections.resolve(self.home, f"api:{row['id']}:unit"))

    def cli(self, *args, key=None):
        cmd = [sys.executable, "-X", "utf8", "-m", "tenon_runtime", "--home", str(self.home), "--json"]
        if key:
            cmd.append("--session-key")
        proc = subprocess.run(
            [*cmd, *args],
            input=(key or "") + "\n",
            capture_output=True,
            encoding="utf-8",
            env=dict(os.environ, TENON_CODEX="false", CODEX_HOME=str(self.tmp / "unused")),
            timeout=90,
        )
        self.assertFalse(self.key in proc.stdout + proc.stderr)
        self.assertEqual(proc.returncode, 0, (proc.stderr + proc.stdout)[:650])
        return json.loads(proc.stdout)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_headless_cli_passes_key_to_supervisor_but_not_next_process(self):
        self.save()
        peers.ConnectionTests.defaults(self)
        case = self.tmp / "case"
        prepare("nat", case)
        self.cli("start", "--case", str(case), "--max-agents", "4", "--paused")
        result = self.cli("resume", "--wait", key=self.key)
        self.assertEqual(result["state"], "completed", str(result)[:400])
        self.assertTrue(self.peer.valid and all(self.peer.valid))
        self.assertEqual(self.cli("review")["counts"], dict(accepted=1, rejected=1))
        self.assertFalse(self.cli("connection", "list")["connections"][0]["has_key"])
        self.assert_private(self.key)
