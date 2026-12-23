"""Credential lifecycle. macOS integration is opt-in and uses only disposable test items."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import secrets
import socket
import sys
import tempfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import threading
import unittest
from unittest.mock import patch, Mock

from tenon_runtime import connections, credentials
from tenon_runtime.api_client import get_json
from tenon_runtime.state import RunError


class Credentials(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(credentials.invalidate)
        self.home = Path(tmp.name)
        self.local = dict(
            name="unit", models=["sample"], base_url="http://127.0.0.1:12345", provider="openai"
        )

    def call(self, action, version=0, **kwargs):
        return connections.dispatch(self.home, dict(action=action, version=version, **kwargs))

    def create(self):
        row = self.call("save", connection=dict(self.local, key="original-key"))["connections"][0]
        self.model = f"api:{row['id']}:sample"
        return row

    @patch.object(connections, "_vault")
    def test_explicit_authorization_only(self, vault):
        item = self.create()
        vault.reset_mock()
        self.call("list")
        connections.resolve(self.home, self.model)
        with self.assertRaises(RunError):
            self.call("authorize", id=item["id"])
        vault.assert_not_called()
        vault.side_effect = RunError(credentials._DENIED)
        with self.assertRaisesRegex(RunError, "钥匙串未授权"):
            self.call("authorize", 1, id=item["id"])
        self.assertEqual([call.args[1] for call in vault.call_args_list], ["authorize"])
        with patch.object(connections.sys, "platform", "darwin"):
            vault.side_effect = [None, RunError(credentials._DENIED)]
            with self.assertRaisesRegex(RunError, "单次授权"):
                self.call("authorize", 1, id=item["id"])
            vault.side_effect = [None, object()]
            view = self.call("authorize", 1, id=item["id"])
            self.assertEqual(view["version"], 1)
            self.assertNotIn("key_id", json.dumps(view))
            self.assertEqual([call.args[1] for call in vault.call_args_list[-2:]], ["authorize", "get"])

    def test_rotation_and_deletion_failures_are_atomic(self):
        items = {}

        def vault(ref, op, key=None, **kwargs):
            if op == "set":
                items[ref] = key
            if op == "delete":
                if items[ref] == "original-key":
                    raise RunError("无法删除旧密钥")
                del items[ref]

        with patch.object(connections, "_vault", side_effect=vault):
            row = self.create()
            initial = self.call("list")
            with self.assertRaisesRegex(RunError, "无法删除"):
                self.call("save", 1, connection=dict(row, key="replacement-key"))
            with self.assertRaisesRegex(RunError, "无法删除"):
                self.call("delete", 1, id=row["id"])
            self.assertEqual(initial, self.call("list"))
            self.assertEqual(list(items.values()), ["original-key"])
            with patch.object(connections, "write", side_effect=OSError()):
                with self.assertRaises(OSError):
                    self.call("save", 1, connection=dict(row, key="new-key"))
            self.assertEqual(list(items.values()), ["original-key"])

    def test_parallel_denial_only_reads_once(self):
        with patch.object(connections, "_vault"):
            self.create()
        row = connections.resolve(self.home, self.model)

        def attempt(_):
            with self.assertRaisesRegex(RunError, "钥匙串未授权"):
                credentials._keychain(row["key_id"], "get", None, row, self.home)

        with patch.object(credentials, "_start", side_effect=RunError(credentials._DENIED)) as start:
            with ThreadPoolExecutor(4) as pool:
                list(pool.map(attempt, range(4)))
            start.assert_called_once()
            credentials.invalidate(row["key_id"])
            attempt(0)
            self.assertEqual(start.call_count, 2)

    def test_parallel_first_use_and_changed_file(self):
        with patch.object(connections, "_vault"):
            self.create()
        row = connections.resolve(self.home, self.model)
        calls = []

        def fake(req, meta):
            self.assertEqual(req["op"], "get")
            self.assertNotIn("key", req)
            a, b = socket.socketpair()
            self.addCleanup(b.close)
            h = credentials.Handle(Mock(), a, os.fstat(meta.fileno()).st_ino)
            calls.append(h)
            return h

        def get(_):
            return credentials._keychain(row["key_id"], "get", None, row, self.home)

        with patch.object(credentials, "_start", side_effect=fake), ThreadPoolExecutor(4) as pool:
            self.assertEqual(len(set(pool.map(get, range(4)))), 1)
            self.assertEqual(len(calls), 1)
            (self.home / "connections.json").replace(self.home / "old")
            (self.home / "connections.json").write_text('{"connections":[]}')
            with self.assertRaisesRegex(RunError, "未找到"):
                get(0)
            self.assertEqual(calls[0].channel.fileno(), -1)

    @unittest.skipUnless(
        sys.platform == "darwin" and os.getenv("TENON_TEST_KEYCHAIN") == "1",
        "opt in to disposable Keychain test",
    )
    def test_native_loopback(self):
        key = secrets.token_hex(32)
        seen = []

        class Peer(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                seen.append(self.headers.get("Authorization") == "Bearer " + key)
                self.send_response(200)
                self.end_headers()
                self.wfile.write(b'{"data":[]}')

        httpd = ThreadingHTTPServer(("127.0.0.1", 0), Peer)
        self.addCleanup(httpd.server_close)
        threading.Thread(target=httpd.serve_forever, daemon=True).start()
        self.addCleanup(httpd.shutdown)
        row = dict(self.local, base_url=f"http://127.0.0.1:{httpd.server_port}", key=key)
        saved = self.call("save", connection=row)["connections"][0]
        model = f"api:{saved['id']}:sample"

        def query(_):
            config = connections.resolve(self.home, model)
            handle = connections.secret(self.home, config)
            self.assertIsInstance(handle, credentials.Handle)
            self.assertEqual(get_json(config, handle), {"data": []})
            return handle

        def remove():
            rows = self.call("list")
            if rows["connections"]:
                self.call("delete", rows["version"], id=saved["id"])

        self.addCleanup(remove)
        with ThreadPoolExecutor(4) as pool:
            (old,) = set(pool.map(query, range(4)))
            key = secrets.token_hex(32)
            self.call("save", 1, connection=dict(saved, key=key))
            (new,) = set(pool.map(query, range(4)))
            self.assertIsNot(old, new)
            self.assertEqual(seen, [True] * 8)
            self.assertNotIn(key, (self.home / "connections.json").read_text())
            bad = dict(connections.resolve(self.home, model), base_url="http://127.0.0.1:2")
            with self.assertRaises(RunError):
                credentials.access(bad["key_id"], "check", None, bad, self.home)
            self.call("delete", 2, id=saved["id"])
            for handle in (old, new):
                self.assertEqual(handle.channel.fileno(), -1)
                self.assertIsNotNone(handle.process.wait(timeout=5))
            with self.assertRaisesRegex(RunError, "未找到"):
                credentials.access(bad["key_id"], "check", None, row, self.home)
