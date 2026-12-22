"""Exercise recovery through the actual API adapter, without a network or secrets."""

from contextlib import contextmanager
import json
import time
import unittest
from unittest.mock import patch

from tenon_runtime import api_client, connections, pilot
from tests import test_pilot_api as fixtures


class ReplyRecoveryTests(unittest.TestCase):
    def test_repair_only_the_failed_step(self):
        for mode in ("syntax", "missing", "length", "empty", "twice", "forbidden", "timeout", "auth"):
            with self.subTest(mode=mode), self.fixture() as case:
                calls = []

                def exchange(config, key, path, body, *args):
                    calls.append(body["messages"])
                    part = dict(content=json.dumps(case.reply))
                    reason = "stop"
                    if len(calls) == 1:
                        part["content"] = json.dumps(dict(message="", action=dict(kind="history", query="x")))
                    elif len(calls) == 2 or mode == "twice":
                        part["content"] = '{"message":"secret-marker"'
                        if mode == "timeout":
                            raise pilot.CodexTimeout("secret-marker")
                        if mode == "auth":
                            raise pilot.CodexError("secret-marker", "authentication")
                        if mode == "forbidden":
                            part["tool_calls"] = ["not allowed"]
                        if mode == "missing":
                            part["content"] += "}"
                        if mode == "length":
                            reason = "length"
                        if mode == "empty":
                            part["content"] = ""
                    yield (
                        dict(
                            choices=[dict(message=part, finish_reason=reason)],
                            usage=dict(prompt_tokens=80, completion_tokens=10),
                        ),
                        False,
                    )

                with (
                    patch.object(api_client, "_exchange", exchange),
                    patch.object(pilot, "_history", wraps=pilot._history) as lookup,
                ):
                    answer = case.ask("send", message="提问")
                    for _ in range(300):
                        result = case.ask("read", thread=answer["thread"]["id"])
                        if result["status"] in ("idle", "error"):
                            break
                        time.sleep(0.01)
                self.assertEqual(lookup.call_count, 1)
                terminal = mode in ("timeout", "auth", "forbidden")
                self.assertEqual(len(calls), 2 if terminal else 3)
                if mode == "timeout":
                    self.assertIn("超时", result["error"])
                if mode == "auth":
                    self.assertIn("身份验证", result["error"])
                self.assertEqual(result["status"], "error" if terminal or mode == "twice" else "idle")
                with pilot._store(case.home) as db:
                    diag = list(db.execute("SELECT diagnostic FROM usage ORDER BY id"))
                self.assertEqual(len(diag), len(calls))
                self.assertTrue(diag[1][0])
                self.assertNotIn("secret-marker", str([x[0] for x in diag]) + str(calls) + str(result))
                if len(calls) == 3:
                    self.assertEqual(calls[1][:-1], calls[2][:-1])

    @contextmanager
    def fixture(self):
        case = fixtures.GatewayTests()
        gateway = connections.client
        case.setUp()
        try:
            with (
                patch.object(connections, "client", gateway),
                patch.object(connections, "secret", return_value=""),
            ):
                yield case
        finally:
            case.doCleanups()
