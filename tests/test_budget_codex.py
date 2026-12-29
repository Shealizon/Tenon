"""Codex usage metering over a local stdio peer, without real model requests."""

import json
from pathlib import Path
import tempfile
from threading import Event
import unittest

from tenon_runtime.codex import Codex, CodexCancelled, CodexError, CodexTimeout, read_rate_limits

if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


if __package__:
    from .test_runtime_codex import _SERVER, SCHEMA
else:
    from test_runtime_codex import _SERVER, SCHEMA


_PEER = (
    _SERVER.replace(
        '    elif method == "config/read":',
        """
    elif method == "account/rateLimits/read":
        if mode == "denied":
            send(id=rid, error={"code":401, "message":"TEST_SECRET"})
            continue
        if mode == "timeout":
            continue
        response = json.loads(mode)
    elif method == "config/read":""",
    )
    .replace(
        '        if msg == "rpc":',
        """
        def usage(total, last, thread=tid, turn=uid):
            send(method="thread/tokenUsage/updated", params=dict(threadId=thread, turnId=turn,
                 tokenUsage=dict(total=dict(totalTokens=total), last=dict(totalTokens=last),
                                 other="TEST_SECRET")))
        def limits(**snapshot):
            send(method="account/rateLimits/updated", params=dict(rateLimits=snapshot))

        usage(999, 30, thread="foreign")
        usage(999, 30, turn="stale")
        usage(10, 7)
        if msg == "resume":
            usage(39, 5)
        if msg == "limits":
            limits(limitId="codex", primary=dict(usedPercent=21, windowDurationMins=300),
                   credits=dict(balance="TEST_SECRET"))
        if msg == "rpc":""",
    )
    .replace(
        '        elif msg == "tool":',
        """
        elif msg == "limits":
            limits(limitId="code_review", primary=dict(usedPercent=100))
            limits(limitId="unknown", secondary=dict(usedPercent=100))
            limits(primary=None, secondary=dict(usedPercent=87, resetsAt=2000000000))
            done('{"reply":"ok"}')
        elif msg == "meter":
            for total in [True, 10, 9, 15, "23", 15, 18, 17, -1, 2**63, None]:
                usage(total, 3)
            notify("thread/tokenUsage/updated", turnId=uid, tokenUsage=dict(last=dict(totalTokens=99)))
            usage(21, "TEST_SECRET")
            done('{"reply":"ok"}')
        elif msg == "tool":""",
    )
    .replace(
        '    elif method == "turn/steer":',
        """
    elif method == "turn/interrupt":
        usage(13, 3)
    elif method == "turn/steer":""",
    )
)


class BudgetCodexTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.peer = self.root / "peer"
        self.peer.write_text(PREAMBLE + _PEER)
        self.peer.chmod(0o700)
        self.mode = self.root / "mode"
        self.mode.write_text("")
        self.events = []

    def client(self):
        return Codex(
            self.root,
            executable=self.peer,
            timeout=3,
            on_event=lambda kind, data: self.events.append((kind, data)),
        )

    def test_thread_totals_across_turns_and_restarts(self):
        with self.client() as client:
            first, _ = client.turn("early", SCHEMA)
            client.turn("meter", SCHEMA, thread_id=first)
            second, _ = client.turn("meter", SCHEMA)
            client.close()
            client.turn("resume", SCHEMA, thread_id=first)
        self.assertEqual(
            [kind for kind, _ in self.events[:4]],
            ["thread_started", "turn_started", "token_usage", "turn_completed"],
        )
        usage = [data for kind, data in self.events if kind == "token_usage"]
        self.assertEqual(
            usage,
            [
                dict(thread_id=first, turn_id="A1", total=10, last=7),
                dict(thread_id=first, turn_id="A2", total=15, last=3),
                dict(thread_id=first, turn_id="A2", total=18, last=3),
                dict(thread_id=first, turn_id="A2", total=21),
                dict(thread_id=second, turn_id="A3", total=10, last=7),
                dict(thread_id=second, turn_id="A3", total=15, last=3),
                dict(thread_id=second, turn_id="A3", total=18, last=3),
                dict(thread_id=second, turn_id="A3", total=21),
                dict(thread_id=first, turn_id="A1", total=39, last=5),
            ],
        )
        self.assertIn(("thread_resumed", dict(thread_id=first)), self.events)
        self.assertNotIn("TEST_SECRET", str(self.events))

    def test_failed_and_interrupted_turns_keep_metered_usage(self):
        with self.client() as client:
            with self.assertRaises(CodexError):
                client.turn("failed", SCHEMA)
            stop = Event()

            def observe(kind, data):
                self.events.append((kind, data))
                if kind == "token_usage":
                    stop.set()

            client.on_event = observe
            with self.assertRaises(CodexCancelled):
                client.turn("wait", SCHEMA, cancel=stop)
        self.assertEqual([data["total"] for kind, data in self.events if kind == "token_usage"], [10, 10, 13])

    def test_sparse_subscription_updates_are_scoped_and_sanitized(self):
        with self.client() as client:
            tid, _ = client.turn("limits", SCHEMA)
        self.assertEqual(
            [data for kind, data in self.events if kind == "rate_limits"],
            [
                dict(
                    thread_id=tid,
                    turn_id="A1",
                    windows=[dict(name="primary", remaining=79, minutes=300, resets_at=None)],
                ),
                dict(
                    thread_id=tid,
                    turn_id="A1",
                    windows=[dict(name="secondary", remaining=13, minutes=None, resets_at=2000000000)],
                ),
            ],
        )
        self.assertNotIn("TEST_SECRET", str(self.events))

    def test_snapshot_only_reads_base_subscription_without_a_thread(self):
        extra = dict(limitId="other", primary=dict(usedPercent=100))
        regular = dict(
            limitId="codex",
            primary=dict(usedPercent=0, windowDurationMins=300),
            secondary=dict(usedPercent=100, resetsAt=2000000000),
            credits=dict(balance="TEST_SECRET"),
        )
        self.mode.write_text(
            json.dumps(
                dict(
                    rateLimits=extra,
                    accountId="TEST_SECRET",
                    rateLimitsByLimitId=dict(other=extra, codex=regular),
                )
            )
        )
        self.assertEqual(
            read_rate_limits(self.peer),
            [
                dict(name="primary", remaining=100, minutes=300, resets_at=None),
                dict(name="secondary", remaining=0, minutes=None, resets_at=2000000000),
            ],
        )
        wire = [json.loads(line) for line in (self.root / "wire").read_text().splitlines()]
        self.assertEqual(
            [p["method"] for p in wire if "method" in p],
            ["initialize", "initialized", "account/rateLimits/read"],
        )
        self.assertEqual(wire[-1]["params"], {"excludeResetCreditDetails": True})

    def test_invalid_or_missing_snapshots_never_invent_balances(self):
        for data in [
            None,
            {},
            dict(limitId="other", primary=dict(usedPercent=50)),
            dict(normalModelSlug="other", primary=dict(usedPercent=50)),
            dict(primary=dict(usedPercent=True), secondary=dict(usedPercent=-1)),
            dict(primary=dict(usedPercent=101), secondary=dict(usedPercent="22")),
        ]:
            self.mode.write_text(json.dumps(dict(rateLimits=data)))
            self.assertEqual(read_rate_limits(self.peer), [])
        self.mode.write_text('{"rateLimits":{"primary":{"usedPercent":12,"resetsAt":false}}}')
        self.assertEqual(
            read_rate_limits(self.peer), [dict(name="primary", remaining=88, minutes=None, resets_at=None)]
        )

    def test_account_errors_are_bounded_and_redacted(self):
        self.mode.write_text("denied")
        with self.assertRaises(CodexError) as caught:
            read_rate_limits(self.peer)
        self.assertEqual(caught.exception.category, "authentication")
        self.assertNotIn("TEST_SECRET", str(caught.exception))
        self.mode.write_text("timeout")
        with self.assertRaises(CodexTimeout):
            read_rate_limits(self.peer, timeout=0.2)
