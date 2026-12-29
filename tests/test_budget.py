"""Budget invariants, including real supervisor restarts with a local stdio peer."""

from pathlib import Path
import json
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

from cases.prepare import prepare
from tenon_runtime import budget
from tenon_runtime.state import BudgetExhausted, Journal, RunError

if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


if __package__:
    from .test_runtime import CLI, PEER
else:
    from test_runtime import CLI, PEER


class BudgetTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()
        self.db = Journal.new(self.home)
        self.db.init(SimpleNamespace(goal="goal"), "input", {"max_turns": 60})

    def view(self):
        with self.db.connect() as conn:
            return budget.snapshot(conn)

    def test_strict_settings_versions_and_ledger(self):
        for k, v in (
            ("max_responses", 1.1),
            ("max_turns", None),
            ("max_tokens", False),
            ("max_tokens", 2**53),
            ("min_remaining_percent", 101),
            ("codex", "other"),
        ):
            with self.assertRaises(RunError):
                budget.update(self.db, {k: v})
        self.assertEqual(self.view()["version"], 0)
        first = budget.update(self.db, dict(max_tokens=99), expected_version=0, channel="monitor")
        self.db.start(extra_turns=1)
        with self.assertRaises(budget.BudgetConflict):
            budget.update(self.db, dict(max_responses=1), expected_version=first["version"])
        updates = [e["data"] for e in self.db.events() if e["kind"] == "budget_changed"]
        self.assertEqual(len(updates), 1)
        self.assertEqual((updates[0]["actor"], updates[0]["channel"]), ("local", "monitor"))
        self.assertEqual(self.view()["max_turns"], 61)
        self.assertIsNone(self.view()["max_responses"])

    def test_corrupt_or_incomplete_cost_does_not_authorize_a_call(self):
        budget.update(self.db, dict(max_tokens=300))
        self.db.begin_turn("manager", "plan")
        self.db.end_turn("manager", 50, True)
        self.assertIsNone(self.view()["tokens"])
        with self.assertRaises(BudgetExhausted):
            self.db.begin_turn("manager", "plan")
        budget.update(self.db, dict(max_tokens=None))
        self.db.begin_turn("manager", "plan")
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config,'$.meter.responses',-3)")
        with self.assertRaises(RunError):
            self.db.begin_turn("prover:other", "other")

    def test_same_window_notifications_cannot_refund_spending(self):
        def notify(name, remaining):
            self.db.event(
                "rate_limits", "manager", windows=[dict(name=name, remaining=remaining, resets_at=4000000000)]
            )

        notify("primary", 13)
        notify("secondary", 75)
        notify("primary", 30)
        self.assertEqual([w["remaining"] for w in self.view()["windows"]], [13, 75])

    def test_cli_pause_resume_all_limits_and_reconcile_with_log(self):
        # Real subprocess, no account access. Per-thread totals survive worker teardown.
        source = self.home / "case"
        prepare("nat", source)
        peer = self.home / "peer"
        fake = PEER.replace(
            '    elif name == "config/read":',
            """
    elif name == "account/rateLimits/read":
        result = {"rateLimits":{"primary":{"usedPercent":20}, "secondary":{"usedPercent":70}}}
    elif name == "config/read":""",
        ).replace(
            "        item = {",
            """
        total = len((cwd / "inputs").read_text().splitlines()) * 100
        # Fixed tasks now skip planning. Read the draft before attempting
        # the proof so both limits interrupt genuine multi-turn work.
        if total == 100 and "proof" in fields:
            val["proof"] = {"kind":"proof.read"}
        emit(method="thread/tokenUsage/updated", params={"threadId":tid, "turnId":uid,
            "tokenUsage":{"total":{"totalTokens":total}}})
        item = {""",
        )
        peer.write_text(PREAMBLE + fake)
        peer.chmod(0o700)

        def cli(*args):
            p = subprocess.run(
                [sys.executable, CLI, "--home", self.home, "--json", *args],
                text=True,
                capture_output=True,
                timeout=60,
            )
            self.assertIn(p.returncode, (0, 1, 3), p.stderr + p.stdout)
            return json.loads(p.stdout)

        result = cli(
            "start",
            "--case",
            source,
            "--codex",
            peer,
            "--max-agents",
            "4",
            "--wait",
            "--min-remaining-percent",
            "30",
            "--max-responses",
            "1",
            "--max-tokens",
            "200",
        )
        run = ("--run", result["id"])
        self.assertEqual(result["state"], "paused")
        self.assertEqual(cli("budget", *run)["turns"], 0)
        for settings, hit in (
            (["--min-remaining-percent", "10"], "max_responses"),
            (["--max-responses", "8"], "max_tokens"),
        ):
            cli("budget", *run, *settings)
            self.assertEqual(cli("resume", *run, "--wait")["state"], "paused")
            self.assertEqual(cli("budget", *run)["hit"], [hit])
        cli("budget", *run, "--max-tokens", "2000")
        self.assertEqual(cli("resume", *run, "--wait")["state"], "completed")
        view = cli("budget", *run)
        self.assertEqual(view["tokens"], 100 * view["responses"])
        self.assertTrue(view["token_complete"])
        self.assertTrue(cli("doctor", *run)["ok"])
        with Journal.select(self.home, result["id"]).connect(write=True) as conn:
            conn.execute("DELETE FROM budget_threads")
        self.assertFalse(cli("doctor", *run)["ok"])
