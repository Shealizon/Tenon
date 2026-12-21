"""Budget commands on disposable paused runs. No model connections."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from tenon_runtime.cli import parser
from tenon_runtime.report import budget_lines
from tenon_runtime.state import Journal, run_ids


class BudgetCommandTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()

    def cli(self, *args, code=0, plain=False):
        env = dict(os.environ)
        env.pop("TENON_TOKEN_FILE", None)
        path = Path(__file__).resolve().parents[1] / "bin" / "tenon"
        command = [sys.executable, str(path), "--home", self.home]
        if not plain:
            command.append("--json")
        result = subprocess.run([*command, *args], text=True, capture_output=True, env=env, timeout=30)
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        text = result.stdout or result.stderr
        return text if plain else json.loads(text)

    def prepare(self, *args, code=0):
        row = self.cli(
            "start", "--paused", "--problem", "预算测试", "--codex", sys.executable, *args, code=code
        )
        if code == 0:
            self.assertEqual(row["state"], "paused")
            return Journal.select(self.home, row["id"])

    def test_evaluate_on_completion_is_selected_per_project(self):
        self.assertIs(
            self.prepare("--evaluate-on-completion").info()["config"]["evaluate_on_completion"], True
        )
        self.assertIs(self.prepare().info()["config"]["evaluate_on_completion"], False)

    def test_mode_switch_preserves_budgets_and_is_independent_of_strategy(self):
        run = self.prepare(
            "--mode", "economy", "--strategy", "grouped", "--max-agents", "2", "--max-turns", "120"
        )
        self.assertEqual(self.cli("mode")["mode"], "economy")
        initial = run.info()["config"]
        self.assertEqual(self.cli("mode", "--run", run.id, "--mode", "fast")["version"], 1)
        self.assertEqual(run.info()["config"], dict(initial, mode="fast", mode_version=1))
        self.assertEqual(self.cli("mode", "--mode", "fast")["version"], 1)
        self.assertEqual(self.cli("status")["state"], "paused")
        self.assertIn("模式  fast", self.cli("status", plain=True))
        self.cli("budget", "--max-turns", "130")
        self.cli("mode", "--mode", "solve", code=2, plain=True)
        self.assertEqual(self.cli("mode", "--mode", "economy")["mode"], "economy")
        self.assertEqual(run.info()["config"]["max_turns"], 130)
        run.state("stopped")
        self.assertIn("已结束", self.cli("mode", "--mode", "fast", code=2, plain=True))

    def test_legacy_mode_is_projected_only_for_resumable_runs_without_writing_on_read(self):
        run = self.prepare()
        self.assertEqual(run.info()["config"]["mode"], "economy")
        for legacy in (None, "solve"):
            with self.subTest(legacy=legacy):
                with run.connect(write=True) as db:
                    db.execute(
                        "UPDATE run SET state='paused',config=json_patch(config, json_object('mode', ?))",
                        (legacy,),
                    )
                expected = dict(id=run.id, mode="economy", version=0)
                self.assertEqual(self.cli("mode"), expected)
                self.assertEqual(self.cli("mode", "--mode", "economy"), expected)
                self.assertEqual(self.cli("status")["config"]["mode"], "economy")
                self.assertEqual(self.cli("review")["mode"], "economy")
                self.assertEqual(run.info()["config"].get("mode"), legacy)
                run.state("stopped")
                self.assertEqual(self.cli("mode")["mode"], legacy)
                self.assertEqual(self.cli("list")[0]["config"]["mode"], legacy)
                self.assertEqual(self.cli("review")["mode"], legacy)

    def test_monitor_is_read_only_by_default(self):
        args = parser()
        self.assertFalse(args.parse_args(["monitor"]).edit_budget)
        self.assertTrue(args.parse_args(["monitor", "--edit-budget", "--detach"]).edit_budget)

    def test_partial_updates_review_and_disabling_limits(self):
        db = self.prepare("--max-tokens", "123456", "--max-responses", "70", "--min-remaining-percent", "20")
        command = ("budget", "--run", db.id)
        first = self.cli(*command)
        self.assertEqual(
            (first["max_tokens"], first["max_responses"], first["min_remaining_percent"], first["max_turns"]),
            (123456, 70, 20, 60),
        )
        self.assertIn("--max-turns", self.cli(*command, plain=True))
        self.assertEqual(self.cli("review", "--run", db.id)["budget"], first)
        self.assertIn("123,456", (db.path / "review.md").read_text())
        changed = self.cli(*command, "--max-turns", "120", "--max-responses", "50")
        self.assertGreater(changed["version"], first["version"])
        self.assertEqual(changed["max_tokens"], first["max_tokens"])
        self.assertEqual(changed["min_remaining_percent"], first["min_remaining_percent"])
        self.assertEqual(changed["max_responses"], 50)
        cleared = self.cli(
            *command, "--max-tokens", "off", "--max-responses", "off", "--min-remaining-percent", "off"
        )
        self.assertEqual(cleared["max_turns"], 120)
        for key in ("max_tokens", "max_responses", "min_remaining_percent"):
            self.assertIsNone(cleared[key])
        self.assertEqual(self.cli(*command), cleared)
        self.assertEqual(db.info()["state"], "paused")
        self.assertFalse(db.agents())

    def test_invalid_limits_are_atomic_and_identity_cannot_be_overridden(self):
        self.prepare("--min-remaining-percent", "101", code=2)
        self.assertFalse(run_ids(self.home))
        db = self.prepare()
        before = self.cli("budget")
        for args in (
            ("--min-remaining-percent", "0"),
            ("--max-tokens", "-2"),
            ("--max-responses", "0"),
            ("--actor", "owner"),
            ("--role", "owner"),
            ("--token-file", "absent"),
        ):
            with self.subTest(args=args):
                self.cli("budget", "--max-turns", "200", *args, code=2)
                self.assertEqual(self.cli("budget"), before)
        self.assertEqual(db.info()["config"]["max_turns"], 60)

    def test_active_run_can_be_tuned_and_stopped_run_is_read_only(self):
        db = self.prepare()
        with db.lock():
            db.start()
            updated = self.cli("budget", "--max-tokens", "2000")
        self.assertEqual(updated["max_tokens"], 2000)
        self.assertEqual(self.cli("stop")["state"], "stopped")
        self.cli("budget", "--max-tokens", "off", code=2)
        self.assertEqual(self.cli("budget")["max_tokens"], 2000)

    def test_historical_responses_distinguish_missing_token_usage(self):
        db = self.prepare()
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_remove(config,'$.meter','$.charged_turns')")
        for successful in (False, True):
            db.event("model_request", "manager")
            db.event("model_result", "manager", success=successful, duration_ms=20)
        summary = self.cli("review")["budget"]
        self.assertEqual((summary["turns"], summary["responses"]), (2, 1))
        self.assertIsNone(summary["tokens"])
        self.assertIn("未知", self.cli("budget", plain=True))

    def test_partial_usage_and_subscription_windows(self):
        data = dict(
            tokens=None,
            token_complete=False,
            turns=5,
            responses=3,
            max_turns=60,
            max_tokens=None,
            max_responses=None,
            min_remaining_percent=15,
            reason="已到下限",
            quota_fresh=False,
            in_flight=2,
            windows=[
                dict(name="primary", minutes=300, remaining=13),
                dict(name="secondary", minutes=10080, remaining=52),
            ],
        )
        text = "\n".join(budget_lines(data))
        for section in ("未知", "5 小时 13%", "7 天 52%", "下限 15%", "已到下限", "已过期", "2 次请求在途"):
            self.assertIn(section, text)
        data["tokens"] = 1234
        self.assertIn("至少 1,234", "\n".join(budget_lines(data)))
