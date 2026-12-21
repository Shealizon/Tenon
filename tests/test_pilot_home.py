"""The landing view never calls a real provider or the public arXiv API."""

from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from urllib.parse import parse_qs, urlsplit

from tenon_runtime import commission, documents, pilot, pilot_home
from tenon_runtime.codex import Codex
from tenon_runtime.state import RunError


class HomeTests(TestCase):
    def setUp(self):
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.home = Path(stack.enter_context(TemporaryDirectory())).resolve()
        self.run = commission.create(self.home, dict(problem="测试项目", title="函数估计"))["id"]
        stack.enter_context(patch("tenon_runtime.cli.codex_path", return_value="/mock/codex"))
        self.turn = stack.enter_context(patch.object(Codex, "turn", autospec=True))
        self.turn.return_value = "session", dict(message="先核对常数范围")
        self.web = stack.enter_context(
            patch.object(
                documents,
                "_arxiv",
                return_value=b"""
        <feed><entry><id>https://arxiv.org/abs/2412.01001</id><title>Work on Polytopes</title>
        <published>2024-12-01T12:00Z</published></entry></feed>""",
            )
        )
        self.options = self.ask("settings")["settings"]["homepage"]

    def ask(self, action="homepage", **params):
        return pilot.dispatch(self.home, dict(action=action, projects=[self.run], **params))

    def save(self, **fields):
        return self.ask("settings", connection="codex", homepage={**self.options, **fields})["settings"][
            "homepage"
        ]

    def test_local_defaults_and_consent(self):
        page = self.ask()
        self.assertEqual(page["projects"][0]["id"], self.run)
        self.assertEqual(page["pending"], [])
        self.ask(update="ideas")
        self.ask(update="research")
        for opts in (
            dict(research=True),
            dict(research=True, keywords="/tmp/paper.tex"),
            dict(ideas="yes"),
            dict(daily=0),
            dict(hours=True),
        ):
            with self.assertRaises(RunError):
                self.save(**opts)
        self.web.assert_not_called()
        self.turn.assert_not_called()

    def test_only_public_terms_sorted_recent_first_and_limited_across_settings_edits(self):
        self.save(research=True, keywords="Polytopes, graph theory")
        self.assertEqual(self.ask()["pending"], ["research"])
        self.web.assert_not_called()
        self.ask(update="research", keywords="unauthorized")
        self.assertEqual(self.ask()["research"]["published"], "2024-12-01")
        params = parse_qs(urlsplit(self.web.call_args.args[0]).query)
        self.assertEqual(params["search_query"], ['all:"Polytopes" OR all:"graph theory"'])
        self.assertEqual(params["sortBy"], ["submittedDate"])
        self.ask(update="research")
        self.save()
        self.save(research=True, keywords="Fourier")
        self.ask(update="research")
        self.assertNotIn("research", self.ask())
        self.web.assert_called_once()
        self.turn.assert_not_called()

    def test_suggestion_uses_one_bounded_isolated_turn_without_new_history(self):
        self.save(ideas=True)
        self.assertEqual(self.ask()["pending"], ["ideas"])
        self.turn.assert_not_called()
        self.ask(update="ideas")
        self.assertEqual(self.ask()["ideas"]["text"], "先核对常数范围")
        self.ask(update="ideas")
        self.turn.assert_called_once()
        self.assertIsNone(self.turn.call_args.kwargs["thread_id"])
        self.assertNotIn(self.run, self.turn.call_args.args[1])
        self.assertEqual(self.ask("list")["threads"], [])
        self.assertEqual(self.ask("settings")["settings"]["calls"], 1)
        with patch.object(pilot_home.connections, "active_id", return_value="another"):
            self.assertNotIn("ideas", self.ask())
            with self.assertRaisesRegex(RunError, "连接"):
                self.save(ideas=True)

    def test_revocation_discards_in_flight_results(self):
        self.save(research=True, keywords="Polytopes")

        def revoke(*args, **kwargs):
            self.assertFalse(self.ask()["pending"])
            self.save()
            return self.web.return_value

        self.web.side_effect = revoke
        self.ask(update="research")
        self.assertNotIn("research", self.ask())
        self.save(research=True, keywords="Polytopes")
        self.assertNotIn("research", self.ask())
        self.web.assert_called_once()

    def test_model_honours_pilot_quota_and_rechecks_consent_before_spending(self):
        self.ask("settings", min_remaining_percent=15)
        self.save(ideas=True)
        with patch("tenon_runtime.budget._query_quota", return_value=([dict(remaining=12)], None)):
            self.assertEqual(self.ask(update="ideas"), dict(unavailable="ideas"))
        self.assertNotIn("ideas", self.ask())
        self.assertEqual(self.ask()["pending"], [])
        self.save()
        self.save(ideas=True, daily=2)
        with patch.object(pilot, "check_quota", side_effect=lambda *a, **kw: self.save()):
            self.assertEqual(self.ask(update="ideas"), dict(unavailable="ideas"))
        self.assertEqual(self.ask("settings")["settings"]["calls"], 0)
        self.turn.assert_not_called()
