"""Test the optional command without installing a browser or starting a server."""

import json
import os
from contextlib import redirect_stderr, redirect_stdout
from importlib.metadata import PackageNotFoundError
from io import StringIO
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import Mock, patch

from tenon_runtime.cli import main


class PanelEntrypointTests(TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name).resolve()

    def invoke(self, *args):
        output, errors = StringIO(), StringIO()
        with patch.dict(os.environ), redirect_stdout(output), redirect_stderr(errors):
            os.environ.pop("TENON_TOKEN_FILE", None)
            code = main(["--home", str(self.home), "--json", *args])
        return code, output.getvalue(), errors.getvalue()

    @patch("importlib.metadata.distribution", side_effect=PackageNotFoundError("tenon-panel"))
    def test_only_monitor_needs_the_panel(self, distribution):
        code, output, errors = self.invoke("list")
        self.assertEqual((code, json.loads(output), errors), (0, [], ""))
        distribution.assert_not_called()
        code, output, errors = self.invoke("monitor")
        self.assertEqual((code, output), (2, ""))
        self.assertIn("tenon-panel", json.loads(errors)["error"].lower())
        distribution.assert_called_once_with("tenon-panel")

    @patch("importlib.metadata.distribution")
    def test_unrelated_entry_points_are_not_loaded(self, distribution):
        wrong_group = SimpleNamespace(name="monitor", group="console_scripts", load=Mock())
        wrong_name = SimpleNamespace(name="other", group="tenon.commands", load=Mock())
        distribution.return_value.entry_points = [wrong_group, wrong_name]
        code, _, errors = self.invoke("monitor")
        self.assertEqual(code, 2)
        self.assertIn("monitor", json.loads(errors)["error"])
        wrong_group.load.assert_not_called()
        wrong_name.load.assert_not_called()

    @patch("importlib.metadata.distribution")
    def test_registered_handler_receives_the_home_and_panel_options(self, distribution):
        serve = Mock()
        provider = SimpleNamespace(name="monitor", group="tenon.commands", load=Mock(return_value=serve))
        distribution.return_value.entry_points = [provider]
        self.assertEqual(self.invoke("monitor", "--interactive", "--port", "4567"), (0, "", ""))
        serve.assert_called_once()
        home, args = serve.call_args.args
        self.assertEqual(home, self.home)
        self.assertTrue(args.interactive)
        self.assertTrue(args.json)
        self.assertEqual(args.port, 4567)

    @patch("importlib.metadata.distribution")
    def test_bare_tenon_and_desktop(self, distribution):
        desktop = Mock(return_value=0)
        distribution.return_value.entry_points = [
            SimpleNamespace(name="desktop", group="tenon.commands", load=Mock(return_value=desktop))
        ]
        with patch.dict(os.environ):
            os.environ.pop("TENON_TOKEN_FILE", None)
            self.assertEqual(main([]), 0)
            desktop.assert_called_once_with([])
            self.assertEqual(main(["desktop", "--status", "--json"]), 0)
            desktop.assert_called_with(["--status", "--json"])
            os.environ["TENON_TOKEN_FILE"] = "delegated"
            with redirect_stderr(StringIO()):
                self.assertEqual(main([]), 2)
            self.assertEqual(desktop.call_count, 2)
