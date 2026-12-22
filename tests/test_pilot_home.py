"""Retired home feed cannot schedule model work."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from tenon_runtime import pilot
from tenon_runtime.state import RunError


class HomeTests(TestCase):
    def test_no_feed(self):
        with TemporaryDirectory() as tmp, patch("tenon_runtime.codex.Codex.turn") as turn:
            home = Path(tmp).resolve()
            self.assertNotIn("homepage", pilot.dispatch(home, dict(action="settings"))["settings"])
            with self.assertRaises(RunError):
                pilot.dispatch(home, dict(action="homepage", update="ideas"))
            turn.assert_not_called()
