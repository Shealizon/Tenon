"""Retired home feed cannot schedule model work."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from tenon_runtime import pilot
from tenon_runtime.state import RunError


class HomeTests(TestCase):
    def test_live_elapsed_does_not_add_another_process_clock(self):
        row = dict(pending="turn_" + "a" * 32)
        with (
            TemporaryDirectory() as tmp,
            patch.object(
                pilot,
                "preview",
                return_value=dict(tick=1, activity=[dict(kind="thinking", ms=11200)], elapsed_ms=11200),
            ),
            patch.object(pilot.time, "monotonic", return_value=2486),
        ):
            state = pilot._progress(Path(tmp), row)
            self.assertNotIn("tick", state)
            self.assertEqual(state["activity"][0]["ms"], 11200)
            self.assertEqual(state["elapsed_ms"], 11200)

    def test_no_feed(self):
        with TemporaryDirectory() as tmp, patch("tenon_runtime.codex.Codex.turn") as turn:
            home = Path(tmp).resolve()
            self.assertNotIn("homepage", pilot.dispatch(home, dict(action="settings"))["settings"])
            with self.assertRaises(RunError):
                pilot.dispatch(home, dict(action="homepage", update="ideas"))
            turn.assert_not_called()
