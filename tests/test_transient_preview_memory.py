"""Only saved supplemental diagnostics can be paged through lean.diagnostics."""
from copy import deepcopy
import unittest

from tenon_runtime import model_view, protocol
from tenon_runtime.state import encode


def synthetic(count=3, width=9000):
    return dict(
        task="sample", revision=3, base="base", input_hash="input", ok=False,
        diagnostics=[dict(severity="error", message="diagnostic", line=1)],
        heartbeat_probe=dict(
            diagnostic_only=True, limit=1000000, status="errors",
            diagnostics=[
                dict(line=i + 2, column=1, end_line=i + 2, end_column=3, message="x" * width)
                for i in range(count)
            ],
        ),
    )


class TemporaryDiagnosticViews(unittest.TestCase):
    def test_no_unavailable_page_when_diagnostics_not_saved(self):
        for count, width in ((3, 9000), (500, 180)):
            raw = synthetic(count, width)
            raw.update(diagnostics_saved=False, notice="Preview only")
            before = deepcopy(raw)
            for view in (raw, model_view.check_view(raw), model_view.check_view(raw, lazy=True)):
                packet = protocol.bounded_result("lean.check", view)
                out = packet["result"]
                summary = out["heartbeat_probe"]
                self.assertFalse(set(summary) & {"read", "cursor", "offset", "first_omitted_offset"})
                self.assertTrue(all(set(row) == {"location", "preview"} for row in summary["preview"]))
                self.assertTrue(summary["preview"])
                self.assertEqual(summary["count"], count)
                self.assertEqual(summary["omitted"], count - len(summary["preview"]))
                self.assertTrue(summary["notice"])
                self.assertIs(out["diagnostics_saved"], False)
                self.assertIs(out["ok"], False)
                self.assertLessEqual(len(encode(out)), 24000)
                self.assertEqual(model_view.probe_view(out), out)
            self.assertEqual(raw, before)

    def test_saved_pages_keep_their_cursor(self):
        raw = synthetic()
        initial = model_view.probe_view(raw)
        for stored in (raw, dict(raw, diagnostics_saved=True)):
            packet = protocol.bounded_result("lean.check", stored)
            summary = packet["result"]["heartbeat_probe"]
            self.assertEqual(summary, initial["heartbeat_probe"])
            self.assertTrue(summary["read"])
            self.assertTrue(model_view.probe_page(stored, summary["cursor"], 0))

    def test_short_transient_check_keeps_its_complete_diagnostic(self):
        raw = dict(synthetic(2, 28), diagnostics_saved=False)
        self.assertEqual(protocol.bounded_result("lean.check", raw)["result"], raw)


if __name__ == "__main__":
    unittest.main()
