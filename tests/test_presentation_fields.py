"""Presentation-only transformations of synthetic user data."""

import unittest

from tenon_runtime import pilot_drafts, monitor_data, references
from tenon_runtime.report import delivery_markdown
import json


class PresentationFields(unittest.TestCase):
    def test_preset_title_is_data(self):
        for key in ("α · v2", "v1 · v3 notes", "A · v2 · v3", "Sample"):
            for modern in [True, False]:
                card = dict(params=dict(preset=dict(id="x", version=3)), presetName=key)
                if modern:
                    card["presetVersion"] = 3
                else:
                    card["presetName"] += " · v3"
                self.assertEqual(pilot_drafts._preset_for_editor(card), dict(id="x", version=3, name=key))
        item = {"text": "A · B", "arxiv": "1234.56789"}
        self.assertEqual(references._review_text(item), "A · B\n1234.56789")
        self.assertEqual(item["text"], "A · B")

    def test_budget_and_cli_sections(self):
        change = {"max_tokens": 5000, "max_api_cents": None}
        event = monitor_data._event(dict(kind="budget_changed", data=json.dumps(dict(changes=change))))
        self.assertEqual(event["data"]["changes"], change)
        self.assertEqual(
            event["data"]["detail"].splitlines(), ["Token 上限 5,000", "API 费用上限（分） 关闭"]
        )
        data = dict(
            accepted=False,
            items=[dict(status="blocked", goal="g", statement="u · v", evidence={})],
            scope=dict(request="x · y", owner="Ada · B.", assumptions="无"),
            id="example",
            project="example",
            plan="p",
            goal="g",
        )
        md = delivery_markdown(data)
        self.assertIn("**受阻中**", md)
        self.assertEqual(md.count("·"), 3)
        self.assertIn("Ada · B.", md)
