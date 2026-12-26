"""User-wide feedback is opt-in at CLI/desktop startup, isolated in embedded workspaces."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import cli, feedback, pilot_images
from tenon_runtime.state import RunError


RUN = "20260101-120000-1234567890"
OPTIONS = dict(
    run=RUN,
    source="doctor",
    goal="t",
    category="bug",
    priority="P1",
    title="依赖缺失",
    detail="核验失败",
    evidence="事件 13",
    fingerprint="stop:test",
)


class FeedbackCenterTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        self.primary = root / "state" / "tenon"
        self.other = root / "workspace"
        env = patch.dict(
            os.environ, HOME=str(root), XDG_STATE_HOME=str(root / "state"), TENON_HOME=str(self.other)
        )
        env.start()
        self.addCleanup(env.stop)
        for key in ("TENON_FEEDBACK_HOME", "TENON_TOKEN_FILE", "TENON_PRACTICE"):
            os.environ.pop(key, None)

    def invoke(self, *args, home=None, code=0):
        flags = ["--home", str(home)] if home is not None else []
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            self.assertEqual(cli.main(["--json", *flags, "feedback", *args]), code, err.getvalue())
        return json.loads((err if code else out).getvalue())

    def test_cli_shares_database_with_per_workspace_run_identity(self):
        add = (
            "add",
            "--run",
            RUN,
            "--category",
            "bug",
            "--priority",
            "P1",
            "--title",
            "t",
            "--detail",
            "d",
            "--evidence",
            "e",
        )
        primary = self.invoke(*add, home=self.primary)
        other = self.invoke(*add)
        self.assertNotIn("TENON_FEEDBACK_HOME", os.environ)
        self.assertNotIn("workspace", primary)
        self.assertNotEqual(primary["id"], other["id"])
        self.assertEqual(self.invoke(*add, home=self.other), other)
        self.assertFalse((self.other / "feedback").exists())
        self.assertEqual(len(self.invoke("list")), 2)
        self.assertEqual([row["id"] for row in self.invoke("list", "--run", RUN)], [other["id"]])
        self.assertEqual([row["feedback_id"] for row in self.invoke("log", "--run", RUN)], [other["id"]])
        for action in [("show", "1"), ("log", "1"), ("set", "1", "--status", "accepted")]:
            self.assertIn("未找到", self.invoke(*action, "--run", RUN, code=2)["error"])
        self.assertEqual(self.invoke("show", "1"), primary)

    def test_local_and_practice_never_publish(self):
        local = feedback.submit(self.other, **OPTIONS)
        self.assertNotIn("workspace", local)
        self.assertFalse(self.invoke("list"))
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(self.invoke("show", "1"), local)
        feedback.configure()
        with patch.dict(os.environ, TENON_PRACTICE="1"):
            self.assertEqual(feedback.submit(self.other, **OPTIONS), local)
            self.assertEqual(self.invoke("show", "1"), local)
        self.assertFalse(self.invoke("list"))
        self.assertFalse(self.primary.exists())

    def test_concurrent_submissions_do_not_share_assessments_or_followups(self):
        feedback.configure()

        def submit(home):
            return feedback.submit(home, **OPTIONS)

        with ThreadPoolExecutor(max_workers=4) as pool:
            rows = list(pool.map(submit, [self.primary, self.other] * 4))
        self.assertEqual(len({row["id"] for row in rows}), 2)
        self.assertEqual(len(self.invoke("log")), 2)
        for home, row in zip((self.primary, self.other), rows):
            feedback.save_assessment(home, RUN, dict(metrics={}, feedback_ids=[row["id"]]))
        for home, row in zip((self.primary, self.other), rows):
            self.assertEqual(feedback.read_assessment(home, RUN)["feedback_ids"], [row["id"]])
        with patch.object(feedback, "_followup", return_value=[]) as followup:
            self.invoke("show", str(rows[0]["id"]))
            followup.assert_not_called()
            self.invoke("show", str(rows[1]["id"]))
            followup.assert_called_once()

    def screenshot(self, content):
        (self.other / "pilot").mkdir(parents=True, exist_ok=True)
        with patch.object(pilot_images, "_png", return_value=content):
            return pilot_images.attach(self.other, {"images": ["test"]})[0]["image"]

    def test_import_remaps_events_assessments_and_only_confirmed_images(self):
        key = self.screenshot(b"confirmed")
        self.screenshot(b"private")
        first = feedback.submit(self.other, **OPTIONS)
        feedback.update(self.other, first["id"], status="accepted", note="已采纳")
        fields = dict(OPTIONS, source="pilot", images=[key], fingerprint="pilot:test")
        legacy = feedback.submit(self.other, **fields)
        feedback.save_assessment(self.other, RUN, dict(metrics={}, feedback_ids=[1, 2]))
        feedback.configure()
        primary = feedback.submit(self.primary, **OPTIONS)
        self.assertEqual(primary["id"], 1)
        result = self.invoke("import")
        self.assertEqual(result, dict(added=2, existing=0, ids={"1": 2, "2": 3}, assessments=1))
        self.assertEqual(feedback.read_assessment(self.other, RUN)["feedback_ids"], [2, 3])
        self.assertEqual(self.invoke("show", "2")["status"], "accepted")
        self.assertEqual(self.invoke("log", "2")[-1]["note"], "已采纳")
        feedback.update(self.other, 2, run=RUN, status="implemented")
        self.assertEqual(self.invoke("import"), dict(added=0, existing=2, ids=result["ids"], assessments=0))
        self.assertEqual(len(self.invoke("log", "2")), 3)
        self.assertEqual(self.invoke("show", "2")["status"], "implemented")
        self.assertEqual(feedback.submit(self.other, **fields)["id"], 3)
        self.assertEqual(self.invoke("show", "1"), primary)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(feedback.submit(self.other, **fields), legacy)
        pilot_images.image_path(self.other, key).unlink()
        path = Path(self.invoke("show", "3", home=self.primary)["images"][0])
        self.assertEqual(path.read_bytes(), b"confirmed")
        self.assertEqual(list((self.primary / "feedback/images").iterdir()), [path])
        self.assertFalse((self.primary / "pilot").exists())

    def test_damaged_screenshot_never_creates_a_receipt_or_cross_workspace_read(self):
        key = self.screenshot(b"confirmed")
        feedback.configure()
        fields = dict(OPTIONS, source="pilot", images=[key], fingerprint="pilot:test")
        with self.assertRaises(RunError):
            feedback.submit(self.other.parent / "unrelated", **fields)
        pilot_images.image_path(self.other, key).write_bytes(b"changed")
        with self.assertRaises(RunError):
            feedback.submit(self.other, **fields)
        self.assertFalse(self.invoke("list"))
        self.assertFalse((self.primary / "feedback/images").exists())
        self.assertFalse((self.primary / "pilot").exists())

    def test_no_partial_migration_when_approved_image_is_missing(self):
        feedback.submit(self.other, **OPTIONS)
        fields = dict(
            OPTIONS, source="pilot", images=[sha256(b"missing").hexdigest()], fingerprint="pilot:test"
        )
        feedback.submit(self.other, **fields)
        self.invoke("import", code=2)
        self.assertFalse(self.invoke("list"))
        self.assertFalse(self.invoke("log"))
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(len(self.invoke("list")), 2)
