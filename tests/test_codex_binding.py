"""Resolve automatic CLI bindings without touching model or session assignments."""

import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime.runtime import Supervisor
from tenon_runtime.startup import StartOptions, bind_codex, start
from tenon_runtime.state import RunError


class CodexBindingTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        case = self.home / "case"
        prepare("nat", case)
        self.options = StartOptions(home=self.home, paused=True, case=case, model="gpt-5.4")
        self.cli = str(Path(sys.executable).absolute())
        env = patch.dict(os.environ, TENON_CODEX=self.cli)
        env.start()
        self.addCleanup(env.stop)

    def test_automatic_resume_and_direct_chat_do_not_change_the_model(self):
        db = start(self.options)
        initial = db.info()["config"]
        self.assertTrue(initial["codex_auto"])
        with patch("tenon_runtime.startup.codex_path", return_value="new"):
            self.assertEqual(Supervisor(db).config["codex"], "new")
            self.assertEqual(db.info()["config"]["codex"], self.cli)
            db.start()
        current = db.info()["config"]
        self.assertEqual(current["codex"], "new")
        self.assertEqual(current["model"], initial["model"])
        with patch("tenon_runtime.startup.codex_path", side_effect=AssertionError):
            self.assertEqual(Supervisor(db, launched=True).config["codex"], "new")

    def test_explicit_path_remains_pinned_even_if_equal_to_old_default(self):
        self.options.codex = self.cli
        db = start(self.options)
        with patch("tenon_runtime.startup.codex_path", side_effect=AssertionError):
            db.start()
        self.assertEqual(db.info()["config"]["codex"], self.cli)

    def test_legacy_provenance_and_checkpoint_ancestry(self):
        db = start(self.options)
        other = "20261223-115837-0123456789"
        path = self.home / "collections.json"
        legacy = {"codex": "npm/codex.cmd"}
        self.assertEqual(bind_codex(db, legacy), "npm/codex.cmd")
        for metadata, origins in [
            ({"imports": {"even": db.id}}, {}),
            ({"exampleHistory": [other]}, {"restored_ancestors": [other]}),
            ({}, {"request_id": "created", "request_hash": "digest"}),
        ]:
            path.write_text(json.dumps(dict(version=1, groups=[], members={}, **metadata)))
            config = dict(legacy, **origins)
            self.assertEqual(bind_codex(db, config), self.cli)
            self.assertIs(config["codex_auto"], True)
        path.write_text("invalid")
        self.assertEqual(bind_codex(db, legacy), "npm/codex.cmd")
        self.assertEqual(bind_codex(db, {"codex": "codex"}), self.cli)

    def test_missing_auto_cli_rolls_back_and_does_not_block_model_free_operations(self):
        db = start(self.options)
        before = db.info()
        with patch("tenon_runtime.startup.codex_path", side_effect=RunError("missing")):
            with self.assertRaisesRegex(RunError, "missing"):
                db.start(extra_turns=10)
            self.assertEqual(db.info()["config"], before["config"])
            self.assertEqual(db.info()["state"], before["state"])
            self.assertIsNone(bind_codex(db, dict(codex_auto=True, model="api:demo:flash")))
            db.start(recheck=True)
