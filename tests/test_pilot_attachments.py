"""Draft references never confer access or reuse bytes from a stale edition."""

from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from tenon_runtime import commission, pilot, reference_enrich, references
from tenon_runtime.state import RunError


class DraftAttachments(TestCase):
    def setUp(self):
        cleanup = ExitStack()
        self.addCleanup(cleanup.close)
        self.home = Path(cleanup.enter_context(TemporaryDirectory())).resolve()
        self.start = cleanup.enter_context(patch.object(pilot, "_start", return_value=0))
        cleanup.enter_context(
            patch.object(reference_enrich, "schedule", side_effect=AssertionError("Private text"))
        )
        self.run = commission.create(self.home, dict(problem="草稿", files=[], system_env="basic"))["id"]

    def test_scope_and_revision(self):
        home = self.home
        action = dict(run=self.run, action="new")
        scope = pilot.dispatch(home, action)["draft_scope"]
        request = dict(action="send", run=self.run, thread="", draft_scope=scope, message="test")
        self.assertNotIn(str(home), scope)
        self.assertEqual(scope, pilot.dispatch(home, dict(action, action="read"))["draft_scope"])
        probe = dict(action, action="read", thread="", scope_only=True)
        self.assertEqual(pilot.dispatch(home, probe), dict(draft_scope=scope))
        self.assertEqual(
            pilot.dispatch(home, dict(action, action="list")), dict(threads=[], draft_scope=scope)
        )
        self.assertNotEqual(scope, pilot._draft_scope(home, self.run, "other"))
        self.assertNotEqual(scope, pilot._draft_scope(home / "another", self.run, ""))
        with self.assertRaisesRegex(RunError, "对话或账号"):
            pilot.dispatch(home, dict(request, run=""))
        with patch.object(pilot.connections, "account_ref", return_value="elsewhere"):
            self.assertNotEqual(scope, pilot.dispatch(home, probe)["draft_scope"])
            self.assertNotEqual(scope, pilot.dispatch(home, dict(action, action="list"))["draft_scope"])
            with self.assertRaisesRegex(RunError, "对话或账号"):
                pilot.dispatch(home, request)
        with self.assertRaisesRegex(RunError, "项目版本"):
            pilot.dispatch(home, dict(request, claim_revision=2))
        self.start.assert_not_called()

    def test_shelf_is_rechecked_on_send(self):
        def upload(content, **more):
            file = dict(name="article.tex", content=content)
            return references.dispatch(self.home, dict(run=self.run, action="upload", file=file, **more))

        key = upload("First version")["id"]
        card = references.dispatch(self.home, dict(run="@library", action="list"))["items"][0]
        ref = {k: card["files"][0][k] for k in ("digest", "name")}
        ref.update(id=card["id"], edition=card["edition"])
        attachment = dict(shelf=ref, name="article (2).tex")
        self.assertEqual(
            references.dispatch(self.home, dict(ref, run="@library", action="attachment", draft=True)),
            dict(name="article.tex", size=len("First version")),
        )
        self.assertEqual(
            pilot._draft_documents(self.home, [attachment]),
            [dict(name="article (2).tex", content="First version")],
        )
        with self.assertRaises(RunError):
            pilot._draft_documents(self.home, [dict(attachment, shelf=dict(ref, raw="unknown"))])
        with self.assertRaises(RunError):
            pilot._draft_documents(self.home, [dict(attachment, shelf=dict(ref, id="invalid~" + key))])
        upload("Different version", id=key)
        with self.assertRaisesRegex(RunError, "版本已变化"):
            pilot.dispatch(self.home, dict(run=self.run, action="send", files=[attachment]))
        self.start.assert_not_called()
