"""Run actual background work in a temporary library, without a model or network."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from tenon_runtime import background, reference_jobs, references
from tenon_runtime.codex import CredentialError
from tenon_runtime.state import RunError


class ReferenceJobs(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.shelf = self.home / "library"

    def call(self, action, **params):
        return references.dispatch(self.home, dict(run="@library", action=action, **params))

    def wait(self, job):
        end = time.monotonic() + 10
        while time.monotonic() < end:
            batch = self.call("batch_status", job=job)
            if batch["state"] == "completed":
                return batch["items"]
            self.assertEqual(batch["state"], "running")
            time.sleep(0.03)
        self.fail("Background worker did not finish")

    def test_accepted_batch_outlives_the_caller(self):
        request = dict(
            action="batch",
            run="@library",
            items=[
                dict(action="upload", file=dict(name=f"{i}.tex", content=f"Theorem {i}. A proof."))
                for i in range(8)
            ],
        )
        result = subprocess.check_output(
            [
                sys.executable,
                "-c",
                "from tenon_runtime.references import dispatch; import sys,json; "
                "print(json.dumps(dispatch(sys.argv[1],json.load(sys.stdin))))",
                str(self.home),
            ],
            input=json.dumps(request),
            text=True,
        )
        job = json.loads(result)["job"]
        rows = self.wait(job)
        self.assertEqual([r["state"] for r in rows], ["done"] * 8)
        self.assertEqual(len(self.call("list")["items"]), 8)
        self.assertEqual(self.call("batch_status")["jobs"][0]["done"], 8)
        # Drop durable copies of transferred text as each item finishes.
        with references._store(self.shelf) as db:
            self.assertEqual(db.execute("SELECT count(payload) FROM batches").fetchone()[0], 0)

    def test_mixed_batch_idempotency_and_failed_items_only_retry(self):
        upload = dict(name="part.txt", content="A note")
        ticket = self.call("stage", file=upload)
        missing = self.call("upload", file=dict(name="2.md", content="A second note"))["id"]
        self.call("remove", id=missing)
        items = [
            dict(action="upload", **ticket),
            dict(action="parse", id=missing),
            dict(action="import", metadataOnly=True, item={"title": "A paper"}),
        ]
        request = dict(items=items, request_id="fixed")
        job = self.call("batch", **request)["job"]
        rows = self.wait(job)
        self.assertEqual([r["state"] for r in rows], ["done", "failed", "done"])
        self.assertTrue(rows[1]["error"])
        self.assertEqual(self.call("batch", **request)["items"], rows)
        with self.assertRaises(RunError):
            self.call("batch", items=items[:1], request_id=job)
        with self.assertRaises(RunError):
            self.call("batch", items=items[:1])
        saved = self.call("upload", file=dict(name="2.md", content="A second note"))
        self.assertEqual(saved["id"], missing)
        self.call("remove", id=rows[0]["result"]["id"])
        self.call("batch_retry", job=job)
        self.assertEqual([r["state"] for r in self.wait(job)], ["done"] * 3)
        self.assertEqual(len(self.call("list")["items"]), 2)

    def test_unsafe_items_never_start_and_interrupted_work_requires_retry(self):
        with patch.object(background, "spawn", return_value=2**40) as launch:
            for item in ({"action": "batch"}, {"action": "remove"}, {"action": "upload", "run": "another"}):
                with self.assertRaises(RunError):
                    self.call("batch", items=[item])
            launch.assert_not_called()
            data = dict(
                request_id="test", items=[dict(action="upload", file=dict(name="first.md", content="A"))]
            )
            self.assertEqual(self.call("batch", **data)["state"], "interrupted")
            self.assertEqual(self.call("batch", **data)["state"], "interrupted")
            launch.assert_called_once()
        self.assertFalse(self.call("list")["items"])
        with self.assertRaises(RunError):
            self.call("batch_retry", job=":links")
        self.call("batch_retry", job="test")
        self.assertEqual(self.wait("test")[0]["state"], "done")

    def test_another_client_sees_work_and_cannot_start_an_overlapping_parse(self):
        key = self.call("upload", file=dict(name="notes.md", content="A note."))["id"]
        with patch.object(background, "spawn", return_value=os.getpid()) as launch:
            self.call("batch", items=[dict(action="parse", id=key)])
            self.assertTrue(self.call("list")["items"][0]["parsing"])
            self.assertTrue(self.call("detail", id=key)["parsing"])
            with self.assertRaises(RunError):
                self.call("batch", items=[dict(action="deep", id=key)])
            launch.assert_called_once()
            self.assertIsNone(launch.call_args.kwargs["key_home"])
            reference_jobs._work(launch.call_args.args[1])
            self.assertFalse(self.call("detail", id=key).get("parsing"))

    def test_denial_suspends_deep_parsing_only_until_explicit_retry(self):
        docs = [self.call("upload", file=dict(name="notes.md", content=f"Text {i}"))["id"] for i in range(2)]
        items = [dict(action="deep", id=d) for d in docs]
        items.insert(1, dict(action="upload", file=dict(name="other.md", content="Offline")))
        with (
            patch.object(background, "spawn", return_value=os.getpid()) as launch,
            patch("tenon_runtime.pilot._client") as client,
            patch("tenon_runtime.pilot._Request._turn", side_effect=CredentialError()) as turn,
        ):
            job = self.call("batch", items=items)["job"]
            self.assertEqual(launch.call_args.kwargs["key_home"], self.home)
            reference_jobs._work(launch.call_args.args[1])
            first, local, last = self.wait(job)
            self.assertEqual(first["error"], CredentialError.MESSAGES[0])
            self.assertEqual(last["error"], first["error"])
            self.assertEqual(local["state"], "done")
            client.assert_called_once()
            turn.assert_called_once()
            turn.side_effect = None
            turn.return_value = "session", {}
            self.call("batch_retry", job=job)
            reference_jobs._work(launch.call_args.args[1])
            self.assertEqual([r["state"] for r in self.wait(job)], ["done"] * 3)
            self.assertEqual(turn.call_count, 3)

    def test_pending_link_resolution_is_reclaimed_once_without_private_lookup(self):
        first, second = [
            self.call("upload", file=dict(name="notes.md", content=f"Private {i}"))["id"] for i in (1, 2)
        ]
        with patch.object(background, "spawn", side_effect=(2**40, os.getpid())) as launch:
            for key in [first, second, second]:
                reference_jobs.schedule_links(self.home, self.shelf, key)
            self.assertEqual(launch.call_count, 2)
            self.assertFalse(self.call("batch_status")["jobs"])
            with references._store(self.shelf) as db:
                self.assertTrue(reference_jobs.resolving(db, first))
                self.assertTrue(reference_jobs.resolving(db, second))
        with patch("tenon_runtime.reference_import.recognize", side_effect=AssertionError("Private")):
            reference_jobs._work(launch.call_args.args[1])
        with references._store(self.shelf) as db:
            self.assertFalse(reference_jobs.resolving(db, first))
            self.assertFalse(reference_jobs.resolving(db, second))
