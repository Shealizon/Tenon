"""An intake may carry reviewed fields, but never trusts browser-supplied annotations."""

import json
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

from tenon_runtime import commission, references
from tenon_runtime.state import Journal, RunError, run_ids


class IntakeReferences(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name).resolve()
        codex = patch("tenon_runtime.startup.codex_path", return_value="disabled")
        codex.start()
        self.addCleanup(codex.stop)
        self.source = self.create()
        self.main = self.call(
            self.source, "upload", file=dict(name="main.txt", content="References\n[1] arXiv:2401.12337v2")
        )
        self.child = self.call(
            self.source, "upload", file=dict(name="target.txt", content="User selected target")
        )
        self.call(
            self.source,
            "annotate",
            id=self.main["id"],
            fields=dict(title="研读稿", summary="摘要", bibliography="A\nB", note="PRIVATE_NOTE"),
        )
        self.call(self.source, "match", id=self.main["id"], entry="A", target=self.child["id"])
        entry = next(iter(self.main["index"].values()))["bibliography"][0]
        self.call(
            self.source, "match", id=self.main["id"], match_key=entry["match_key"], target=self.child["id"]
        )

    def create(self, **fields):
        data = dict(problem="新委托", system_env="basic", files=[])
        return commission.create(self.home, {**data, **fields})["id"]

    def call(self, run, action, **fields):
        return references.dispatch(self.home, dict(run=run, action=action, **fields))

    def selection(self, source):
        result = dict(files=[], reference_sources={})
        for item in self.call("@library", "list", intake=True)["items"]:
            if not item["id"].startswith(source + "~"):
                continue
            for f in item["files"]:
                file = self.call(
                    "@library",
                    "attachment",
                    id=item["id"],
                    edition=item["edition"],
                    name=f["name"],
                    digest=f["digest"],
                    intake=True,
                )
                result["reference_sources"][file["name"]] = dict(id=item["id"], review=file.pop("review"))
                result["files"].append(file)
        return result

    def test_intake_transfers_only_reviewed_fields_and_resolves_exact_local_targets(self):
        data = self.selection(self.source)
        new = self.create(**data)
        doc = self.call(new, "detail", id=self.main["id"])
        self.assertEqual((doc["title"], doc["summary"]), ("研读稿", "摘要"))
        self.assertNotIn("PRIVATE_NOTE", json.dumps(doc))
        self.assertNotIn(self.source, json.dumps(Journal.select(self.home, new).info()))
        self.assertEqual(doc["manualReferences"][0]["doc"], self.child["id"])
        self.assertNotIn("doc", doc["manualReferences"][1])
        self.assertEqual(next(iter(doc["index"].values()))["bibliography"][0]["doc"], self.child["id"])
        self.call(new, "annotate", id=doc["id"], fields=dict(title="独立"))
        self.assertEqual(self.call(self.source, "detail", id=doc["id"])["title"], "研读稿")
        plain = self.create(files=data["files"])
        raw = self.call(plain, "detail", id=doc["id"])
        self.assertNotEqual(raw["title"], "研读稿")
        self.assertFalse(raw.get("bibliography"))
        self.assertNotIn("doc", next(iter(raw["index"].values()))["bibliography"][0])
        self.assertEqual(len(self.selection(self.source)["files"]), 2)

    def test_failed_background_setup_keeps_reviewed_material_and_idempotent_receipt(self):
        data = dict(
            problem="新委托",
            system_env="mathlib",
            request_id="intake-paused-2026",
            **self.selection(self.source),
        )
        with patch.object(commission.background, "spawn", side_effect=OSError("offline")) as spawn:
            result = commission.create(self.home, data, background_setup=True)
            run = result["id"]
            self.assertEqual(Journal.select(self.home, run).info()["state"], "setup_failed")
            self.call(self.source, "annotate", id=self.main["id"], fields=dict(title="改名"))
            self.assertEqual(commission.create(self.home, data, background_setup=True)["id"], run)
            spawn.assert_called_once()
        doc = self.call(run, "detail", id=self.main["id"])
        self.assertEqual(doc["title"], "研读稿")
        self.assertEqual(doc["manualReferences"][0]["doc"], self.child["id"])
        with self.assertRaises(RunError):
            self.create(edit=run, **self.selection(self.source))

    def test_omitted_target_cannot_bind_to_other_project_or_automatic_match(self):
        data = self.selection(self.source)
        del data["reference_sources"]["target.txt"]
        data["files"].append(dict(name="auto.tex", content="% arXiv:2401.12337v2\n\\title{Automatic}"))
        new = self.create(**data)
        doc = self.call(new, "detail", id=self.main["id"])
        self.assertNotIn("doc", doc["manualReferences"][0])
        self.assertNotIn("doc", next(iter(doc["index"].values()))["bibliography"][0])

    def test_rejects_forged_changed_partial_and_stale_selections_without_new_project(self):
        before = set(run_ids(self.home))
        data = self.selection(self.source)
        with self.assertRaises(RunError):
            self.create(**dict(data, reference_sources={"main.txt": data["reference_sources"]["target.txt"]}))
        with self.assertRaises(RunError):
            self.create(**dict(data, files=[dict(f, content=f["content"] + "!") for f in data["files"]]))
        self.call(self.source, "annotate", id=self.main["id"], fields=dict(title="更新"))
        with self.assertRaises(RunError):
            self.create(**data)
        self.call(self.source, "annotate", id=self.main["id"], fields=dict(text="正文补记"))
        full = self.selection(self.source)
        partial = [f for f in full["files"] if f["name"] != "补充文本.txt"]
        with self.assertRaises(RunError):
            self.create(
                files=partial,
                reference_sources={f["name"]: full["reference_sources"][f["name"]] for f in partial},
            )
        self.assertEqual(set(run_ids(self.home)), before)
        complete = self.create(**full)
        self.assertEqual(len(self.call(complete, "list")["items"]), 2)

    def test_batch_reports_existing_even_when_duplicate_arrived_after_listing(self):
        new = self.create(files=[dict(name="local.txt", content="User selected target")])
        self.call(new, "annotate", id=self.child["id"], fields=dict(title="保留本地"))
        docs = self.call(self.source, "list", editions=True)["items"]
        (existing,) = self.call(new, "list", editions=True)["items"]
        self.assertEqual([d["id"] for d in docs if d["edition"] == existing["edition"]], [self.child["id"]])
        items = [
            {"action": "copy", "id": d["id"], "from": self.source, "edition": d["edition"]} for d in docs
        ]
        batch = self.call(new, "batch", items=items)
        until = time.monotonic() + 10
        while batch["state"] != "completed" and time.monotonic() < until:
            time.sleep(0.03)
            batch = self.call(new, "batch_status", job=batch["job"])
        self.assertEqual([r["state"] for r in batch["items"]], ["done", "done"])
        self.assertEqual(
            [r["result"]["id"] for r in batch["items"] if r["result"].get("existing")], [self.child["id"]]
        )
        self.assertEqual(self.call(new, "detail", id=self.child["id"])["title"], "保留本地")
        self.assertNotIn("_copy", json.dumps(batch))
