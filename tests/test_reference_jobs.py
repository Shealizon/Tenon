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

    def test_local_tex_and_bib_share_a_batch_but_bind_only_to_their_original(self):
        source = dict(
            name="couplings-refs.bib",
            text="@misc{tail,title={Tail}}\n@article{transport,title={Cost}}\n@misc{unused,title={Unused}}",
        )
        tex = dict(
            name="couplings.tex",
            content=r"\cite{transport, tail} \bibliography{refs/couplings-refs}",
            bibfiles=[source, source, dict(name="other.bib", text="@misc{tail,title={Wrong}}")],
        )
        other = dict(
            name="second.tex", content=r"\cite{tail} \addbibresource{couplings-refs.bib}", bibfiles=[source]
        )
        items = [
            dict(action="upload", **self.call("stage", file=tex)),
            dict(action="upload", file=other),
            dict(action="upload", file=tex),
        ]
        with (
            patch.object(background, "spawn", return_value=os.getpid()) as launch,
            patch("tenon_runtime.papers._PublicHTTPS", side_effect=AssertionError("Offline")),
            patch("tenon_runtime.reference_import.recognize", side_effect=AssertionError("Local only")),
        ):
            job = self.call("batch", items=items, request_id="with-refs")["job"]
            self.assertIsNone(launch.call_args.kwargs["key_home"])
            reference_jobs._work(launch.call_args.args[1])
            rows = self.wait(job)
            self.assertEqual(self.call("batch", items=items, request_id=job)["items"], rows)
            launch.assert_called_once()
        self.assertEqual([r["state"] for r in rows], ["done"] * 3)
        self.assertEqual(rows[0]["result"]["id"], rows[2]["result"]["id"])
        self.assertEqual(len(self.call("list")["items"]), 2)
        for row, file, keys, added in zip(
            rows, [tex, other, tex], [["transport", "tail"], ["tail"], ["transport", "tail"]], [2, 1, 0]
        ):
            result = row["result"]
            digest = references._hash(file["content"])
            self.assertEqual(
                result["bibfiles"], [dict(name=source["name"], digest=digest, added=added, keys=keys)]
            )
            doc = self.call("detail", id=result["id"])
            self.assertNotIn("bibfiles", doc)
            self.assertEqual(doc["refCount"], len(keys))
            block = doc["index"][digest]
            self.assertFalse(block["external"]["missing"])
            self.assertEqual([e["key"] for e in block["bibliography"]], keys)
        with references._store(self.shelf) as db:
            self.assertEqual(db.execute("SELECT count(payload) FROM batches").fetchone()[0], 0)
            self.assertNotIn("Unused", "\n".join(db.iterdump()))

    def test_conflicting_bibliographies_do_not_override_records_or_discard_the_tex(self):
        a = dict(name="a.bib", text="@misc{x,title={First}}\n@misc{z,title={Removed}}", keys=["x"])
        b = dict(name="b.bib", text="@misc{y,title={Second}}")
        changed = dict(a, text="@misc{x,title={Conflicting}}")
        tex = dict(name="article.tex", content=r"\cite{x,y,z} \bibliography{a,b}")
        doc = self.call("upload", file=dict(tex, bibfiles=[a, changed, b]))
        ambiguous, ok = doc["bibfiles"]
        digest = ambiguous["digest"]
        self.assertTrue(ambiguous["conflict"])
        self.assertEqual(ambiguous["keys"], [])
        self.assertEqual(ok["keys"], ["y"])
        self.assertEqual(doc["index"][digest]["external"]["missing"], ["x", "z"])
        selected = self.call("bibfile", id=doc["id"], digest=digest, **a)
        self.assertEqual(selected, dict(id=doc["id"], added=1, keys=["x"]))
        entries = self.call("detail", id=doc["id"])["index"][digest]["bibliography"]
        token = next(e["match_key"] for e in entries if e["key"] == "x")
        target = self.call("upload", file=dict(name="note.txt", content="Confirmed match"))["id"]
        self.call("match", id=doc["id"], match_key=token, target=target)
        again = self.call("upload", file=dict(tex, bibfiles=[changed, b]))
        self.assertIn("已有不同内容", again["bibfiles"][0]["error"])
        self.assertEqual(again["bibfiles"][1]["added"], 0)
        entries = {e["key"]: e for e in again["index"][digest]["bibliography"]}
        self.assertEqual(
            (entries["x"]["doc"], entries["x"]["title"], entries["y"]["title"]), (target, "First", "Second")
        )
        self.assertEqual(again["index"][digest]["external"]["missing"], ["z"])
        self.assertEqual(self.call("original", id=doc["id"], digest=digest)[0].decode(), tex["content"])

    def test_optional_bibliography_respects_auto_limits_and_ambiguous_keys(self):
        source = dict(name="a.bib", text="@misc{x,title={First}}")
        tex = dict(name="article.tex", content=r"\cite{x} \bibliography{a,b}", bibfiles=[source])
        doc = self.call("upload", file=tex, auto=False)
        self.assertEqual(doc["status"], "pending")
        self.assertNotIn("bibfiles", doc)
        for files in (
            [dict(source, keys=["other"])],
            [dict(source, keys="x")],
            [dict(source, text=(source["text"] + "\n") * 2)],
            [source, dict(source, name="b.bib")],
            [dict(source, text="x" * (1 + (1 << 20)))],
            [dict(source, text="x" * (1 << 20))] * 9,
            [source] * 65,
        ):
            with self.subTest(count=len(files)):
                again = self.call("upload", file=dict(tex, bibfiles=files))
                self.assertEqual((again["id"], again["refCount"]), (doc["id"], 0))
                self.assertTrue(again["bibfiles"])
                for row in again["bibfiles"]:
                    self.assertTrue(row["error"])
                    self.assertEqual((row["added"], row["keys"]), (0, []))
        ambiguous = self.call("upload", file=dict(tex, content=r"\cite{x} \bibliography{one/a,two/a}"))
        self.assertEqual(ambiguous["refCount"], 0)
        self.assertTrue(ambiguous["bibfiles"][0]["error"])
        self.assertFalse(ambiguous["bibfiles"][0].get("conflict"))

    def test_upload_outcome_distinguishes_replay_and_new_file(self):
        source = dict(name="paper.tex", content="Original")
        first = self.call("upload", file=source)
        other = dict(name="extra.tex", content="Supplement")
        rows = self.wait(
            self.call(
                "batch",
                items=[
                    dict(action="upload", file=source),
                    dict(action="upload", file=other, id=first["id"]),
                ],
            )["job"]
        )
        results = [first] + [row["result"] for row in rows]
        self.assertEqual(
            [(r["existing"], r["newFile"]) for r in results], [(False, True), (True, False), (True, True)]
        )
        self.assertEqual(len(self.call("list")["items"]), 1)

    def test_reviewed_bibfile_is_selective_and_keeps_bindings_and_corrections(self):
        source = dict(name="a.bib", text="@misc{x,title={First}}\n@misc{y,title={Old}}")
        replacement = dict(
            name="a.bib",
            text="@misc{x,title={Final}}\n@misc{y,title={New}}\n"
            "@misc{z,title={Newly cited}}\n@misc{w,title={Not cited}}",
        )
        tex = dict(name="a.tex", content=r"\cite{x,y,z} \bibliography{a}")
        doc = self.call("upload", file=dict(tex, bibfiles=[source]))
        key, digest = doc["id"], doc["files"][0]["digest"]
        args = dict(id=key, digest=digest, **replacement)
        old = doc["index"][digest]["bibliography"]
        replay = self.call("upload", file=dict(tex, bibfiles=[replacement]))
        self.assertTrue(replay["existing"])
        self.assertTrue(replay["bibfiles"][0]["conflict"])
        self.assertEqual(replay["bibfiles"][0]["cited_keys"], ["x", "y", "z"])
        preview = self.call("bibpreview", **args)
        self.assertEqual([c["key"] for c in preview["changes"]], ["x", "y", "z"])
        self.assertEqual(self.call("detail", id=key)["index"][digest]["bibliography"], old)
        target = self.call("upload", file=dict(name="t.txt", content="Confirmed target"))["id"]
        self.call("match", id=key, match_key=old[0]["match_key"], target=target)
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("bibfile", **args, revision=preview["revision"])
        preview = self.call("bibpreview", **args, keys=["x", "z"])
        self.assertEqual([c["key"] for c in preview["changes"]], ["x", "z"])
        self.assertTrue(preview["changes"][0]["linked"])
        saved = self.call("bibfile", **args, revision=preview["revision"], keys=["x", "z", "w"])
        self.assertEqual((saved["updated"], saved["added"], saved["keys"]), (1, 1, ["x", "z"]))
        parsed = self.call("parse", id=key)
        self.assertEqual(parsed["refCount"], 3)
        rows = parsed["index"][digest]["bibliography"]
        self.assertEqual([e["title"] for e in rows], ["Final", "Old", "Newly cited"])
        self.assertEqual(rows[0]["doc"], target)
        self.assertEqual(rows[1], old[1])
        self.assertEqual(self.call("original", id=key, digest=digest)[0].decode(), tex["content"])
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("bibfile", **args, revision=preview["revision"])
        with self.assertRaises(RunError):
            self.call("bibpreview", **dict(args, name="b.bib"))
        with self.assertRaises(RunError):
            self.call("bibfile", **dict(args, text=source["text"]))
        with references._store(self.shelf) as db:
            self.assertNotIn("Not cited", "\n".join(db.iterdump()))

    def test_removed_duplicates_do_not_block_selected_keys_or_narrower_confirmation(self):
        tex = dict(name="a.tex", content=r"\cite{x,y,z} \bibliography{a}")
        doc = self.call("upload", file=tex)
        args = dict(
            id=doc["id"],
            digest=doc["files"][0]["digest"],
            name="a.bib",
            text="@misc{x,title={First}}\n@misc{x,title={Second}}\n@misc{y,title={Y}}\n@misc{z,title={Z}}",
        )
        with self.assertRaisesRegex(RunError, "引用键重复"):
            self.call("bibpreview", **args)
        preview = self.call("bibpreview", **args, keys=["y", "z"])
        self.assertEqual(preview["keys"], ["y", "z"])
        result = self.call("bibfile", **args, keys=["y"], revision=preview["revision"])
        self.assertEqual((result["keys"], result["added"]), (["y"], 1))

    def test_identical_manual_text_does_not_silently_discard_a_concurrent_correction(self):
        tex = dict(
            name="a.tex",
            content=r"\cite{x} \bibliography{a}",
            bibfiles=[dict(name="a.bib", text="@misc{x,title={Old}}")],
        )
        doc = self.call("upload", file=tex)
        args = dict(
            id=doc["id"],
            review=True,
            fields=dict(bibliography="[x] New"),
            expected_fields={"bibliography": ""},
        )
        preview = self.call("annotate", **args)
        token = preview["review"][0]["token"]
        self.call("annotate", **args, revision=preview["revision"], corrections=[])
        args["fields"]["note"] = "Must not commit"
        result = self.call("annotate", **args, revision=preview["revision"], corrections=[token])
        self.assertTrue(result["conflict"])
        current = self.call("detail", id=doc["id"])
        self.assertEqual([n["value"] for n in current["annotations"]], ["[x] New"])
        self.assertEqual(current["refCount"], 2)

    def test_review_displays_changed_locator_even_when_the_labels_are_identical(self):
        source = dict(
            name="a.bib", text="@misc{x,title={Geometry},year={2025},url={https://example.org/A.pdf}}"
        )
        tex = dict(name="a.tex", content=r"\cite{x} \bibliography{a}", bibfiles=[source])
        doc = self.call("upload", file=tex)
        digest = doc["files"][0]["digest"]
        args = dict(id=doc["id"], digest=digest, name="a.bib", text=source["text"].replace("A.pdf", "B.pdf"))
        preview = self.call("bibpreview", **args)
        (change,) = preview["changes"]
        self.assertIn("A.pdf", change["before"])
        self.assertIn("B.pdf", change["after"])
        self.call("bibfile", **args, revision=preview["revision"])
        entry = self.call("detail", id=doc["id"])["index"][digest]["bibliography"][0]
        self.assertEqual(entry["url"], "https://example.org/B.pdf")
        self.assertEqual(entry["text"], doc["index"][digest]["bibliography"][0]["text"])

    def test_correction_requires_current_preview_and_preserves_user_choice(self):
        source = dict(name="a.bib", text="@misc{transport,title={Initial}}\n@misc{tail,title={Tail}}")
        tex = dict(name="a.tex", content=r"\cite{transport,tail} \bibliography{a}", bibfiles=[source])
        doc = self.call("upload", file=tex)
        key, digest = doc["id"], doc["files"][0]["digest"]
        line = "[transport] 终稿"
        args = dict(
            id=key,
            review=True,
            fields=dict(bibliography=line, note="One note"),
            expected_fields={"bibliography": ""},
        )
        preview = self.call("annotate", **args)
        (change,) = preview["review"]
        self.assertTrue(change["editable"])
        self.assertFalse(preview["updated"])
        self.assertFalse(self.call("detail", id=key)["annotations"])
        target = self.call("upload", file=dict(name="t.txt", content="Confirmed target"))["id"]
        self.call("match", id=key, match_key=change["token"], target=target)
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("annotate", **args, revision=preview["revision"], corrections=[change["token"]])
        latest = self.call("annotate", **args)
        self.assertTrue(latest["review"][0]["linked"])
        self.call("annotate", **args, revision=latest["revision"], corrections=[change["token"]])
        current = self.call("parse", id=key)
        row = current["index"][digest]["bibliography"][0]
        self.assertEqual(
            (row["doc"], row["text"], row["edited"], current["refCount"]), (target, line, True, 2)
        )
        self.assertEqual(
            [(n["field"], n["value"]) for n in current["annotations"]],
            [("correction", line), ("note", "One note")],
        )
        self.assertFalse(
            self.call("annotate", id=key, review=True, fields=dict(bibliography=line))["updated"]
        )
        options = dict(
            id=key, digest=digest, name="a.bib", text=source["text"].replace("Tail", "Tail revised")
        )
        check = self.call("bibpreview", **options)
        self.assertTrue(check["changes"][0]["edited"])
        self.assertEqual(check["keys"], ["tail"])
        self.call("bibfile", **options, revision=check["revision"])
        with references._store(self.shelf) as db:
            index = references._lookup(db, dict(action="index", id=key, scope="bibliography"), "Manager")
            self.assertEqual([i["text"] for i in index["items"]], [line, "[tail] Tail revised"])
        independent = dict(id=key, review=True, fields={"bibliography": "[transport] 单独补录"})
        choice = self.call("annotate", **independent)
        self.call("annotate", **independent, revision=choice["revision"], corrections=[])
        self.assertEqual(self.call("detail", id=key)["refCount"], 3)

    def test_clear_manual_rows_does_not_resurrect_matches_or_old_agent_notes(self):
        doc = self.call(
            "upload",
            file=dict(
                name="a.tex",
                content=r"\cite{x} \bibliography{a}",
                bibfiles=[dict(name="a.bib", text="@misc{x,title={Original}}")],
            ),
        )
        key = doc["id"]
        line = "[other] Extra"
        target = self.call("upload", file=dict(name="t.txt", content="Match"))["id"]
        self.call("annotate", id=key, fields=dict(bibliography=line))
        self.call("match", id=key, entry=line, target=target)
        args = dict(
            id=key,
            review=True,
            fields=dict(bibliography="", note="Saved once"),
            expected_fields=dict(bibliography=line),
        )
        check = self.call("annotate", **args)
        self.assertEqual(check["review"][0]["after"], "")
        self.assertEqual(self.call("detail", id=key)["refCount"], 2)
        self.call("annotate", **args, revision=check["revision"])
        current = self.call("detail", id=key)
        self.assertEqual((current["refCount"], current["bibliography"]), (1, ""))
        self.assertNotIn("manualReferences", current)
        self.assertEqual([n["value"] for n in current["annotations"]], [line, "", "Saved once"])
        with references._store(self.shelf) as db:
            notes = references._lookup(db, dict(action="read", id=key), "Prover")["notes"]
            self.assertEqual([e["value"] for e in notes], ["Saved once"])
        self.call("annotate", id=key, fields=dict(bibliography=line))
        self.assertNotIn("doc", self.call("detail", id=key)["manualReferences"][0])
        self.call("annotate", id=key, review=True, fields=dict(bibliography=""))
        self.assertEqual(self.call("detail", id=key)["refCount"], 1)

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

    def test_redirected_worker_claims_once_and_stale_launch_cannot_take_a_retry(self):
        # Windows venv python.exe may be a launcher. Simulate its PID being
        # reused on retry, without relying on a particular host or interpreter.
        launcher = os.getppid()
        items = [dict(action="upload", file=dict(name="first.md", content="Offline"))]
        with patch.object(background, "spawn", return_value=launcher) as launch:
            job = self.call("batch", items=items)["job"]
            old = launch.call_args.args[1]
            with patch.object(reference_jobs, "alive", return_value=False):
                self.call("batch_retry", job=job)
            self.assertEqual(launch.call_count, 2)
            current = launch.call_args.args[1]
        reference_jobs._work(old)
        with patch.object(reference_jobs.os, "getppid", return_value=launcher + 1):
            reference_jobs._work(current)
        self.assertEqual(self.call("batch_status", job=job)["items"][0]["state"], "pending")
        self.assertFalse(self.call("list")["items"])
        dispatch = references.dispatch

        def check_owner(*args, **kwargs):
            with references._store(self.shelf) as db:
                owner = db.execute(
                    "SELECT pid FROM batches WHERE job=? AND state='running'", (job,)
                ).fetchone()
                self.assertEqual(owner[0], os.getpid())
            return dispatch(*args, **kwargs)

        with patch.object(references, "dispatch", side_effect=check_owner) as work:
            reference_jobs._work(current)
            reference_jobs._work(current)
            work.assert_called_once()
        self.assertEqual(self.wait(job)[0]["state"], "done")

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
