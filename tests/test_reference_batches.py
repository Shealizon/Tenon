"""Mixed bibliographies and independent import decisions in a temporary project."""

from io import BytesIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import commission, documents, papers, reference_import, references
from tenon_runtime.state import Journal, RunError

if __package__:
    from .test_papers import META, TEX
else:
    from test_papers import META, TEX


class ReferenceBatches(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.data = {"abs/2004.02763": META, "abs/2004.02763v2": META, "src/2004.02763v2": TEX}
        self.arxiv = self.mock(patch.object(documents, "_arxiv", side_effect=self.read_arxiv))
        self.https = self.mock(
            patch.object(papers, "_PublicHTTPS", side_effect=AssertionError("Unexpected network"))
        )
        self.mock(patch("tenon_runtime.startup.codex_path", return_value="disabled"))
        reference_import._crossref.cache_clear()
        self.addCleanup(reference_import._crossref.cache_clear)
        self.run_id = self.project()

    def mock(self, replacement):
        self.addCleanup(replacement.stop)
        return replacement.start()

    def read_arxiv(self, path, **kwargs):
        if path not in self.data:
            raise TimeoutError("offline")
        return self.data[path]

    def project(self):
        return commission.create(self.home, dict(problem="参考资料测试", files=[], system_env="basic"))["id"]

    def call(self, op, **args):
        return references.dispatch(self.home, {"run": self.run_id, "action": op, **args})

    def test_bibtex_grouping_does_not_split_a_collective_or_change_math(self):
        text = r"@unpublished{tail,title={{单侧 $\mathbb{R}^{n}$}},author={{Research and Development} and B}}"
        (row,) = self.call("identify", text=text)["items"]
        self.assertEqual(row["key"], "tail")
        self.assertEqual(row["authors"], ["Research and Development", "B"])
        self.assertEqual(row["title"], r"单侧 $\mathbb{R}^{n}$")
        self.assertEqual(row["text"], text)
        (row,) = self.call("identify", text=r"@misc{a,title={{ABC} \{def\} {GHI}}}")["items"]
        self.assertEqual(row["title"], r"{ABC} \{def\} {GHI}")

    def test_project_only_preview_never_publishes_a_global_copy(self):
        tex = dict(
            name="a.tex",
            content=r"\cite{x} \bibliography{a}",
            bibfiles=[dict(name="a.bib", text="@misc{x,title={First}}")],
        )
        doc = self.call("upload", file=tex)
        key, digest = doc["id"], doc["files"][0]["digest"]
        local = self.run_id + "~" + key
        target = self.call("upload", file=dict(name="t.txt", content="project-specific link"))["id"]
        self.call(
            "match", id=key, match_key=doc["index"][digest]["bibliography"][0]["match_key"], target=target
        )
        args = dict(run="@library", id=local, digest=digest, name="a.bib", text="@misc{x,title={Final}}")
        preview = self.call("bibpreview", **args)
        self.assertEqual(preview["id"], local)
        self.assertFalse(preview["changes"][0]["linked"])
        review = self.call(
            "annotate", run="@library", id=local, review=True, fields={"bibliography": "[x] Corrected"}
        )
        self.assertEqual(review["id"], local)
        self.assertEqual(len(review["review"]), 1)
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("bibfile", **args, revision="stale")
        with references._store(self.home / "library") as db:
            for table in ("docs", "files", "notes"):
                self.assertEqual(db.execute(f"SELECT count(*) FROM {table}").fetchone()[0], 0)
        stored = self.call("bibfile", **args, revision=preview["revision"])
        self.assertEqual(stored["updated"], 1)
        revised = self.call("detail", run="@library", id=stored["id"])["index"][digest]["bibliography"][0]
        self.assertEqual(revised["title"], "Final")
        self.assertNotIn("doc", revised)
        project = self.call("detail", id=key)["index"][digest]["bibliography"][0]
        self.assertEqual((project["title"], project["doc"]), ("First", target))

    def test_selected_bibliography_ignores_declared_disk_paths_and_other_projects(self):
        on_disk = self.home / "refs.bib"
        on_disk.write_text("@misc{x,title={On disk}}")
        tex = dict(name="paper.tex", content=r"\cite{x,y} \bibliography{" + on_disk.as_posix() + "}")
        selected = dict(
            name="refs.bib", text="@misc{x,title={Selected}}\n@misc{y,title={Removed}}", keys=["x"]
        )
        doc = self.call("upload", file=dict(tex, bibfiles=[selected]))
        digest = references._hash(tex["content"])
        block = doc["index"][digest]
        self.assertEqual([e["title"] for e in block["bibliography"]], ["Selected"])
        self.assertEqual(block["external"]["missing"], ["y"])

        other = self.project()
        wrong = dict(selected, name="different.bib")
        sibling = self.call("upload", run=other, file=dict(tex, bibfiles=[wrong]))
        self.assertEqual(sibling["index"][digest]["external"]["missing"], ["x", "y"])
        self.assertFalse(sibling["bibfiles"])
        self.assertEqual(self.call("detail", id=doc["id"])["refCount"], 1)
        self.arxiv.assert_not_called()
        self.https.assert_not_called()

    def test_bib_restore_only_selected_key_preserves_match_and_ordered_history(self):
        source = dict(name="a.bib", text="@misc{x,title={First}}\n@misc{y,title={Tail}}")
        tex = dict(name="a.tex", content=r"\cite{x,y} \bibliography{a,b}", bibfiles=[source])
        doc = self.call("upload", file=tex)
        key, digest = doc["id"], doc["files"][0]["digest"]
        args = dict(id=key, digest=digest, **source)

        def correct(lines):
            payload = dict(id=key, review=True, fields=dict(bibliography=lines))
            review = self.call("annotate", **payload)
            tokens = [r["token"] for r in review["review"]]
            self.call("annotate", **payload, revision=review["revision"], corrections=tokens)

        correct("[x] Final\n[other] Supplement")
        correct("[x] First\n[other] Supplement")
        self.call("annotate", id=key, fields={"bibliography": ""}, review=True)
        preview = self.call("bibpreview", **args)
        (change,) = preview["changes"]
        self.assertEqual(change["reason"], "manual")
        self.assertTrue(change["restorable"])
        self.assertEqual(change["before"], change["after"])
        self.assertEqual(preview["keys"], ["y"])
        # Plain revision confirmation must not reset protection.
        self.assertFalse(self.call("bibfile", **args, revision=preview["revision"])["updated"])
        target = self.call("upload", file=dict(name="t.txt", content="Confirmed target"))["id"]
        token = doc["index"][digest]["bibliography"][0]["match_key"]
        self.call("match", id=key, match_key=token, target=target)
        payload = dict(args, keys=["x"], restore_keys=["x"])
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("bibfile", **payload, revision=preview["revision"])
        preview = self.call("bibpreview", **args)
        self.assertTrue(preview["changes"][0]["linked"])
        revision = preview["revision"]
        for bad in (
            payload,
            dict(args, revision=revision, restore_keys=["x"]),
            dict(payload, revision=revision, keys=["y"]),
            dict(payload, revision=revision, restore_keys="x"),
            dict(payload, revision=revision, text=source["text"].replace("First", "Changed")),
        ):
            with self.subTest(payload=bad), self.assertRaisesRegex(RunError, "重新核对"):
                self.call("bibfile", **bad)
        wrong = dict(payload, name="b.bib")
        check = self.call("bibpreview", **dict(args, name="b.bib"))
        self.assertEqual(check["changes"][0]["reason"], "source")
        self.assertFalse(check["changes"][0]["restorable"])
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("bibfile", **wrong, revision=check["revision"])
        stale = dict(id=key, review=True, fields=dict(bibliography="[x] Concurrent correction"))
        edit = self.call("annotate", **stale)
        saved = self.call("bibfile", **payload, revision=revision)
        self.assertEqual((saved["keys"], saved["updated"]), (["x"], 1))
        with self.assertRaisesRegex(RunError, "重新核对"):
            self.call("annotate", **stale, revision=edit["revision"], corrections=[token])
        current = self.call("detail", id=key)
        x, y = current["index"][digest]["bibliography"]
        self.assertEqual((x["text"], x["doc"], x["match_key"]), ("[x] First", target, token))
        self.assertNotIn("edited", x)
        self.assertEqual(y, doc["index"][digest]["bibliography"][1])
        self.assertFalse(self.call("bibpreview", **args)["changes"])
        self.assertEqual(
            [(a["field"], a.get("before"), a["value"]) for a in current["annotations"]],
            [
                ("correction", "[x] First", "[x] Final"),
                ("bibliography", None, "[other] Supplement"),
                ("correction", "[x] Final", "[x] First"),
                ("bibliography", None, ""),
                ("restore", "[x] First", "[x] First"),
            ],
        )
        revised = dict(args, text=source["text"].replace("First", "Changed"))
        preview = self.call("bibpreview", **revised)
        self.assertFalse(preview["changes"][0]["edited"])
        self.call("bibfile", **revised, revision=preview["revision"])
        current = self.call("detail", id=key)
        self.assertEqual(current["annotations"][-1]["field"], "replacement")
        self.assertEqual(current["index"][digest]["bibliography"][0]["doc"], target)

    def test_mixed_entries_are_local_until_selected(self):
        text = r"""@article{A, title="Bound in $\mathbb{R}^3$", author={A and B}, year=2024}
arXiv: 2210.09581v2, 10.1234/sample; https://example.org/paper.pdf
@article{B, title={A {nested} title}, eprint={2401.12337}}
TY  - JOUR
TI  - Exact article
AU  - C
A1  - D
PY  - 2023/04
DO  - 10.4321/abc
ER  -
2004.02763
https://arxiv.org/pdf/2004.02763v2.pdf"""
        a, first, doi, url, b, ris, second, third = self.call("identify", text=text)["items"]
        self.assertEqual(
            (a["title"], a["authors"], a["year"]), (r"Bound in $\mathbb{R}^3$", ["A", "B"], "2024")
        )
        self.assertEqual(
            (first["arxiv"], doi["doi"], url["url"]),
            ("2210.09581v2", "10.1234/sample", "https://example.org/paper.pdf"),
        )
        self.assertEqual((b["title"], b["arxiv"]), ("A {nested} title", "2401.12337"))
        self.assertEqual(
            (ris["title"], ris["authors"], ris["year"], ris["doi"]),
            ("Exact article", ["C", "D"], "2023", "10.4321/abc"),
        )
        self.assertEqual((second["arxiv"], third["arxiv"]), ("2004.02763", "2004.02763v2"))
        self.assertFalse(self.call("list")["items"])
        self.arxiv.assert_not_called()
        self.https.assert_not_called()

    def test_wrapped_citations_and_batch_bounds(self):
        text = "References\n[1] Example. Title. arXiv:2210.09581,\n2022.\n[2] Sample. “A second paper”\n"
        first, second = self.call("identify", text=text)["items"]
        self.assertEqual(first["arxiv"], "2210.09581")
        self.assertTrue(first["text"].endswith("2022."))
        self.assertEqual(second["title"], "A second paper")
        self.assertEqual(len(reference_import.identify("2401.12337 " * 200)), 200)
        for bad in (None, "", "abc\0x", "x" * (1048576 + 1), "2401.12337 " * 201):
            with self.subTest(text=str(bad)[:20]), self.assertRaises(RunError):
                reference_import.identify(bad)
        self.arxiv.assert_not_called()

    def test_metadata_only_upgrade_and_duplicate_keep_id_and_manual_edits(self):
        (item,) = self.call("identify", text="2004.02763")["items"]
        (result,) = self.call("recognize", item=item)["items"]
        self.assertEqual(result["arxiv"], "2004.02763v2")
        self.assertEqual(self.call("list")["items"], [])
        doc = self.call("import", item=result, metadataOnly=True)
        self.assertFalse(doc["parsed"])
        self.assertEqual(doc["files"], [])
        self.assertEqual([x.args[0] for x in self.arxiv.call_args_list], ["abs/2004.02763"])
        with self.assertRaises(RunError):
            self.call("read", id=doc["id"])
        self.assertEqual(self.call("import", item=result, metadataOnly=True)["id"], doc["id"])
        self.call("annotate", id=doc["id"], fields={"title": "手工更正的题名"})
        paper = self.call("import", item=result)
        self.assertEqual((paper["id"], paper["title"]), (doc["id"], "手工更正的题名"))
        self.assertTrue(paper["parsed"])
        self.assertEqual(len(self.call("list")["items"]), 1)
        self.arxiv.reset_mock()
        again, old = self.call("identify", text="2004.02763 2004.02763v1")["items"]
        self.assertEqual(again["existing"], paper["id"])
        self.assertFalse(old["existing"])
        self.assertEqual(self.call("import", item=again)["id"], doc["id"])
        self.arxiv.assert_not_called()
        self.data["abs/2004.02763v1"] = META  # service returned v2 instead
        with self.assertRaises(RunError):
            self.call("recognize", item=old)
        self.assertEqual(len(self.call("list")["items"]), 1)

    def test_failed_items_can_be_retried_without_duplicating_siblings(self):
        bad, good = self.call("identify", text="2210.09581 2004.02763")["items"]
        with self.assertRaises(RunError):
            self.call("recognize", item=bad)
        first = self.call("import", item=good)
        self.data["abs/2210.09581"] = META.replace(b"2004.02763", b"2210.09581")
        (recovered,) = self.call("recognize", item=bad)["items"]
        self.assertEqual(recovered["arxiv"], "2210.09581v2")
        with self.assertRaises(RunError):
            self.call("import", item=recovered)
        self.assertEqual([d["id"] for d in self.call("list")["items"]], [first["id"]])
        self.data["abs/2210.09581v2"] = self.data["abs/2210.09581"]
        self.data["src/2210.09581v2"] = TEX
        second = self.call("import", item=recovered)
        self.assertNotEqual(second["id"], first["id"])
        self.assertEqual(len(self.call("list")["items"]), 2)

    def test_doi_validated_and_cached_without_downloading(self):
        raw = {
            "message": {
                "DOI": "10.1234/Abc",
                "author": [{"given": "Ada", "family": "L."}],
                "title": ["An exact article"],
                "published": {"date-parts": [[2023]]},
            }
        }
        self.https.side_effect = None
        conn = self.https.return_value
        response = BytesIO(json.dumps(raw).encode())
        response.status = 200
        conn.getresponse.return_value = response
        (item,) = self.call("identify", text="10.1234/abc")["items"]
        (record,) = self.call("recognize", item=item)["items"]
        self.assertEqual(
            (record["authors"], record["year"], record["title"]), (["Ada L."], "2023", "An exact article")
        )
        self.assertEqual(self.call("recognize", item=item)["items"], [record])
        self.assertEqual(self.https.call_count, 1)
        self.assertEqual(self.https.call_args.args[0], "api.crossref.org")
        self.assertEqual(conn.request.call_args.args[:2], ("GET", "/works/10.1234%2Fabc"))
        doc = self.call("import", item=record, metadataOnly=True)
        self.assertEqual(self.call("import", item=item, metadataOnly=True)["id"], doc["id"])
        self.arxiv.assert_not_called()

    def test_multiple_candidates_require_selection_and_preserve_project_isolation(self):
        variants = [
            dict(title="One possible paper", arxiv="2004.02763v2"),
            dict(title="Another possible paper", arxiv="2210.09581v2"),
        ]
        with (
            patch.object(papers, "search", return_value={"results": variants}),
            patch.object(reference_import, "_crossref", return_value=[]),
        ):
            hits = self.call("recognize", item={"title": "Possible paper"})["items"]
        self.assertEqual(len(hits), 2)
        self.assertTrue(all(r["uncertain"] for r in hits))
        self.assertEqual(self.call("list")["items"], [])
        chosen = self.call("import", item=hits[1], metadataOnly=True)
        self.assertEqual(chosen["arxiv"], "2210.09581v2")
        other = self.project()
        (sibling,) = self.call("identify", run=other, text="2210.09581v2")["items"]
        self.assertFalse(sibling["existing"])
        with self.assertRaises(RunError):
            self.call("detail", run=other, id=chosen["id"])
        self.arxiv.assert_not_called()

    def test_invalid_queries_are_blocked_before_either_provider(self):
        for record in (
            {"title": "[[claim:secret]]"},
            {"title": "/Users/example/private.tex"},
            {"title": "token=test"},
            {"url": "https://localhost/doc.pdf"},
            {"url": "file:///private/doc"},
            {"url": "https://10.0.0.1/hidden.pdf"},
            {"arxiv": "2300.12345"},
            {"doi": "wrong"},
            {"year": "yesterday"},
        ):
            with self.subTest(record=record), self.assertRaises(RunError):
                self.call("recognize", item=record)
        with self.assertRaises(RunError):
            self.call("identify", run="", text="2004.02763")
        journal = Journal.select(self.home, self.run_id)
        with self.assertRaises(RunError):
            references.lookup(
                journal, {"action": "import", "item": {"title": "X"}, "metadataOnly": True}, "prover"
            )
        self.arxiv.assert_not_called()
        self.https.assert_not_called()
        self.assertFalse(self.call("list")["items"])

    def test_unversioned_metadata_can_be_pinned_without_creating_a_second_card(self):
        (raw,) = self.call("identify", text="2004.02763")["items"]
        placeholder = self.call("import", item=raw, metadataOnly=True)
        (pinned,) = self.call("recognize", item=raw)["items"]
        paper = self.call("import", item=pinned)
        self.assertEqual((paper["id"], paper["arxiv"]), (placeholder["id"], "2004.02763v2"))
        self.assertEqual(len(self.call("list")["items"]), 1)

    def test_pdf_upgrade_keeps_existing_bibliographic_fields(self):
        for doi in ("", "10.1234/abc"):
            with self.subTest(doi=doi):
                self.run_id = self.project()
                item = dict(
                    url="https://papers.example.org/file.pdf",
                    authors=["Doe"],
                    title="Full title",
                    year="2023",
                    doi=doi,
                )
                placeholder = self.call("import", item=item, metadataOnly=True)
                with (
                    patch.object(papers, "_public_pdf", return_value=b"pdf"),
                    patch.object(
                        documents,
                        "parse_pdf",
                        return_value={"pages": 1, "content": "Original text", "arxiv": None},
                    ),
                ):
                    paper = self.call("import", item=item)
                self.assertEqual(paper["id"], placeholder["id"])
                self.assertEqual({k: paper[k] for k in item}, item)
                self.assertTrue(paper["parsed"])
                self.assertEqual(len(self.call("list")["items"]), 1)
