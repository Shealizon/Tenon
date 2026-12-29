"""Original PDF properties belong to an edition, math spans to the unchanged text layer."""

import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import documents, reference_index, references
from tests.test_documents import paper


def _pdf(title, author):
    # Add a PDF Info dictionary to the single-page fixture without changing its text layer.
    def value(s):
        return b"<FEFF" + s.encode("utf-16-be").hex().encode() + b">"

    raw, _, xref = paper("Same body").partition(b"xref\n")
    obj = b"6 0 obj\n<< /Title " + value(title) + b" /Author " + value(author) + b" >>\nendobj\n"
    xref = xref.replace(b"0 6\n", b"0 7\n", 1)
    xref = xref.replace(b"trailer\n", f"{len(raw):010} 00000 n \ntrailer\n".encode())
    xref = xref.replace(b"/Size 6", b"/Size 7 /Info 6 0 R")
    return (
        raw
        + obj
        + b"xref\n"
        + xref.partition(b"startxref")[0]
        + f"startxref\n{len(raw + obj)}\n%%EOF\n".encode()
    )


class ReferencePDF(unittest.TestCase):
    def test_joined_proof_keeps_original_lines_on_upgrade(self):
        text = (
            "【PDF 第 1 页】\n引理1 (边界). 有\nf = 1, g = 2. 证明. 由定义\n故成立。\n"
            "定理1. 下一条。\n证明. 独立证明。\n引理2. 略。\n由上式证明. 本句没有证明标题。"
        )
        old = reference_index.parse(text, "pdf")
        old["versions"]["math"] -= 1
        old["math"] = []
        new = reference_index.parse(text, "pdf", previous=old)
        a, b, c = new["math"]
        self.assertEqual((a["line"], a["end"], a["proof"], a["proofEnd"]), (2, 3, 3, 4))
        self.assertEqual(text.splitlines()[2][: a["proofOffset"]], "f = 1, g = 2.")
        self.assertEqual((b["line"], b["proof"], c["proof"]), (5, 6, 0))
        self.assertIs(old["bibliography"], new["bibliography"])
        self.assertFalse(reference_index.parse(text, "txt")["math"][0]["proof"])

    def test_separate_equation_tags_do_not_break_a_pdf_statement(self):
        text = "引理1. 有\nu = v,\n\n(2)\n\nv = w.\n\n(3)\n\n证明. 略。\n定理1. 有\nx = y,\n\ny ∈ A,\n\n(4)\n\n即得。\n证明. 略。"
        a, b = reference_index.parse(text, "pdf")["math"]
        self.assertEqual((a["proof"], b["proof"]), (10, 19))

    def test_placeholder_fields_and_optional_tool(self):
        self.assertEqual(documents._pdf_fields("Title: Untitled\nAuthor: �"), {})
        self.assertEqual(documents._pdf_fields("Title: /home/other.docx\nAuthor: unknown"), {})
        with (
            patch.object(documents.sys, "platform", "linux"),
            patch.object(
                documents.shutil,
                "which",
                side_effect=lambda name: "/bin/test" if name == "pdftotext" else None,
            ),
            patch.object(documents, "_extract", return_value="Readable\f"),
        ):
            self.assertIn("Readable", documents.parse_pdf(paper("Readable"))["content"])

    def test_shelf_keeps_summary_until_legacy_pdf_is_opened(self):
        with TemporaryDirectory() as name, references._store(Path(name)) as db:
            file = dict(name="preprint.pdf.txt", content="Title: Old title\nTheorem 1. A. Proof. Done.")
            key = references._add(db, None, file, "user", info=dict(format="pdf"))
            db.execute("UPDATE analysis SET version='1.7.3'")
            with patch.object(reference_index, "parse", side_effect=AssertionError("No shelf-wide parse")):
                card = references._catalog(db)[key]
                self.assertEqual((card["title"], card["mathCount"]), ("Old title", 1))
                self.assertNotIn("index", card)

    @unittest.skipUnless(
        sys.platform == "darwin" or (shutil.which("pdftotext") and shutil.which("pdfinfo")),
        "needs PDFKit or Poppler",
    )
    def test_same_transcript_different_originals_and_manual_edits(self):
        with TemporaryDirectory() as name:
            home = Path(name).resolve()
            docs = []
            for title, author in (("原始题名", "甲"), ("Another title", "乙")):
                parsed = references.parse_upload(home, _pdf(title, author))
                file = dict(name="same.pdf.txt", content=parsed["content"], origin=parsed["origin"])
                doc = references.dispatch(home, dict(run="@library", action="upload", file=file))
                self.assertEqual((doc["title"], doc["authors"]), (title, [author]))
                docs.append(doc)
            self.assertEqual(docs[0]["files"][0]["digest"], docs[1]["files"][0]["digest"])
            self.assertNotEqual(docs[0]["id"], docs[1]["id"])
            key = docs[0]["id"]
            with references._store(home / "library") as db:
                # Simulate a pre-upgrade upload with one manual correction.
                data = json.loads(db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()[0])
                del data["pdf_meta"]
                db.execute("UPDATE docs SET data=? WHERE id=?", (json.dumps(data), key))
                references._annotate(db, key, {"authors": "手填作者"}, "user")
                self.assertNotIn("原始题名", db.execute("SELECT summary FROM analysis").fetchone()[0])
            request = dict(run="@library", action="detail", id=key)
            with patch.object(documents, "pdf_metadata", wraps=documents.pdf_metadata) as read:
                for _ in range(2):
                    doc = references.dispatch(home, request)
                    self.assertEqual((doc["title"], doc["authors"]), ("原始题名", ["手填作者"]))
                read.assert_called_once()
            other = references.dispatch(home, dict(request, id=docs[1]["id"]))
            self.assertEqual((other["title"], other["authors"]), ("Another title", ["乙"]))
