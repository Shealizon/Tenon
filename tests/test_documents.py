"""Offline attachment parsing. Use a tiny real PDF and in-memory arXiv responses."""

import gzip
from io import BytesIO
import shutil
import subprocess
import sys
import tarfile
import unittest
from unittest.mock import patch

from tenon_runtime import documents
from tenon_runtime.state import RunError


def paper(*pages):
    refs = " ".join(f"{4 + 2 * i} 0 R" for i in range(len(pages)))
    objects = [
        "<< /Type /Catalog /Pages 2 0 R >>",
        f"<< /Type /Pages /Kids [{refs}] /Count {len(pages)} >>",
        "<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
    ]
    for i, text in enumerate(pages):
        stream = f"BT /F1 12 Tf 20 50 Td ({text}) Tj ET\n"
        objects.extend(
            [
                "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 640 128] "
                f"/Resources << /Font << /F1 3 0 R >> >> /Contents {5 + 2 * i} 0 R >>",
                f"<< /Length {len(stream)} >>\nstream\n{stream}endstream",
            ]
        )
    raw = "%PDF-1.4\n"
    offsets = ["0000000000 65535 f \n"]
    for i, obj in enumerate(objects, 1):
        offsets.append(f"{len(raw):010} 00000 n \n")
        raw += f"{i} 0 obj\n{obj}\nendobj\n"
    xref = len(raw)
    raw += f"xref\n0 {len(offsets)}\n" + "".join(offsets)
    raw += f"trailer\n<< /Size {len(offsets)} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n"
    return raw.encode()


class DocumentTests(unittest.TestCase):
    @unittest.skipUnless(sys.platform == "darwin" or shutil.which("pdftotext"), "needs PDFKit or Poppler")
    def test_page_references_and_scan(self):
        with patch.object(documents, "_download", side_effect=AssertionError):
            result = documents.parse_pdf(paper("arXiv:2401.11111v3 [math.AP]", "", "Lemma 2"))
            self.assertEqual(result["arxiv"], "2401.11111v3")
            self.assertEqual(result["pages"], 3)
            self.assertIn("【PDF 第 3 页】\nLemma 2", result["content"])
            self.assertIsNone(documents.parse_pdf(paper("Note", "arXiv:2401.11111v3"))["arxiv"])
            with self.assertRaisesRegex(RunError, "OCR"):
                documents.parse_pdf(paper(""))

    def test_corrupt_and_bounded_extractor(self):
        with self.assertRaisesRegex(RunError, "PDF 文件无效"):
            documents.parse_pdf(b"not a PDF")
        with patch.object(documents, "_pages", return_value=["X"] * 2001):
            with self.assertRaisesRegex(RunError, "2000"):
                documents.parse_pdf(b"")
        with patch.object(documents, "_pages", return_value=["X"]), patch.object(documents, "_TEXT_LIMIT", 8):
            with self.assertRaisesRegex(RunError, "10 MiB"):
                documents.parse_pdf(b"")

    @unittest.skipUnless(sys.platform == "darwin" or shutil.which("pdftotext"), "needs PDFKit or Poppler")
    def test_locked_or_timeout(self):
        def locked(*args, **kw):
            kw["stderr"].write(b"locked")
            return subprocess.CompletedProcess([], 1)

        with patch.object(subprocess, "run", side_effect=locked):
            with self.assertRaisesRegex(RunError, "已加密"):
                documents.parse_pdf(paper("secret"))
        with patch.object(subprocess, "run", side_effect=subprocess.TimeoutExpired(["read"], 24)):
            with self.assertRaisesRegex(RunError, "超时"):
                documents.parse_pdf(paper("slow"))

    def test_only_valid_identifier_reaches_source_fetch(self):
        doc = gzip.compress(b"\\documentclass{article}\n\\title{sample}")
        with patch.object(documents, "_download", return_value=doc) as get:
            for value in ("https://example.org", "../2209.12345", "2209.12345?", "2213.00000", 12, {}):
                with self.assertRaisesRegex(RunError, "编号无效"):
                    documents.arxiv_tex(dict(arxiv=value))
            with self.assertRaises(RunError):
                documents.arxiv_tex(dict(arxiv="2209.00001", path="T"))
            get.assert_not_called()
            result = documents.arxiv_tex(dict(arxiv="math/0601001v2"))
            self.assertIn(r"\title{sample}", result["content"])
            get.assert_called_once_with("math/0601001v2")
        with patch.object(documents, "_download", side_effect=TimeoutError):
            with self.assertRaisesRegex(RunError, "保留 PDF"):
                documents.arxiv_tex(dict(arxiv="2209.00001"))
        with self.assertRaises(RunError):
            documents._NoRedirect().redirect_request(None, None, 302, None, {}, "https://example.org")

    def test_archive_reader_only_regular_tex_sources(self):
        raw = BytesIO()
        with tarfile.open(fileobj=raw, mode="w:gz") as archive:
            for name, data in (
                ("body.tex", b"Section one"),
                ("../other.tex", b"skip"),
                ("paper.tex", b"\\documentclass{article}"),
                ("figure.png", b"skip"),
            ):
                item = tarfile.TarInfo(name)
                item.size = len(data)
                archive.addfile(item, BytesIO(data))
            item = tarfile.TarInfo("alias.tex")
            item.type, item.linkname = tarfile.SYMTYPE, "../other.tex"
            archive.addfile(item)
        self.assertEqual(
            documents._tex(raw.getvalue()), "% paper.tex\n\\documentclass{article}\n\n% body.tex\nSection one"
        )
        with self.assertRaisesRegex(RunError, "未找到"):
            documents._tex(b"<html>no source</html>")
