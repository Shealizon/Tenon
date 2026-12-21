"""Offline paper search, original download safety, and real tiny-PDF extraction."""

import gzip
from io import BytesIO
from pathlib import Path
import socket
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch, MagicMock

from tenon_runtime import documents, papers
from tenon_runtime.state import RunError

if __package__:
    from .test_documents import paper
else:
    from test_documents import paper


META = b"""<meta name="citation_title" content="Test &amp; proof" />
<meta name="citation_author" content="Author, Example" />
<meta name="citation_arxiv_id" content="2004.02763" />
<meta name="citation_abstract" content="Some notes." />
<div class="submission-history"><a>[v1]</a><strong>[v2]</strong></div>"""
ATOM = b"""<feed xmlns="http://www.w3.org/2005/Atom">
<entry><id>http://arxiv.org/abs/2004.02763v2</id><title>Test &amp; proof</title>
<author><name>Example Author</name></author><summary>Some notes.</summary></entry>
<entry><id>https://invalid.example.org</id><title>wrong</title></entry></feed>"""
TEX = gzip.compress(b"\\documentclass{article}\n\\title{Test proof}")
PDF = paper("arXiv:2004.02763v2 [math.PR]")


class PaperTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        mock = patch.object(documents, "_arxiv", side_effect=self.response)
        self.remote = mock.start()
        self.addCleanup(mock.stop)
        self.docs = {
            "abs/2004.02763": META,
            "abs/2004.02763v2": META,
            "src/2004.02763v2": TEX,
            "pdf/2004.02763v2": PDF,
        }

    def response(self, path, **kwargs):
        return self.docs[path]

    def test_lookup_by_id_or_source_link_pins_actual_version(self):
        for value in (
            "2004.02763",
            "arXiv:2004.02763v2",
            "https://arxiv.org/src/2004.02763",
            "https://arxiv.org/pdf/2004.02763v2.pdf",
            "https://arxiv.org/abs/2004.02763#top",
        ):
            (item,) = papers.search(value)["results"]
            self.assertEqual(item["arxiv"], "2004.02763v2")
            self.assertEqual(item["url"], "https://arxiv.org/abs/2004.02763v2")
            self.assertEqual(item["title"], "Test & proof")
        self.docs["abs/2004.02763v1"] = META
        bad = papers.search("2004.02763v1")
        self.assertIn("版本", bad["error"])
        self.assertFalse(bad["results"])
        with self.assertRaises(RunError):
            papers.fetch(self.home, "2004.02763v1")
        self.assertEqual(papers.identifier("arxiv:math/0601001v2"), "math/0601001v2")
        for value in ("../2004.02763", "http://evil.org/abs/2004.02763", "2314.12345", 22):
            self.assertIsNone(papers.identifier(value))

    def test_search_public_metadata_and_unavailable_index(self):
        self.remote.side_effect = None
        self.remote.return_value = ATOM
        with patch.object(papers.time, "sleep"), patch.object(papers, "_next_call", 0):
            for problem in ("token=test", "/Users/example/readme", "[[claim:private]]"):
                self.assertFalse(papers.search(problem)["results"])
            self.remote.assert_not_called()
            (candidate,) = papers.search("author & test")["results"]
            self.assertEqual(candidate["authors"], ["Example Author"])
            self.assertEqual(candidate["arxiv"], "2004.02763v2")
            self.assertIn("author+%26+test", self.remote.call_args.args[0])
            self.assertTrue(self.remote.call_args.kwargs["api"])
            self.remote.side_effect = [b"<feed/>", ATOM]
            self.assertEqual(papers.search("author title")["results"], [candidate])
            self.assertIn("+AND+", self.remote.call_args.args[0])
            self.remote.side_effect = None
            for empty in (b"<feed/>", b"<!DOCTYPE feed><feed/>", b"<broken"):
                self.remote.return_value = empty
                self.assertIn("error", papers.search("test"))
            self.remote.side_effect = TimeoutError("private")
            self.assertNotIn("private", str(papers.search("test")))

    def test_both_preview_and_unchanged_originals(self):
        result = papers.fetch(self.home, "2004.02763")
        tex, pdf = result["files"]
        self.assertEqual(
            [item.args[0] for item in self.remote.call_args_list],
            ["abs/2004.02763", "src/2004.02763v2", "pdf/2004.02763v2"],
        )
        self.assertEqual(tex["name"], "arXiv-2004.02763v2.tex")
        self.assertIn("\\documentclass", tex["content"])
        self.assertIn("PDF 第 1 页", pdf["content"])
        self.assertEqual(pdf["pages"], 1)
        self.assertEqual(papers.read(self.home, tex["id"])[0], TEX)
        self.assertEqual(papers.read(self.home, pdf["id"])[0], PDF)
        self.assertEqual(papers.read(self.home, pdf["id"], pdf["name"])[2], "arXiv-2004.02763v2.pdf")
        self.assertEqual(papers.read(self.home, tex["id"], tex["name"])[2], "arXiv-2004.02763v2.tex.gz")
        self.assertEqual(papers.read(self.home, tex["id"], 'bad"\r\nX-Header:test.tex')[2], "source.tex.gz")
        tamper = self.home / "pilot" / "papers" / pdf["id"]
        tamper.write_bytes(b"changed")
        with self.assertRaises(RunError):
            papers.read(self.home, pdf["id"])
        tamper.unlink()
        tamper.symlink_to(self.home / "pilot" / "papers" / tex["id"])
        for bad in (pdf["id"], "/etc/passwd", "../../escape", None):
            with self.assertRaises(RunError):
                papers.read(self.home, bad)

    def test_tex_and_pdf_fallback_never_mix_versions(self):
        self.docs["pdf/2004.02763v2"] = paper("arXiv:2004.02763v1 [math.PR]")
        (tex,) = papers.fetch(self.home, "2004.02763")["files"]
        self.assertEqual(tex["format"], "tex")
        self.docs["src/2004.02763v2"] = b"Not a TeX file"
        with self.assertRaises(RunError):
            papers.fetch(self.home, "2004.02763")
        self.docs["pdf/2004.02763v2"] = PDF
        (pdf,) = papers.fetch(self.home, "2004.02763")["files"]
        self.assertEqual(pdf["format"], "pdf")

    def test_forbid_nonpublic_destinations_and_bypass_redirects(self):
        url = "https://papers.example.org/paper.pdf"
        public = (socket.AF_INET, socket.SOCK_STREAM, 6, "", ("8.8.8.8", 443))
        for bad in (
            "127.0.0.1",
            "10.1.1.1",
            "169.254.169.254",
            "224.1.1.1",
            "fd00::1",
            "::ffff:127.0.0.1",
            "2002:7f00:1::",
            "fe80::1",
            "0.0.0.0",
        ):
            with (
                patch.object(socket, "getaddrinfo", return_value=[public, (*public[:4], (bad, 443))]),
                patch.object(socket, "socket") as connect,
            ):
                with self.assertRaises(RunError):
                    papers.fetch(self.home, url)
                connect.assert_not_called()
        for link in (
            "file:///Users/me",
            "http://host.org",
            "https://localhost",
            "https://a:b@example.org/",
            "https://127.0.0.1",
            "https://a.local",
            "https://a.org/?api_key=secret",
        ):
            with self.assertRaises(RunError):
                papers.fetch(self.home, link)
        with patch.object(papers, "_PublicHTTPS") as client:
            response = client.return_value.getresponse.return_value.__enter__.return_value
            response.status = 302
            response.getheader.return_value = "http://host.example/secret"
            with self.assertRaises(RunError):
                papers.fetch(self.home, url)
            self.assertEqual(client.call_count, 1)
            response.getheader.return_value = "/next"
            with self.assertRaisesRegex(RunError, "跳转"):
                papers.fetch(self.home, url)

    def test_direct_pdf_with_redirect_and_caps(self):
        with patch.object(papers, "_PublicHTTPS") as client:
            redirect, final = MagicMock(), MagicMock()
            redirect.__enter__.return_value.status = 302
            redirect.__enter__.return_value.getheader.return_value = "https://example.org/file.pdf"
            doc = final.__enter__.return_value
            doc.status, doc.length = 200, len(PDF)
            doc.read1.side_effect = [PDF, b""]
            client.return_value.getresponse.side_effect = [redirect, final]
            item = papers.fetch(self.home, "https://example.org/start")
            (file,) = item["files"]
            self.assertIn("PDF 第 1 页", file["content"])
            self.assertEqual(papers.read(self.home, file["id"])[0], PDF)
        with self.assertRaises(RunError):
            documents._bounded(BytesIO(b"12345"), maximum=4)
        with self.assertRaises(TimeoutError):
            documents._bounded(BytesIO(b"12345"), deadline=-1)
