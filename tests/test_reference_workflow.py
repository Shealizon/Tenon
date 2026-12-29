"""End-to-end reference workflows with real temporary storage and no network or LLM."""

import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from tenon.portable import mount_directory
from tenon_runtime import Session, commission, papers, pilot, reference_enrich, reference_index, references
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.proof import ProofProject
from tenon_runtime.state import Journal, RunError, now


TEX = r"""% arXiv:2401.12337v2
\title{A result for $\mathbb{R}^3$}
\author{Alice}
\author{Ben}
\newtheorem{thm}{Theorem}[section]
\setcounter{section}{4}
\section{Results}
\setcounter{thm}{1}
\begin{thm}[A bound]\label{bound}
The statement.
\end{thm}
\begin{proof}
The argument.
\end{proof}
\begin{thebibliography}{1}
\bibitem{abc} An unresolved citation.
\end{thebibliography}"""
TEXT = """Sample notes
Alice
Theorem 1. Detected automatically.
An extra claim with a nonstandard heading.
Its argument.
A second result.
Unnumbered citation. arXiv:2210.09581.
Last line."""


def claim(line, end, proof=0, proof_end=0):
    return dict(
        kind="lemma",
        number=str(line),
        title="Extra",
        label="",
        line=line,
        end=end,
        proof=proof,
        proofEnd=proof_end,
    )


class OriginalAccessTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()

    def test_library_rejects_file_and_directory_junction_before_opening_index(self):
        shelf = self.home / "library"
        target = self.home / "elsewhere"
        target.mkdir()
        request = dict(run="@library", action="list")
        shelf.write_bytes(b"existing")
        with self.assertRaisesRegex(RunError, "文献库目录不可用"):
            references.dispatch(self.home, request)
        self.assertEqual(shelf.read_bytes(), b"existing")
        shelf.unlink()
        with patch("tenon_runtime.reference_library.owned", side_effect=PermissionError):
            with self.assertRaisesRegex(RunError, "文献库目录不可用"):
                references.dispatch(self.home, request)
        shelf.rmdir()
        mount_directory(target, shelf)
        with self.assertRaisesRegex(RunError, "文献库目录不可用"):
            references.dispatch(self.home, request)
        self.assertEqual(list(target.iterdir()), [])

    def test_pdf_range_rejects_same_size_edit_after_mtime_restore(self):
        raw = b"%PDF-1.7\n" + b"_" * (660 * 1024)
        key = papers._save(self.home, raw, "paper.pdf.txt", "", "")["id"]
        path = self.home / "pilot" / "papers" / key
        # Set an exact whole second before priming the cache, so timestamp
        # rounding by utime cannot accidentally invalidate the fingerprint.
        os.utime(path, (1700000000, 1700000000))
        stamp = path.stat()
        with patch.object(papers, "_verified", wraps=papers._verified) as verify:
            self.assertEqual(papers.read(self.home, key, byte_range="bytes=0-7")[0], raw[:8])
            self.assertEqual(papers.read(self.home, key, byte_range="bytes=8-15")[0], raw[8:16])
            verify.assert_called_once()
        with path.open("r+b") as out:
            out.seek(-1, 2)
            out.write(b"x")
        os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        after = path.stat()
        self.assertEqual(
            (after.st_ino, after.st_size, after.st_mtime_ns), (stamp.st_ino, len(raw), stamp.st_mtime_ns)
        )
        with self.assertRaisesRegex(RunError, "原件已变化"):
            papers.read(self.home, key, byte_range="bytes=8-15")

    def test_pdf_range_never_reuses_creation_time_as_change_time(self):
        raw = b"%PDF-1.7\nabcd"
        key = papers._save(self.home, raw, "paper.pdf.txt", "", "")["id"]
        path = self.home / "pilot" / "papers" / key
        span = "bytes=1-3"
        with (
            patch.object(papers, "file_change_token", return_value=None),
            patch.object(papers, "_verified", wraps=papers._verified) as verify,
        ):
            for _ in range(2):
                self.assertEqual(papers.read(self.home, key, byte_range=span)[0], b"PDF")
            self.assertEqual(verify.call_count, 2)
        with path.open("r+b") as stream:
            # Model a Windows fstat that reports creation time. Even when all
            # other metadata matches, an unavailable ChangeTime requires hashing.
            info = os.fstat(stream.fileno())
            with (
                patch.object(os, "fstat", return_value=info),
                patch.object(papers, "_last_pdf", None),
                patch.object(papers, "file_change_token", return_value=101) as change,
            ):
                self.assertEqual(papers._pdf_part(stream, key, info, span)[0], b"PDF")
                stream.seek(-1, 2)
                stream.write(b"x")
                stream.flush()
                for tokens in ([102], [None], [101, None]):
                    with self.subTest(tokens=tokens), self.assertRaisesRegex(RunError, "原件已变化"):
                        change.side_effect = tokens
                        stream.seek(0)
                        papers._pdf_part(stream, key, info, span)


class ReferenceWorkflow(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        for mock in (
            patch("tenon_runtime.startup.codex_path", return_value="disabled"),
            patch.object(pilot, "Codex", side_effect=AssertionError("No real model calls")),
            patch.object(reference_enrich, "schedule", side_effect=AssertionError("Private text")),
        ):
            mock.start()
            self.addCleanup(mock.stop)
        self.run_id = commission.create(self.home, dict(problem="资料索引", files=[], system_env="basic"))[
            "id"
        ]
        self.journal = Journal.select(self.home, self.run_id)
        self.plan = self.journal.project / "plan.json"
        self.before = self.plan.read_bytes()

    def tearDown(self):
        self.assertEqual(self.plan.read_bytes(), self.before)

    def call(self, action, **args):
        return references.dispatch(self.home, dict(action=action, run=self.run_id, **args))

    def upload(self, text=TEX, auto=True):
        doc = self.call(
            "upload", file={"name": "article.tex" if text == TEX else "notes.txt", "content": text}, auto=auto
        )
        return doc["id"], doc["files"][0]["digest"]

    def test_legacy_paper_alias_requires_the_current_original_and_keeps_attachment_identity(self):
        name = "01.2.3_CaseStudyGamma.tex"
        path = self.journal.path / "input/paper.tex"
        path.write_bytes(TEX.encode("utf-8"))
        config = self.journal.info()["config"]
        config.update(input="paper", paper_name=name, revision=3, document=dict(sha256=references._hash(TEX)))
        with self.journal.connect(write=True) as db:
            db.execute("UPDATE run SET config=?,source=?", (json.dumps(config), str(path)))
        for query in (name, "studygamma", "paper.tex"):
            (doc,) = self.call("search", query=query)["items"]
            self.assertNotIn("hit", doc)
            (file,) = doc["files"]
            self.assertEqual((file["name"], file["sourceName"], file["role"]), ("paper.tex", name, "main"))
        shelf = dict(run="@library", project=self.run_id)
        (card,) = references.dispatch(self.home, dict(shelf, action="search", query=name))["items"]
        self.assertEqual(card["files"][0]["sourceName"], name)
        read = dict(shelf, action="attachment", id=card["id"], edition=card["edition"], digest=file["digest"])
        self.assertEqual(references.dispatch(self.home, dict(read, name="paper.tex"))["content"], TEX)
        with self.assertRaises(RunError):
            references.dispatch(self.home, dict(read, name=name))
        global_card = references.dispatch(self.home, dict(run="@library", action="list"))["items"][0]
        self.assertNotIn("sourceName", global_card["files"][0])
        for changed in (TEX.replace("\n", "\r\n"), TEX + "\n% changed"):
            with self.subTest(size=len(changed)):
                path.write_bytes(changed.encode("utf-8"))
                self.assertFalse(self.call("search", query=name)["items"])
                self.assertNotIn("sourceName", self.call("detail", id=doc["id"])["files"][0])

    def test_external_bibliography_stays_local_to_one_document_and_survives_upgrade(self):
        text = r"""% \cite{ignore}
\citep[4]{tail, shift} and \cite{tail}
\begin{verbatim}
\cite{ignored}
\end{verbatim}
\cite{root}
\bibliography{transport-refs}"""
        first = "@misc{shift,title={{平移}},author={{数学研究所}}}"
        tail = "@misc{tail,title={尾部}}"
        root = "@misc{root,title={实根}}"
        doc = self.call("upload", file=dict(name="note.tex", content=text))
        key, digest = doc["id"], doc["files"][0]["digest"]
        self.assertEqual(doc["index"][digest]["external"]["keys"], {"tail": 2, "shift": 2, "root": 6})
        self.assertEqual(doc["refCount"], 0)

        def supplement(*rows, name="transport-refs.bib", version=digest):
            return self.call("bibfile", id=key, digest=version, name=name, text="\n".join(rows))["added"]

        with self.assertRaises(RunError):
            supplement(first, name="wrong.bib")
        with self.assertRaises(RunError):
            supplement(first, version="a" * 64)
        with self.assertRaises(RunError):
            supplement(first, first)
        with self.assertRaises(RunError):
            supplement("@misc{other,title={Other}}")
        self.assertEqual(supplement(first, tail), 2)
        doc = self.call("detail", id=key)
        self.assertEqual(doc["modules"]["bibliography"], "partial")
        block = doc["index"][digest]
        self.assertEqual(block["external"]["missing"], ["root"])
        self.assertEqual([x["key"] for x in block["bibliography"]], ["tail", "shift"])
        target, _ = self.upload("Corrected matching source")
        token = block["bibliography"][1]["match_key"]
        self.call("match", id=key, match_key=token, target=target)
        self.assertEqual(supplement(root, first, tail, "@misc{skip,title={Never cited}}"), 1)
        self.assertEqual(supplement(tail, first, root), 0)
        with self.assertRaises(RunError):
            supplement("@misc{shift,title={Unrelated}}")
        with references._store(self.journal.path) as db:
            db.execute("DELETE FROM analysis WHERE digest=?", (digest,))
        with patch("tenon_runtime.reference_import.recognize", side_effect=AssertionError("Offline")):
            doc = self.call("parse", id=key)
            self.assertEqual(doc["refCount"], 3)
            block = doc["index"][digest]
            self.assertEqual(block["external"]["missing"], [])
            self.assertEqual(block["bibliography"][1]["doc"], target)
            self.assertEqual(block["bibliography"][1]["match_key"], token)
            self.assertTrue(all(e["actor"] == "user" for e in block["bibliography"]))
            self.assertNotIn("Never cited", str(doc))
        other = self.call("upload", file=dict(name="another.tex", content=text + "\nAnother file"))
        self.assertEqual(other["refCount"], 0)
        self.assertEqual(self.call("original", id=key, digest=digest)[0].decode(), text)
        dst = commission.create(self.home, dict(problem="copy", files=[], system_env="basic"))["id"]
        op = {"run": dst, "id": key}
        references.dispatch(self.home, dict(op, action="copy", **{"from": self.run_id}))
        copied = references.dispatch(self.home, dict(op, action="detail"))
        self.assertEqual(copied["refCount"], 3)
        self.assertFalse(any(e.get("doc") for e in copied["index"][digest]["bibliography"]))

    def test_math_cache_upgrade_preserves_raw_search_and_bibliography(self):
        text = r"""\begin{remark} % Unnamed
\label{untitled}

% More metadata
Let \(x>0\).
\end{remark}
\begin{proof}[Proof of \ref{untitled}]First.\end{proof}
\begin{proof}[Proof of \ref{untitled}]Second.\end{proof}
\bibitem{a} T. Author, \textbf{8}."""
        key = self.call("upload", file=dict(name="remarks.tex", content=text))["id"]
        digest = references._hash(text)
        with references._store(self.journal.path) as db:
            body = json.loads(db.execute("SELECT body FROM analysis WHERE digest=?", (digest,)).fetchone()[0])
            body["versions"]["math"] = 5
            del body["math"][0]["proofs"]
            db.execute(
                "UPDATE analysis SET version='1.5.2',body=? WHERE digest=?", (json.dumps(body), digest)
            )
        with patch.object(reference_index, "_bibliography", side_effect=AssertionError):
            doc = self.call("detail", id=key, previews=True)
        index = doc["index"][digest]
        self.assertEqual(index["bibliography"][0]["text"], body["bibliography"][0]["text"])
        self.assertIn("match_key", index["bibliography"][0])
        (entry,) = index["math"]
        self.assertEqual(entry["bodyPreview"], r"Let \(x>0\).")
        self.assertIn(r"\label{untitled}", entry["preview"])
        self.assertEqual(entry["line"], 1)
        self.assertEqual([p["start"] for p in entry["proofs"]], [7, 8])
        (hit,) = self.call("index", id=key, scope="math", query="untitled")["items"]
        self.assertEqual(hit["proofs"], entry["proofs"])
        self.assertNotIn("bodyPreview", hit)

    def test_shelf_attachment_is_file_only_and_checks_edition(self):
        key, digest = self.upload()
        self.call("annotate", id=key, fields=dict(note="PRIVATE"))
        shelf = dict(run="@library")
        card = references.dispatch(self.home, dict(shelf, action="list"))["items"][0]
        request = dict(
            shelf,
            action="attachment",
            id=card["id"],
            edition=card["edition"],
            digest=digest,
            name="article.tex",
        )
        self.assertEqual(references.dispatch(self.home, request), dict(name="article.tex", content=TEX))
        with self.assertRaises(RunError):
            references.dispatch(self.home, dict(request, digest="a" * 64))
        self.call("upload", id=key, file={"name": "updated.txt", "content": "Another file"})
        with self.assertRaisesRegex(RunError, "版本已变化"):
            references.dispatch(self.home, request)

    def test_shelf_pdf_reuses_only_the_selected_original(self):
        source = references.papers._save(
            self.home, b"%PDF-test", "source.pdf.txt", "known text", "", format="pdf", pages=1
        )
        self.call(
            "upload",
            file=dict(
                name=source["name"], content=source["content"], origin=references.receipt(self.home, source)
            ),
        )
        shelf = dict(run="@library")
        card = references.dispatch(self.home, dict(shelf, action="list"))["items"][0]
        file = card["files"][0]
        request = dict(
            shelf,
            action="attachment",
            id=card["id"],
            edition=card["edition"],
            digest=file["digest"],
            raw=file["raw"],
            name=file["name"],
        )
        selected = references.dispatch(self.home, request)
        meta = references._origin(self.home, selected["origin"], selected["content"])
        self.assertEqual((meta["id"], selected["pages"]), (source["id"], 1))
        with patch.object(references, "receipt", side_effect=AssertionError("Preview created an upload")):
            preview = references.dispatch(self.home, dict(request, preview=True))
            self.assertEqual(preview["content"], selected["content"])
            self.assertNotIn("origin", preview)
            with self.assertRaisesRegex(RunError, "资料版本"):
                references.dispatch(self.home, dict(request, preview=True, raw="a" * 64))
        with self.assertRaisesRegex(RunError, "资料版本"):
            references.dispatch(self.home, dict(request, raw=None))
        with self.assertRaisesRegex(RunError, "原件"):
            references._origin(self.home, selected["origin"], "different text")

    def test_catalog_uses_cached_counts_and_detail_matches_each_version(self):
        key, digest = self.upload()
        self.call(
            "upload",
            id=key,
            file={
                "name": "parallel.txt",
                "content": "Theorem 1. First.\nLemma 2. Second.\nReferences\n[1] Source https://example.org/\n[2] Another source.",
            },
        )
        with patch.object(references, "_library", side_effect=AssertionError("Loaded the entire shelf")):
            (card,) = self.call("list")["items"]
            self.assertEqual(card, self.call("search", query="")["items"][0])
        self.assertEqual((card["mathCount"], card["refCount"]), (1, 1))
        self.assertNotIn("linkedCount", card)
        self.assertNotIn("index", card)
        doc = self.call("detail", id=key)
        self.assertEqual(doc["status"], card["status"])
        self.assertEqual(doc["modules"]["bibliography"], "ready")
        self.assertEqual(doc["linkedCount"], 0)
        first = doc["index"][digest]
        second = doc["index"][doc["files"][1]["digest"]]
        self.assertEqual((first["linkedCount"], len(first["bibliography"])), (0, 1))
        self.assertEqual((second["linkedCount"], len(second["bibliography"])), (1, 2))

    def test_reader_previews_are_versioned_and_never_persisted_or_sent_by_default(self):
        key, digest = self.upload(
            "【PDF 第 1 页】\nTheorem 1. First result.\n【PDF 第 2 页】\nLemma 2. Second result."
        )
        with references._store(self.journal.path) as db:
            db.execute("UPDATE files SET fmt='pdf',pages=2 WHERE doc=?", (key,))
            db.execute("UPDATE analysis SET fmt='pdf' WHERE digest=?", (digest,))
        original = self.call("detail", id=key)
        first, second = self.call("detail", id=key, previews=True)["index"][digest]["math"]
        self.assertEqual((first["page"], second["page"]), (1, 2))
        self.assertEqual(first["preview"], "Theorem 1. First result.")
        self.assertNotIn("preview", original["index"][digest]["math"][0])
        self.assertEqual(self.call("detail", id=key), original)
        with references._store(self.journal.path) as db:
            db.execute("UPDATE files SET content='stale' WHERE doc=?", (key,))
            with self.assertRaisesRegex(RunError, "版本已变化"):
                references._previews(db, original)
            db.execute("DELETE FROM files WHERE doc=?", (key,))
            with self.assertRaisesRegex(RunError, "版本已变化"):
                references._previews(db, original)

    def test_legacy_index_upgrade_keeps_edits_original_and_citation(self):
        key, digest = self.upload()
        goal = self.journal.info()["goal"]
        self.call("cite", id=key, digest=digest, line=10, goal=goal)
        self.call("annotate", id=key, fields={"title": "用户指定题名", "note": "保留这条补注"})
        # Recreate the old layout where only notes contained a line outline.
        with references._store(self.journal.path) as db:
            db.execute("DROP TABLE analysis")
            db.execute("DROP TABLE links")
            old = json.dumps({"digest": digest, "sections": [[1, "old"]], "refs": []})
            db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, "index", old, "script", now()))
        with patch.object(reference_index, "parse", wraps=reference_index.parse) as parser:
            self.assertEqual(self.call("list")["items"][0]["mathCount"], 1)
            doc = self.call("detail", id=key)
            self.assertEqual(self.call("parse", id=key)["index"], doc["index"])
            self.assertEqual(parser.call_count, 1)
        self.assertEqual(doc["title"], "用户指定题名")
        self.assertIn("保留这条补注", [n["value"] for n in doc["annotations"]])
        self.assertEqual(doc["authors"], ["Alice", "Ben"])
        self.assertEqual(doc["index"][digest]["math"][0]["number"], "5.2")
        (link,) = doc["citations"]
        self.assertEqual((link["line"], link["goal"], link["digest"]), (10, goal, digest))
        self.assertEqual(self.call("original", id=key, digest=digest)[0], TEX.encode())

    def test_range_citations_and_search_keep_source_identity(self):
        key, digest = self.upload("heading\n" + "foo foo\n" * 30)
        other = self.call("upload", id=key, file={"name": "second.txt", "content": "prefix\nline\ntext"})
        second = next(f["digest"] for f in other["files"] if f["digest"] != digest)
        goal = self.journal.info()["goal"]
        with references._store(self.journal.path) as db:
            db.execute("DROP TABLE cites")
            db.execute("CREATE TABLE cites(doc,digest,line,goal,actor,PRIMARY KEY(doc,digest,line,goal))")
            db.execute("INSERT INTO cites VALUES(?,?,?,?,?)", (key, digest, 2, goal, "user"))
        for _ in range(2):
            self.call("cite", id=key, digest=digest, line=2, end=5, goal=goal)
            self.call("cite", id=key, digest=second, line=2, end=3, goal=goal)
        for invalid in (1, 0, True, 32, "5"):
            with self.assertRaises(RunError):
                self.call("cite", id=key, digest=digest, line=2, end=invalid, goal=goal)
        doc = self.call("detail", id=key, previews=True)
        self.assertEqual(
            {(c["digest"], c["line"], c["end"]) for c in doc["citations"]},
            {(digest, 2, 2), (digest, 2, 5), (second, 2, 3)},
        )
        self.assertIn("line text", [c["preview"] for c in doc["citations"]])
        self.call("unlink", id=key, digest=digest, line=2, end=5, goal=goal)
        self.assertEqual(len(self.call("detail", id=key)["citations"]), 2)
        result = self.call("read", id=key, digest=digest, query="foo")
        self.assertEqual((result["matchCount"], len(result["matches"])), (30, 12))
        self.assertEqual(
            self.call("read", id=key, digest=digest, query="foo", cursor=result["next_cursor"])["matchCount"],
            30,
        )

    def test_broken_tex_identifiers_keep_literal_source_and_pagination(self):
        split = r"Main\allowbreak{}.\allowbreak{}criticalFree"
        source = "\n".join(
            [
                "x" * 700 + split,
                r"Main.\foo{}criticalFree",
                "Main.-criticalFree",
                "Main.criticalFree",
                r"Main\allowbreak{}.\allowbreak{}test\_name",
            ]
        )
        doc = self.call("upload", file=dict(name="report.tex", content=source), auto=False)
        args = dict(id=doc["id"], digest=doc["files"][0]["digest"])
        hits = self.call("read", **args, query="Main.criticalFree", limit=1)
        self.assertEqual(hits["matchCount"], 2)
        self.assertIn(split, hits["matches"][0]["text"])
        rest = self.call("read", **args, query="Main.criticalFree", limit=1, cursor=hits["next_cursor"])
        self.assertEqual(rest["matches"][0]["line"], 4)
        literal = self.call("read", **args, query=split)
        self.assertEqual(literal["matchCount"], 1)
        self.assertIn(split, literal["matches"][0]["text"])
        self.assertEqual(self.call("read", **args, query="Main.test_name")["matches"][0]["line"], 5)
        self.assertEqual(self.call("search", query="Main.criticalFree")["items"][0]["hit"]["line"], 1)
        self.assertEqual(self.call("read", **args, start=1)["excerpt"][0][1], "x" * 700 + split)
        key, digest = self.upload(split, auto=False)
        self.assertEqual(self.call("read", id=key, digest=digest, query="Main.criticalFree")["matches"], [])

    def test_cross_page_citation_only_attaches_verified_page_markers_to_reader(self):
        with patch.object(references.documents, "_pages", return_value=["First line", "Second page"]):
            parsed = references.parse_upload(self.home, b"%PDF-sample")
        doc = self.call(
            "upload", file=dict(name="report.pdf.txt", origin=parsed["origin"], content=parsed["content"])
        )
        end = len(parsed["content"].splitlines())
        self.call(
            "cite",
            id=doc["id"],
            digest=doc["files"][0]["digest"],
            line=2,
            end=end,
            goal=self.journal.info()["goal"],
        )
        (citation,) = self.call("list", previews=True)["items"][0]["citations"]
        self.assertEqual(
            (citation["line"], citation["end"], citation["page"], citation["endPage"]), (2, end, 1, 2)
        )
        self.assertNotIn("page", self.call("list")["items"][0]["citations"][0])

    def test_draft_original_requires_local_receipt_and_exact_transcript(self):
        raw = b"%PDF-sample"
        with patch.object(references.documents, "_pages", return_value=["First line", "Second page"]):
            parsed = references.parse_upload(self.home, raw)
        req = dict(action="original", digest=references._hash(parsed["content"]), origin=parsed["origin"])
        original, mime, _, _ = references.dispatch(self.home, req, byte_range="bytes=1-3")
        self.assertEqual((original, mime), (b"PDF", "application/pdf"))
        for bad in [dict(digest="0" * 64), dict(origin="../x"), dict(run=self.run_id), dict(raw="1" * 64)]:
            with self.assertRaises(RunError):
                references.dispatch(self.home, {**req, **bad})
        with TemporaryDirectory() as other, self.assertRaises(RunError):
            references.dispatch(Path(other), req)
        file = dict(name="book.pdf.txt", origin=parsed["origin"], content=parsed["content"])
        run = commission.create(self.home, dict(files=[file], problem="读原稿", system_env="basic"))["id"]
        self.assertEqual(commission.template(self.home, run)["pages"], {"book.pdf.txt": 2})
        legacy = dict(origins={file["name"]: parsed["origin"]})
        self.assertEqual(commission.paper_pages(self.home, legacy), {"book.pdf.txt": 2})

    def test_pdf_search_matches_visible_text_and_pages_without_renumbering(self):
        pages = ["关联第3 行。Main.swap lemma x", "", "第 4 行，第 4 行。\n第 5 行。"]
        with patch.object(references.documents, "_pages", return_value=pages):
            parsed = references.parse_upload(self.home, b"%PDF-sample")
        doc = self.call(
            "upload", file=dict(name="book.pdf.txt", content=parsed["content"], origin=parsed["origin"])
        )
        read = dict(id=doc["id"], digest=doc["files"][0]["digest"])
        for query in ("第3行", "第 3 行", "第 3行", "第3 行"):
            out = self.call("read", **read, pdf=True, query=query)
            self.assertEqual(out["matchCount"], 1)
            (hit,) = out["matches"]
            self.assertEqual((hit["line"], hit["page"], hit["text"]), (2, 1, pages[0]))
            self.assertEqual(self.call("search", query=query)["items"][0]["hit"]["line"], 2)
        for query in ("PDF 第 1 页", "Main. swap", "lemmax"):
            self.assertFalse(self.call("read", **read, query=query, pdf=True)["matches"])
        self.assertFalse(self.call("search", query="PDF 第 1 页")["items"])
        args = dict(read, query="第", pdf=True, limit=1)
        ordinals = []
        for _ in range(4):
            result = self.call("read", **args)
            self.assertEqual(result["matchCount"], 4)
            (row,) = result["matches"]
            ordinals.append((row["line"], row["occurrence"], row["pageCount"]))
            args["cursor"] = result.get("next_cursor")
        self.assertIsNone(args["cursor"])
        self.assertEqual(ordinals, [(2, 0, 1), (8, 0, 3), (8, 1, 3), (9, 2, 3)])
        extracted = self.call("read", **read, query="第")
        self.assertEqual(extracted["matchCount"], 3)
        self.assertEqual([m["line"] for m in extracted["matches"]], [2, 8, 9])
        self.assertEqual(self.call("read", **read, start=1, end=2)["excerpt"][0][1], "【PDF 第 1 页】")
        key, digest = self.upload("【PDF 第 1 页】\n第3 行")
        self.assertEqual(self.call("read", id=key, digest=digest, query="PDF 第 1 页")["matchCount"], 1)
        self.assertEqual(self.call("read", id=key, digest=digest, query="第3行")["matchCount"], 0)

    def test_pdf_reader_can_wrap_and_page_backwards_within_response_budget(self):
        for text in ("the the\n" * 65, ("the " + "x" * 570 + "\n") * 130):
            with self.subTest(length=len(text)):
                with patch.object(references.documents, "_pages", return_value=[text]):
                    parsed = references.parse_upload(self.home, b"%PDF-test-" + str(len(text)).encode())
                doc = self.call(
                    "upload",
                    file=dict(name="book.pdf.txt", content=parsed["content"], origin=parsed["origin"]),
                )
                args = dict(id=doc["id"], digest=doc["files"][0]["digest"], query="the", pdf=True, limit=60)
                first = self.call("read", **args)
                self.assertEqual((first["matchOffset"], first["matchCount"]), (0, 130))
                if text.startswith("the the"):
                    self.assertEqual(len(first["matches"]), 60)
                else:
                    self.assertLess(len(first["matches"]), 60)
                tail = self.call("read", **args, cursor=first["previous_cursor"])
                self.assertNotIn("next_cursor", tail)
                self.assertFalse(tail["truncated"])
                seen = []
                while True:
                    rows = tail["matches"]
                    self.assertTrue(rows)
                    self.assertLessEqual(len(rows), 60)
                    self.assertEqual(tail["matchOffset"] + len(rows), 130 - len(seen))
                    seen.extend(row["occurrence"] for row in reversed(rows))
                    if tail["matchOffset"] == 0:
                        break
                    prev = self.call("read", **args, cursor=tail["previous_cursor"])
                    again = self.call("read", **args, cursor=prev["next_cursor"])
                    self.assertEqual(again["matches"][0], rows[0])
                    tail = prev
                self.assertEqual(seen, list(reversed(range(130))))
                with self.assertRaisesRegex(RunError, "续读位置无效"):
                    self.call("read", **dict(args, query="of"), cursor=first["previous_cursor"])
                ordinary = self.call("read", **dict(args, pdf=False))
                self.assertNotIn("previous_cursor", ordinary)
                self.assertNotIn("matchOffset", ordinary)

    def test_pdf_numbered_statements_use_full_numbers_and_source_order(self):
        pages = [
            "Theorem 2.1 (First).\nSee Theorem 2.1. And Theorem2.1.",
            "Main.Theorem2.1 Theorem2.1' Theorem2.1′ Theorem2.10 Theorem2.1.1 Theorem2.1_tail",
            "Proposition4.1(Exactcriticalprofile).\nCompletion ofTheorem2.1",
        ]
        with patch.object(references.documents, "_pages", return_value=pages):
            parsed = references.parse_upload(self.home, b"%PDF-test-numbered")
        doc = self.call(
            "upload", file=dict(name="regimes.pdf.txt", content=parsed["content"], origin=parsed["origin"])
        )
        args = dict(id=doc["id"], digest=doc["files"][0]["digest"])
        for q in ("Theorem 2.1", "Theorem2.1", "theorem ２．１"):
            out = self.call("read", **args, query=q, pdf=True, limit=3)
            self.assertEqual(out["matchCount"], 4)
            self.assertEqual([r["line"] for r in out["matches"]], [2, 3, 3])
            more = self.call("read", **args, query=q, pdf=True, cursor=out["next_cursor"])
            self.assertEqual(more["matches"][0]["text"], "Completion ofTheorem2.1")
            self.assertEqual(self.call("read", **args, query=q)["matchCount"], 3)
        for q in ("Completion of Theorem 2.1", "Completion ofTheorem2.1", "Proposition 4.1"):
            self.assertEqual(self.call("read", **args, query=q, pdf=True)["matchCount"], 1)
        for q in ("Theorem 2", "Proposition 4", "Proposition 4.10"):
            self.assertFalse(self.call("read", **args, query=q, pdf=True)["matches"])

    def test_english_word_hints_are_never_accepted_as_source_hits(self):
        pages = [
            "Theorem2.1(Localsharp factor).",
            "Proof.",
            "Completion ofTheorem2.1\nQED",
            "Exactcriticalprofile",
            "Exactcriticalprofile / Exactcriticalprofile",
            "Exactcriticalprofile2",
        ]
        with patch.object(references.documents, "_pages", return_value=pages):
            parsed = references.parse_upload(self.home, b"%PDF-missing-spaces")
        doc = self.call(
            "upload", file=dict(name="article.pdf.txt", content=parsed["content"], origin=parsed["origin"])
        )
        args = dict(id=doc["id"], digest=doc["files"][0]["digest"])
        phrase = "Exact critical profile"
        result = self.call("read", **args, query=phrase, pdf=True)
        self.assertEqual(result["wordCandidates"], [dict(page=4, line=12)])
        self.assertEqual((result["matches"], result["matchCount"]), ([], 0))
        self.assertNotIn("wordCandidates", self.call("read", **args, query=phrase))
        pinned = self.call("read", **args, raw=doc["files"][0]["raw"], query=phrase)
        self.assertEqual(pinned["matches"], [])
        self.assertEqual(
            pinned["wordCandidates"],
            [dict(page=4, line=12, extracted="Exactcriticalprofile", text="Exactcriticalprofile")],
        )
        for q in (
            "Exactcriticalprofile",
            "Exact critical profile2",
            "E x",
            "Exact_critical profile",
            "critical + profile",
        ):
            self.assertNotIn("wordCandidates", self.call("read", **args, query=q, pdf=True))
        for q, line in (("2.1", 2), ("Theorem 2.1", 2), ("Completion", 8)):
            self.assertEqual(self.call("search", query=q)["items"][0]["hit"]["line"], line, q)

    def test_numeric_pdf_fallback_preserves_commas_and_glyph_occurrence(self):
        pages = ["f(80,747)\nToken 总量 80,747\n模型请求 8,000\n(3,141)\n8,000,000", "8000"]
        with patch.object(references.documents, "_pages", return_value=pages):
            parsed = references.parse_upload(self.home, b"%PDF-sample")
        doc = self.call(
            "upload", file=dict(name="stats.pdf.txt", content=parsed["content"], origin=parsed["origin"])
        )
        args = dict(id=doc["id"], digest=doc["files"][0]["digest"], pdf=True)
        (hit,) = self.call("read", **args, query="80747")["matches"]
        self.assertEqual(
            (hit["page"], hit["occurrence"], hit["pageCount"], hit["matchedQuery"]), (1, 1, 2, "80,747")
        )
        (exact,) = self.call("read", **args, query="8000")["matches"]
        self.assertEqual(exact["page"], 2)
        self.assertNotIn("matchedQuery", exact)
        self.assertFalse(self.call("read", **args, query="3141")["matches"])

    def test_formula_search_cannot_combine_title_digits_or_substitute_operators(self):
        header = "theorem Main.even (n : Nat) : 2 ∣ n * (n + 1)"
        self.call("upload", file={"name": "3-example.txt", "content": header})
        for query in ("2∣n*(n+1)", "２ ∣ n * （n ＋ １）"):
            (hit,) = self.call("search", query=query)["items"]
            self.assertEqual(hit["hit"]["snippet"], header)
            read = self.call("read", id=hit["id"], digest=hit["hit"]["digest"], query=query)
            self.assertEqual(read["matchCount"], 1)
        for query in ("3 ∣ n * (n + 1)", "2 ∣ n * (n - 1)", "2 ∣ N * (n + 1)", "2 ∣ n * (n + ₁)"):
            self.assertFalse(self.call("search", query=query)["items"], query)

    def test_pdf_search_ranges_italic_and_soft_wrap_keep_source_coordinates(self):
        pages = [
            "见第 3–9 行，第 3–9 行，第3–9行。第3行。\n2 ∣ (𝑥 + 2𝑗)\nn %\n2 = 1)\na %\n\n3 = 2\nb %",
            "4 = 1\n1 2 ∣ n * (n + 1)\n5–9",
        ]
        with patch.object(references.documents, "_pages", return_value=pages):
            parsed = references.parse_upload(self.home, b"%PDF-sample")
        doc = self.call(
            "upload", file=dict(name="report.pdf.txt", content=parsed["content"], origin=parsed["origin"])
        )
        args = dict(id=doc["id"], digest=doc["files"][0]["digest"])
        for query, line, count in (
            ("第3-9行", 2, 3),
            ("3-9", 2, 3),
            ("３ - ９", 2, 3),
            ("3–9", 2, 3),
            ("第３行", 2, 1),
            ("2∣(x+2j)", 3, 1),
            ("2 ∣ (𝑥 + 2𝑗)", 3, 1),
            ("n % 2 = 1", 4, 1),
            ("% 2", 4, 1),
        ):
            result = self.call("read", **args, pdf=True, query=query)
            self.assertEqual(result["matchCount"], count, query)
            self.assertEqual(result["matches"][0]["line"], line)
            self.assertEqual(self.call("search", query=query)["items"][0]["hit"]["line"], line)
            (hit,) = self.call("read", **args, query=query)["matches"]
            self.assertEqual(hit["line"], line)
            if line == 4:
                self.assertEqual((hit["end"], hit["text"]), (5, "n %\n2 = 1)"))
        for query in ("2∣(𝕩+2j)", "a % 3 = 2", "b % 4 = 1", "12∣n*(n+1)", "5-9"):
            self.assertFalse(self.call("read", **args, pdf=True, query=query)["matches"], query)

    def test_supplements_keep_source_identity_and_partial_status(self):
        key, original = self.upload("未解析的原稿\n原始记录", auto=False)
        for text in ("补记 · 递推式\n草稿\n定义 P(j) = (x + 2*j)*y。", "补记二 · 充要条件\n定义 Q(x) = 1。"):
            self.call("annotate", id=key, fields=dict(text=text))
        self.call("annotate", id=key, fields=dict(bibliography="研讨稿\n 研讨稿 \n另一篇"))
        doc = self.call("detail", id=key)
        self.assertEqual((doc["status"], doc["mathCount"], doc["refCount"]), ("partial", 2, 2))
        self.assertEqual([x["text"] for x in doc["manualReferences"]], ["研讨稿", "另一篇"])
        primary, added, final = doc["files"]
        self.assertEqual((primary["digest"], primary["status"]), (original, "pending"))
        self.assertEqual((added["label"], added["caption"]), ("补记 1", "递推式"))
        self.assertEqual((final["label"], final["caption"]), ("补记 2", "充要条件"))
        (statement,) = doc["index"][added["digest"]]["math"]
        self.assertEqual(
            (statement["number"], statement["title"], statement["line"]), ("P(j)", "= (x + 2*j)*y", 3)
        )

    def test_picker_uses_the_current_project_edition_and_its_own_source(self):
        file = dict(name="current.tex", content=TEX)
        run = commission.create(self.home, dict(problem="this", files=[file], system_env="basic"))["id"]
        references.dispatch(self.home, dict(run=run, action="list"))
        self.upload()
        references.dispatch(
            self.home, dict(run="@library", action="upload", file=dict(file, name="shelf.tex"))
        )
        (d,) = references.dispatch(self.home, dict(run="@library", action="list", project=run))["items"]
        self.assertEqual({p["run"] for p in d["projects"]}, {run, self.run_id})
        self.assertEqual((d["files"][0]["name"], d["files"][0]["role"]), ("current.tex", "main"))
        self.assertTrue(d["id"].startswith(run + "~"))
        (global_doc,) = references.dispatch(self.home, dict(run="@library", action="list"))["items"]
        self.assertEqual(global_doc["files"][0]["name"], "shelf.tex")
        self.assertNotIn("role", global_doc["files"][0])

    def test_annotation_compares_fields_before_appending_notes_or_replacing_metadata(self):
        key, _ = self.upload()
        original = self.call("detail", id=key)

        def edit(expected, **fields):
            return self.call("annotate", id=key, fields=fields, expected_fields=expected)

        title = dict(title=original["title"])
        summary = dict(summary=original.get("summary", ""))
        self.assertTrue(edit(summary, summary="other")["updated"])
        self.assertTrue(edit(title, title="new title")["updated"])
        draft = dict(summary="mine", note="once", text="new text", bibliography="a\n a \nb")
        stale = dict(summary, bibliography="")
        conflict = edit(stale, **draft)
        self.assertEqual(conflict, dict(id=key, updated=False, conflict=True, current=dict(summary="other")))
        doc = self.call("detail", id=key)
        self.assertEqual(len(doc["files"]), 1)
        self.assertEqual(len(doc["annotations"]), 2)
        self.assertFalse(doc.get("bibliography"))
        edit(dict(summary="other"), summary="third edit")
        stale.update(conflict["current"])
        self.assertTrue(edit(stale, **draft)["conflict"])
        stale["summary"] = "third edit"
        self.assertTrue(edit(stale, **draft)["updated"])
        self.assertFalse(edit(stale, summary=" mine ", bibliography="a\nb")["updated"])
        self.assertTrue(edit({}, note="another")["updated"])
        doc = self.call("detail", id=key)
        self.assertEqual(doc["summary"], "mine")
        self.assertEqual(len(doc["files"]), 2)
        self.assertEqual(
            [a["value"] for a in doc["annotations"] if a["field"] == "note"], ["once", "another"]
        )
        first = dict(authors=original["authors"])
        self.assertTrue(edit(first, authors="甲，乙")["updated"])
        self.assertFalse(edit(first, authors="甲, 乙")["updated"])
        self.assertEqual(edit(first, authors="丙")["current"], {"authors": ["甲", "乙"]})
        with self.assertRaises(RunError):
            edit({}, title="invalid")

    def test_match_compares_only_the_edited_entry_under_the_write_lock(self):
        key, digest = self.upload()
        first, _ = self.upload(TEXT)
        second, _ = self.upload("Another source")
        row = self.call("detail", id=key)["index"][digest]["bibliography"][0]
        self.call("annotate", id=key, fields=dict(bibliography=row["text"]))
        for selector in (dict(match_key=row["match_key"]), dict(entry=row["text"])):
            edit = dict(id=key, expected_target="", **selector)
            self.assertTrue(self.call("match", target=first, **edit)["updated"])
            self.assertFalse(
                self.call("match", id=key, target=first, expected_target=first, **selector)["updated"]
            )
            conflict = self.call("match", target=second, **edit)
            self.assertEqual(conflict, dict(id=key, updated=False, conflict=True, current=first))
            self.assertEqual(self.call("match", target=first, **edit), dict(id=key, updated=False))
            self.call("match", id=key, target=second, expected_target=first, **selector)
            self.assertEqual(self.call("match", target="", **edit)["current"], second)
        doc = self.call("detail", id=key)
        self.assertEqual(doc["manualReferences"][0]["doc"], second)
        self.assertEqual(doc["index"][digest]["bibliography"][0]["doc"], second)

    def test_extracted_matches_survive_reparse_and_are_independent_from_manual_lines(self):
        key, digest = self.upload()
        target, _ = self.upload(TEXT)
        alternate, _ = self.upload("Another target")

        def entry(doc):
            return doc["index"][digest]["bibliography"][0]

        original = entry(self.call("detail", id=key))
        token = original["match_key"]
        self.call("annotate", id=key, fields=dict(bibliography=original["text"]))
        self.call("match", id=key, entry=original["text"], target=alternate)
        self.call("match", id=key, match_key=token, target=target)
        parsed = self.call("parse", id=key)
        self.assertEqual(entry(parsed), dict(original, doc=target))
        self.assertEqual(parsed["manualReferences"][0]["doc"], alternate)
        self.assertEqual(self.call("search", query="abc")["items"][0]["id"], target)
        for change in (
            dict(match_key="stale"),
            dict(entry=original["text"]),
            dict(target=key),
            dict(target="gone"),
        ):
            with self.assertRaises(RunError):
                self.call("match", **{**dict(id=key, match_key=token, target=target), **change})
        self.call("match", id=key, match_key=token, target="")
        self.assertNotIn("doc", entry(self.call("detail", id=key)))
        self.assertEqual(self.call("detail", id=key)["manualReferences"][0]["doc"], alternate)
        self.assertEqual(self.call("original", id=key, digest=digest)[0], TEX.encode())

    def test_extracted_match_ignores_line_moves_and_rejects_ambiguous_or_changed_entries(self):
        key, digest = self.upload()
        target, _ = self.upload(TEXT)
        doc = self.call("detail", id=key)
        row = doc["index"][digest]["bibliography"][0]
        token = row["match_key"]
        row["line"] += 5
        self.assertEqual(next(references._citation_keys(doc))[1], token)
        row["text"] += " new"
        self.assertNotEqual(next(references._citation_keys(doc))[1], token)
        duplicate = TEX.replace(r"\bibitem{abc}", "\\bibitem{abc} An unresolved citation.\n\\bibitem{abc}")
        source = self.call("upload", file=dict(name="duplicate.tex", content=duplicate))
        block = next(iter(self.call("detail", id=source["id"])["index"].values()))
        self.assertEqual(len(block["bibliography"]), 2)
        self.assertTrue(all("match_key" not in r for r in block["bibliography"]))
        with self.assertRaises(RunError):
            self.call("match", id=source["id"], match_key=token, target=target)

    def test_explicit_unlink_suppresses_a_unique_automatic_citation_match(self):
        target, _ = self.upload()
        key, digest = self.upload("References\n[1] arXiv:2401.12337v2")
        (entry,) = self.call("detail", id=key)["index"][digest]["bibliography"]
        self.assertEqual(entry["doc"], target)
        self.call("match", id=key, match_key=entry["match_key"], target="")
        (updated,) = self.call("parse", id=key)["index"][digest]["bibliography"]
        self.assertNotIn("doc", updated)
        self.assertEqual(updated["arxiv"], "2401.12337v2")

    def test_project_match_suggests_only_the_confirmed_companion_edition_without_binding(self):
        def pdf(name, pages, text, title):
            file = references.papers._save(
                self.home, b"%PDF-" + name.encode(), name + ".pdf.txt", text, "", format="pdf", pages=pages
            )
            return self.call(
                "upload",
                file=dict(name=file["name"], content=text, origin=references.receipt(self.home, file)),
                fields=dict(title=title, authors="Alice"),
            )

        title = "Stability of optimal couplings"
        versions = [
            "同时最优的耦合有多少个，初稿，第 3 页，定理 2，2026。",
            "同时最优的耦合有多少个，修订稿，第 5 页，定理 3，2026。",
        ]
        targets = [pdf(str(p), p, str(p), "Couplings")["id"] for p in (3, 6)]
        tex = "\n".join(r"\bibitem{key%d} " % i + s for i, s in enumerate(versions))
        peer = self.call(
            "upload", file=dict(name="paper.tex", content=tex), fields=dict(title=title, authors="Alice")
        )
        refs = next(iter(peer["index"].values()))["bibliography"]
        for row, target in zip(refs, targets):
            self.call("match", id=peer["id"], match_key=row["match_key"], target=target)
        labels = self.call("detail", id=peer["id"])["matchedSources"]
        self.assertEqual(
            {d["id"]: d["files"] for d in labels},
            {k: [dict(name=f"{p}.pdf.txt", fmt="pdf", pages=p)] for k, p in zip(targets, (3, 6))},
        )
        lines = [*versions, versions[0].replace("3 页", "4 页"), versions[1].replace("2026", "2025")]
        text = "References\n" + "\n".join(f"[{n}] " + s.replace(" ", "") for n, s in enumerate(lines, 1))
        source = pdf("paper", 4, text, title)
        rows = next(iter(source["index"].values()))["bibliography"]
        key = source["id"]

        def hint(i):
            return self.call("list", match_source=key, match_key=rows[i]["match_key"]).get("suggestion")

        with patch.object(references, "_card", wraps=references._card) as card:
            self.assertNotIn("suggestion", self.call("list"))
            self.assertFalse(any(len(c.args) > 2 for c in card.call_args_list))
        self.assertEqual([hint(i) for i in range(4)], [dict(id=k, fmt="tex") for k in targets] + [None, None])
        self.assertEqual(self.call("detail", id=key)["linkedCount"], 0)
        self.assertNotIn("suggestion", self.call("list", match_source=key, match_key="stale"))
        # Respect an explicit unlink on either side, even when the text still agrees.
        self.call("match", id=key, match_key=rows[0]["match_key"], target="")
        self.assertIsNone(hint(0))
        self.call("match", id=peer["id"], match_key=refs[1]["match_key"], target="")
        self.assertIsNone(hint(1))
        self.call("match", id=peer["id"], match_key=refs[1]["match_key"], target=targets[1])
        self.call("annotate", id=peer["id"], fields=dict(authors="Bob"))
        self.assertIsNone(hint(1))
        self.call("annotate", id=peer["id"], fields=dict(authors="Alice"))
        self.assertEqual(hint(1), dict(id=targets[1], fmt="tex"))
        self.call(
            "upload",
            file=dict(name="another.tex", content=tex + "\n"),
            fields=dict(title=title, authors="Alice"),
        )
        self.assertIsNone(hint(1))

    def test_batch_copy_rebinds_confirmed_pairs_only_in_destination(self):
        key, digest = self.upload()
        (extracted,) = self.call("detail", id=key)["index"][digest]["bibliography"]
        target, _ = self.upload("研讨稿\n原文", auto=False)
        third, _ = self.upload("未复制的文献\n全文", auto=False)
        self.call("match", id=key, match_key=extracted["match_key"], target=target)
        self.call("annotate", id=key, fields=dict(bibliography="A\n A \nB"))
        for line, dest in (("A", target), ("B", third)):
            self.call("match", id=key, entry=line, target=dest)
        self.call("cite", id=key, digest=digest, goal=self.journal.info()["goal"], line=1)
        dst = commission.create(self.home, dict(problem="isolated", files=[], system_env="basic"))["id"]

        def local(action, **args):
            return references.dispatch(self.home, dict(run=dst, action=action, **args))

        items = [{"action": "copy", "from": self.run_id, "id": doc} for doc in (key, target)]
        job = local("batch", items=items)["job"]
        end = time.monotonic() + 10
        while (batch := local("batch_status", job=job))["state"] != "completed" and time.monotonic() < end:
            time.sleep(0.03)
        self.assertEqual([r["state"] for r in batch["items"]], ["done", "done"])
        self.assertNotIn("_copy", json.dumps(batch))
        copied = local("detail", id=key)
        self.assertEqual(copied["index"][digest]["bibliography"][0]["doc"], target)
        first, second = copied["manualReferences"]
        self.assertEqual(first["doc"], target)
        self.assertNotIn("doc", second)
        self.assertFalse(copied["citations"])
        local("match", id=key, entry="A", target="")
        self.assertEqual(self.call("detail", id=key)["manualReferences"][0]["doc"], target)

    def test_manual_references_require_confirmation_and_do_not_copy_project_state(self):
        key, _ = self.upload(TEXT)
        target, _ = self.upload(TEX)
        self.call("annotate", id=key, fields=dict(bibliography="outdated"))
        self.call(
            "annotate",
            id=key,
            fields=dict(bibliography="arXiv:2401.12337v2", authors="甲，乙、丙;丁", note="private note"),
        )
        doc = self.call("detail", id=key)
        self.assertEqual(doc["authors"], ["甲", "乙", "丙", "丁"])
        (entry,) = doc["manualReferences"]
        self.assertNotIn("doc", entry)
        self.assertEqual(entry["candidate"], target)
        for invalid in (key, "unknown"):
            with self.assertRaises(RunError):
                self.call("match", id=key, entry=entry["text"], target=invalid)
        with self.assertRaises(RunError):
            self.call("match", id=key, entry="outdated", target=target)
        self.call("match", id=key, entry=entry["text"], target=target)
        self.assertEqual(self.call("detail", id=key)["manualReferences"][0]["doc"], target)
        dst = commission.create(self.home, dict(problem="isolated", files=[], system_env="basic"))["id"]
        references.dispatch(self.home, {"action": "copy", "from": self.run_id, "id": key, "run": dst})
        copy = references.dispatch(self.home, dict(action="detail", id=key, run=dst))
        self.assertEqual(copy["bibliography"], entry["text"])
        self.assertFalse(copy["annotations"])
        self.assertNotIn("doc", copy["manualReferences"][0])
        self.assertNotIn("candidate", copy["manualReferences"][0])
        self.call("match", id=key, entry=entry["text"], target="")
        self.assertNotIn("doc", self.call("detail", id=key)["manualReferences"][0])

    def test_module_upgrade_only_rebuilds_the_outdated_section(self):
        key, digest = self.upload()
        with references._store(self.journal.path) as db:
            body = json.loads(db.execute("SELECT body FROM analysis WHERE digest=?", (digest,)).fetchone()[0])
            body["versions"]["bibliography"] = 0
            body["bibliography"] = []
            db.execute("UPDATE analysis SET version='old',body=? WHERE digest=?", (json.dumps(body), digest))
        with (
            patch.object(reference_index, "_metadata", side_effect=AssertionError),
            patch.object(reference_index, "_tex_index", side_effect=AssertionError),
        ):
            doc = self.call("detail", id=key)
        self.assertEqual(doc["refCount"], 1)
        self.assertEqual(doc["mathCount"], 1)

    def test_deferred_parse_retry_and_cache(self):
        with patch.object(reference_index, "parse", side_effect=ValueError("bad index")) as parser:
            key, digest = self.upload(auto=False)
            doc = self.call("detail", id=key)
            self.assertEqual(doc["status"], "pending")
            self.assertFalse(doc["index"][digest]["math"])
            self.assertEqual(self.call("list")["items"][0]["status"], "pending")
            parser.assert_not_called()
            failed = self.call("parse", id=key)
            self.assertEqual(failed["status"], "failed")
            self.assertEqual(failed["files"][0]["status"], "failed")
            self.assertEqual(parser.call_count, 1)
        with patch.object(reference_index, "parse", wraps=reference_index.parse) as parser:
            doc = self.call("parse", id=key)
            self.assertEqual(doc["mathCount"], 1)
            self.assertEqual(self.call("parse", id=key)["index"], doc["index"])
            self.assertEqual(self.upload(), (key, digest))
            self.assertEqual(parser.call_count, 1)
        self.assertEqual(self.call("original", id=key, digest=digest)[0], TEX.encode())

    def test_pilot_extraction_validates_positions_and_deduplicates(self):
        key, digest = self.upload(TEXT)
        self.call("annotate", id=key, fields={"title": "人工题名"})
        result = dict(
            title="Sample notes",
            authors=["Alice", "Invented"],
            year="2099",
            doi="10.1234/fake",
            math=[
                claim(0, 0),
                claim(3, 3),
                claim(4, 4, 5, 5),
                claim(4, 4),
                claim(6, 6, 7, 80),
                claim(7, 6),
                claim(8, 80),
                claim(99, 99),
            ],
            bibliography=[dict(line=i, key="ref", title="Unnumbered citation") for i in (7, 7, 100)],
        )
        with patch.object(reference_enrich, "_ask", return_value=result) as ask:
            first = self.call("deep", id=key)
            again = self.call("deep", id=key)
            self.assertEqual(ask.call_count, 2)
        self.assertEqual(first["index"], again["index"])
        self.assertEqual((again["title"], again["authors"]), ("人工题名", ["Alice"]))
        self.assertFalse(again.get("year") or again.get("doi"))
        self.assertEqual((again["mathCount"], again["refCount"]), (3, 1))
        a, b, c = again["index"][digest]["math"]
        self.assertEqual(a["kind"], "theorem")
        self.assertEqual((b["line"], b["proof"], b["proofEnd"], b["actor"]), (4, 5, 5, "Pilot"))
        self.assertEqual((c["line"], c["proof"], c["proofEnd"]), (6, 0, 0))
        (entry,) = again["index"][digest]["bibliography"]
        self.assertEqual(
            (entry["actor"], entry["arxiv"], entry["text"]), ("Pilot", "2210.09581", TEXT.splitlines()[6])
        )
        self.assertEqual(self.call("original", id=key, digest=digest)[0], TEXT.encode())
        (listed,) = self.call("list")["items"]
        self.assertEqual((listed["mathCount"], listed["refCount"]), (3, 1))
        self.assertEqual(again["linkedCount"], 1)

    def test_model_failure_read_only_and_concurrent_edits_keep_original(self):
        key, digest = self.upload(TEXT)
        before = self.call("detail", id=key)
        with (
            patch.object(reference_enrich, "_ask", side_effect=RunError("offline")),
            self.assertRaises(RunError),
        ):
            self.call("deep", id=key)
        self.assertEqual(self.call("detail", id=key), before)

        def edit(*args):
            self.call("annotate", id=key, fields={"title": "修订后的题名"})
            return dict(math=[claim(4, 4)])

        with patch.object(reference_enrich, "_ask", side_effect=edit), self.assertRaises(RunError):
            self.call("deep", id=key)
        current = self.call("detail", id=key)
        self.assertEqual(current["index"], before["index"])
        self.assertEqual(current["title"], "修订后的题名")
        with pilot._store(self.home) as db:
            db.execute("UPDATE preferences SET access='read'")
        with self.assertRaisesRegex(RunError, "只读"):
            self.call("deep", id=key)
        self.assertEqual(self.call("original", id=key, digest=digest)[0], TEXT.encode())

    def test_session_and_pilot_use_the_same_citation_label_and_proof_ranges(self):
        key, digest = self.upload()
        main, _ = self.upload("References\n[WZ2] A reference. arXiv:2401.12337")
        project = ProofProject.open(self.journal.project, recover=False)
        with Session._internal(self.journal, project, "owner") as owner:
            (found,) = owner._model_call("reference.search", id="", query="WZ2 定理 5.2")["items"]
            self.assertEqual((found["id"], found["hit"]["line"]), (key, 9))
            (match,) = owner._model_call("reference.index", id=key, scope="math", start=0, query="bound")[
                "items"
            ]
            self.assertEqual((match["digest"], match["line"], match["end"]), (digest, 9, 11))
            for query in ("Theorem 5.2, Step 4", "定理 5.2 第四步"):
                result = owner._model_call("reference.index", id=key, scope="math", start=0, query=query)
                self.assertEqual(result["items"], [match])
            snippet = owner._model_call(
                "reference.read",
                id=key,
                digest=digest,
                start=match["proof"],
                end=match["proofEnd"],
                cursor="",
            )
            self.assertEqual(snippet["excerpt"][1], [13, "The argument."])
            (ref,) = owner._model_call("reference.index", id=main, scope="bibliography", start=0, query="")[
                "items"
            ]
            self.assertEqual((ref["key"], ref["doc"]), ("WZ2", key))
        tools = PilotTools(self.home, self.run_id, [], "查询定理")
        (row,) = tools.lookup(
            dict(kind="reference_index", key=key, scope="math", start=0, query="Theorem 5.2")
        )["items"]
        self.assertEqual(row, match)
        self.assertEqual(
            tools.lookup(
                dict(
                    kind="reference_read",
                    key=key,
                    digest=digest,
                    cursor="",
                    start=row["proof"],
                    end=row["proofEnd"],
                )
            )["excerpt"],
            snippet["excerpt"],
        )
        self.assertFalse(
            tools.lookup(dict(kind="reference_index", key=key, scope="math", start=1, query=""))["items"]
        )
