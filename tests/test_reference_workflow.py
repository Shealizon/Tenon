"""End-to-end reference workflows with real temporary storage and no network or LLM."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import Session, commission, pilot, reference_enrich, reference_index, references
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
