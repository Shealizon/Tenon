"""Original source locations, bounded results and stable, versioned pagination."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tenon_runtime.protocol import paper_context
from tenon_runtime.source import _load, source_lookup
from tenon_runtime.state import RunError, encode


class SourcePresets(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "paper.tex"

    def read(self, **args):
        return source_lookup(self.path, "source.read", args)

    def pages(self, tool="source.read", **args):
        seen = set()
        while True:
            page = source_lookup(self.path, tool, args)
            self.assertLessEqual(len(encode(page)), 24000)
            self.assertLessEqual(len(page.get("excerpt", [])), 220 if page.get("outline") else 180)
            yield page
            if not page["truncated"]:
                self.assertNotIn("next_cursor", page)
                return
            cursor = page["next_cursor"]
            self.assertNotIn(cursor, seen)
            seen.add(cursor)
            args["cursor"] = cursor

    def test_label_includes_remote_proof_refs_and_nested_equation(self):
        self.path.write_text(r"""% \label{thm:A}
\section{Theorem}
\begin{theorem}[A]\label{thm:A}
See \eqref{eq:B}. % \ref{omit}
\begin{equation}\label{eq:B}
0 = 0
\end{equation}
\end{theorem}

\section{Proof}\label{sec:later}
\begin{proof}[Proof of Theorem~\ref{thm:A}]
Use \cref{lem:C,lem:D} and \eqref{eq:B}.
\end{proof}
\begin{lemma}\label{lem:C}
C
\end{lemma}
% Comment is not intervening text.
\begin{proof}
C.
\end{proof}
""")
        row = self.read(label="thm:A")
        self.assertEqual(row["statement"], {"start": 3, "end": 8})
        self.assertEqual(row["proof"], [{"start": 11, "end": 13}])
        self.assertEqual([i for i, _ in row["excerpt"]], [3, 4, 5, 6, 7, 8, 11, 12, 13])
        self.assertEqual(
            row["refs"],
            [
                dict(line=4, label="eq:B", targets=[5]),
                dict(line=12, label="lem:C", targets=[14]),
                dict(line=12, label="lem:D", targets=[]),
            ],
        )
        self.assertEqual(self.read(label="thm:A", include=["refs"])["refs"], row["refs"])
        self.assertEqual(self.read(label="thm:A", include=["refs"])["excerpt"], [])
        self.assertEqual(self.read(label="lem:C", include=["proof"])["excerpt"][0][0], 18)
        self.assertEqual(self.read(label="eq:B")["statement"], {"start": 5, "end": 7})
        self.assertEqual(self.read(label="omit")["status"], "not_found")
        self.assertEqual(self.read(section="sec:later")["section"], {"start": 10, "end": 20})

    def test_sections_duplicates_and_search(self):
        self.path.write_text(r"""\section{A}\label{s:a}
\begin{lemma}\label{repeat} apple\end{lemma}
\subsection{Within}
apple
\section{A}\label{s:b}
\begin{lemma}\label{repeat} apple\end{lemma}
apple
apple
""")
        self.assertEqual(self.read(label="repeat")["status"], "ambiguous")
        self.assertEqual(len(self.read(section="A")["candidates"]), 2)
        self.assertEqual(self.read(section="5", label="repeat")["statement"]["start"], 6)
        self.assertEqual(self.read(section="s:a", label="repeat")["statement"]["start"], 2)
        self.assertEqual(self.read(section="s:a")["section"]["end"], 4)
        searches = list(self.pages("source.search", query="apple", limit=1, section="s:b"))
        self.assertEqual([x["matches"][0]["line"] for x in searches], [6, 7, 8])
        with self.assertRaises(RunError):
            source_lookup(
                self.path,
                "source.search",
                dict(query="apple", section="s:a", cursor=searches[0]["next_cursor"]),
            )
        self.assertEqual(self.read(section="missing")["status"], "not_found")

    def test_declared_environments_and_single_line_proofs(self):
        self.path.write_text(r"""\newtheorem{fact}{Fact}
\section{A}\label{A}
\begin{fact}\label{fact:x}
Something.\end{fact}\begin{proof}Immediate.\end{proof}
""")
        row = self.read(label="fact:x", section="A")
        self.assertEqual(row["proof"], [dict(start=4, end=4)])
        self.assertEqual([n for n, _ in row["excerpt"]], [3, 4])

    def test_search_pages_honor_total_budget_and_partial_ties(self):
        self.path.write_text(("search " + "\t" * 700 + "\n") * 150)
        pages = list(self.pages("source.search", query="search", section="", limit=100))
        self.assertGreater(len(pages), 3)
        self.assertEqual([m["line"] for page in pages for m in page["matches"]], list(range(1, 151)))

    def test_long_read_including_spans_refs_oversized_line_and_paged_outline(self):
        long = '\\字"\t' * 17000
        body = (
            [r"\begin{lemma}\label{lem:X}"]
            + ["Line " + str(i) for i in range(202)]
            + [long, r"\end{lemma}", "", r"\begin{proof}"]
            + [r"\ref{item:%d}" % i for i in range(590)]
            + [r"\end{proof}"]
        )
        self.path.write_text("\n".join(body))
        rows, refs = {}, []
        for page in self.pages(label="lem:X", include=["statement", "proof", "refs"]):
            for k, (n, line) in enumerate(page["excerpt"]):
                self.assertEqual(page.get("first_column", 1) if not k else 1, len(rows.get(n, "")) + 1)
                rows[n] = rows.get(n, "") + line
            refs.extend(r["label"] for r in page["refs"])
        self.assertEqual(rows, {n: x for n, x in enumerate(body, 1) if x})
        self.assertEqual(refs, ["item:%d" % n for n in range(590)])
        self.path.write_text("\n".join(r"\section{Title %d}" % n for n in range(750)))
        outline = list(self.pages(label="", section="", include=[], cursor=""))
        self.assertEqual(outline[0], paper_context(self.path))
        self.assertEqual([n for r in outline for n, _ in r["excerpt"]], list(range(1, 751)))
        self.assertEqual(self.read(start=300, end=301, include=[])["excerpt"][0][0], 300)

    def test_shared_snapshot_and_invalidation(self):
        self.path.write_text("old\n" * 500)
        misses = _load.cache_info().misses
        with ThreadPoolExecutor(4) as workers:
            rows = list(workers.map(lambda _: self.read(), range(16)))
        self.assertEqual(_load.cache_info().misses, misses + 1)
        rows[0]["excerpt"][0][1] = "changed by caller"
        self.assertEqual(rows[-1]["excerpt"][0][1], "old")
        other = self.path.with_name("new.tex")
        other.write_text("new\n" * 500)
        other.replace(self.path)
        self.assertNotEqual(rows[0]["version"], self.read()["version"])
        with self.assertRaisesRegex(RunError, "版本"):
            self.read(cursor=rows[0]["next_cursor"])
        self.assertEqual([n for r in self.pages() for n, _ in r["excerpt"]], list(range(1, 501)))
        self.path.unlink()
        self.path.symlink_to(self.path.with_name("missing"))
        self.assertIsNone(paper_context(self.path))
        with self.assertRaises(RunError):
            self.read()

    def test_bounds_and_text_fallback(self):
        self.path.write_text("a\nb\n" * 100)
        for args in [
            dict(start=0),
            dict(end=181),
            dict(start=5, end=1),
            dict(start=1, label="a"),
            dict(include=["unknown"]),
        ]:
            with self.assertRaises(RunError):
                self.read(**args)
        for args in [dict(limit=0), dict(limit=101), dict(cursor="bad"), dict(query="a\nb")]:
            with self.assertRaises(RunError):
                source_lookup(self.path, "source.search", {"query": "a", **args})
        row = source_lookup(None, "source.read", {"start": 2}, text="first\r\nlast", source="task")
        self.assertEqual(row["excerpt"], [[2, "last"]])
        self.assertEqual(row["source"], "task")
