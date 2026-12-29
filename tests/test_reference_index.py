"""Navigation hints only. All fixtures are local, with no TeX execution or network."""

import unittest

from tenon_runtime.reference_index import normalize_title, parse


class PaperIndex(unittest.TestCase):
    def test_interactive_previews_retain_original_body_lines(self):
        import sqlite3

        from tenon_runtime.references import _hash, _previews

        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.execute("CREATE TABLE files(doc,digest,raw,content)")
        for fmt, text, first in (
            ("pdf", "【PDF 第 1 页】\n推论1 (甲). 结论。\n其中 r 取极大点。\n证明. 略。", 3),
            ("tex", "\\begin{lemma}\n\\label{a}\n% Comment\n\n其中 r 取极大点。\n\\end{lemma}", 5),
        ):
            digest = _hash(text)
            db.execute("INSERT INTO files VALUES ('doc',?,null,?)", (digest, text))
            index = parse(text, fmt)
            file = dict(digest=digest, fmt=fmt, pages=1, size=len(text))
            _previews(db, dict(id="doc", index={digest: index}, files=[file], citations=[]))
            (entry,) = index["math"]
            rows = entry.get("bodyPreview", entry["preview"]).split("\n")
            offset = next(i for i, s in enumerate(rows) if "极大点" in s)
            self.assertEqual(entry.get("bodyLine", entry["line"]) + offset, first)
            self.assertNotIn("证明", entry["preview"])

    def test_only_cited_external_keys_with_original_line_numbers(self):
        index = parse(
            r"""\addbibresource[location=local]{refs/lecture.bib}
\verb|\cite{skip}| \nocite{*} \parencite[see][p. 3]{known,
  a, b}
\cite{a,c}
\bibitem{known} X.""",
            "tex",
        )
        self.assertEqual(index["external"], dict(files=["refs/lecture.bib"], keys={"a": 2, "b": 2, "c": 4}))

    def test_tex_front_matter_and_identifiers(self):
        idx = parse(
            r"""% arXiv:2401.12337v2
% \title{Ignored}
\title[Short]{The affine dimension of
finite sets in $\mathbb{R}^3$}
\author{A\thanks{Grant {A}} \and B}
\author{C}
\date{June 7, 2024}
\doi{10.12345/xyz.abc}
\begin{abstract}A result
for $d=3$.\end{abstract}
\begin{thebibliography}{3}
\bibitem[W]{WZ} A and B. A sample paper.
arXiv:2210.09581v2.
% \bibitem{ignored}
\bibitem{x} X, “Another paper,” doi:10.1234/X-1.
\bibitem{y} Y. \url{https://arxiv.org/pdf/2401.12337v2.pdf}
\end{thebibliography}
""",
            "tex",
        )
        self.assertEqual(
            idx["meta"],
            dict(
                title=r"The affine dimension of finite sets in $\mathbb{R}^3$",
                authors=["A", "B", "C"],
                doi="10.12345/xyz.abc",
                year="2024",
                summary="A result for $d=3$.",
                arxiv="2401.12337v2",
            ),
        )
        self.assertEqual(
            normalize_title(idx["meta"]["title"]),
            normalize_title(r"The affine dimension of finite sets in $\RR^3$"),
        )
        w, x, y = idx["bibliography"]
        self.assertEqual((w["key"], w["line"], w["arxiv"]), ("WZ", 12, "2210.09581v2"))
        self.assertEqual((x["title"], x["doi"]), ("Another paper", "10.1234/X-1"))
        self.assertEqual((y["arxiv"], y["url"]), ("2401.12337v2", "https://arxiv.org/pdf/2401.12337v2.pdf"))
        self.assertFalse(idx["truncated"])

    def test_only_tex_layout_can_separate_an_adjacent_proof(self):
        paper = r"""\begin{proposition}
A.
\end{proposition}
LAYOUT
\begin{proof}Done.\end{proof}"""
        for gap in ("", r"\newpage", r"\clearpage % comment", r"\pagebreak[3]", "% skipped"):
            text = paper.replace("LAYOUT", gap)
            stale = dict(parse(text, "tex"), math=[])
            stale["versions"]["math"] -= 1
            [claim] = parse(text, "tex", previous=stale)["math"]
            self.assertEqual((claim["line"], claim["proof"]), (1, 5))
        for gap in (r"\newpage more", r"\section{Other}", r"\begin{lemma}B.\end{lemma}"):
            first = parse(paper.replace("LAYOUT", gap), "tex")["math"][0]
            self.assertEqual(first["proof"], 0)

    def test_numbered_custom_environments_and_proof_ranges(self):
        idx = parse(
            r"""\newtheorem{custom}{Theorem}
\numberwithin{custom}{section}
\newtheorem{aux}[custom]{Lemma}
\newtheorem*{unnum}{Remark}
\setcounter{section}{4}
\section{Construction}
\subsection{Notation}
\begin{aux}[Bound]\label{first}
\begin{equation}\label{eq:1}x = 0\end{equation}
\end{aux}
% \begin{aux}\end{aux}
\begin{proof}Done.\end{proof}
\begin{unnum}No index.\end{unnum}
\begin{custom}\label{main}
\begin{enumerate}\item \label{child}Child\end{enumerate}
\end{custom}
\begin{proof}[Proof of Theorem \ref{other}]\end{proof}
\section{A later argument}
We begin the proof of Theorem~\ref{main}.
To complete the proof of Theorem \ref{main} we need one more step.
This completes the proof of Theorem \ref{main}.
\begin{aux}\end{aux}
\appendix\section{Details}\begin{custom}\end{custom}
""",
            "tex",
        )
        a, b, c, d, e = idx["math"]
        self.assertEqual(
            a,
            dict(
                kind="lemma",
                number="5.1",
                title="Bound",
                label="first",
                line=8,
                end=10,
                proof=12,
                proofEnd=12,
            ),
        )
        self.assertEqual((b["kind"], b["number"]), ("remark", ""))
        self.assertEqual((c["kind"], c["number"], c["label"]), ("theorem", "5.2", "main"))
        self.assertEqual((c["proof"], c["proofEnd"]), (19, 21))
        self.assertEqual((d["number"], e["number"]), ("6.1", "A.1"))

    def test_joint_proof_headings_keep_each_distinct_range_and_ignore_body_references(self):
        text = r"""\begin{theorem}\label{main}Main.\end{theorem}
\begin{remark}\label{gradient}Estimate.\end{remark}
\begin{remark}\label{sharp}Bound.\end{remark}
\begin{lemma}\label{used}Tool.\end{lemma}
\begin{proof}[Proof of Theorem~\ref{main} and Remark~\ref{gradient}]
Apply \ref{used}.
\end{proof}
\begin{proof}[Proof of sharpness (Remarks~\ref{gradient} and \ref{sharp}, see \ref{gradient})]
Done.
\end{proof}"""
        a, b, c, d = parse(text, "tex")["math"]
        self.assertEqual((a["proof"], a["proofEnd"]), (5, 7))
        self.assertEqual(b["proofs"], [dict(start=5, end=7), dict(start=8, end=10)])
        self.assertEqual((b["proof"], b["proofEnd"]), (0, 0))
        self.assertEqual((c["proof"], c["proofEnd"]), (8, 10))
        self.assertFalse(d["proof"] or d.get("proofs"))

    def test_section_and_remote_label_do_not_capture_primed_theorem(self):
        idx = parse(
            r"""\begin{lemma}\label{L}L\end{lemma}
\begin{theorem}\label{T}T\end{theorem}
\begin{proof}[Proof of \ref{L}]L.\end{proof}
\section{Proof of Theorem \ref{T}}
Argument.
\section{Corollaries}
\begin{proof}[Proof of Theorem \ref{T}$'$]
Other proof.
\end{proof}""",
            "tex",
        )
        a, b = idx["math"]
        self.assertEqual((a["proof"], a["proofEnd"]), (3, 3))
        self.assertEqual((b["proof"], b["proofEnd"]), (4, 5))

    def test_tex_completion_is_separate_from_the_adjacent_proof(self):
        text = r"""\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newcommand{\ft}[1]{\par\smallskip\textbf{\color{accent}#1}\par}
\setcounter{section}{2}
\begin{theorem}Main.\end{theorem}
\setcounter{section}{4}
\begin{proposition}Tool.\end{proposition}
\begin{proof}Done.\end{proof}
\ft{Completion of Theorem 2.1}
Apply the tool.
\begin{equation}\label{eq:a} a = b \end{equation}
This completes the proof.
Further discussion."""
        a, b = parse(text, "tex")["math"]
        self.assertEqual((a["number"], a["proof"], a["proofEnd"]), ("2.1", 0, 0))
        self.assertEqual((a["completion"], a["completionEnd"]), (9, 12))
        self.assertEqual(a["completionTitle"], "Completion of Theorem 2.1")
        self.assertEqual((b["number"], b["proof"], b["proofEnd"]), ("4.1", 8, 8))
        self.assertNotIn("completion", b)
        discussion = text.replace("This completes the proof.", r"\ft{Discussion}")
        self.assertEqual(parse(discussion, "tex")["math"][0]["completionEnd"], 11)
        for macro in (
            "",
            r"\newcommand{\ft}[1]{\footnote{#1}}",
            r"\newcommand{\ft}[1]{\par\textbf{See #1}\par}",
            text.splitlines()[2] + "\n" + r"\renewcommand{\ft}[1]{\footnote{#1}}",
        ):
            other = text.replace(text.splitlines()[2], macro)
            self.assertNotIn("completion", parse(other, "tex")["math"][0])

    def test_tex_completion_keeps_existing_proof_ranges(self):
        text = r"""\newtheorem{theorem}{Theorem}
\begin{theorem}\label{T}Main.\end{theorem}
\begin{proof}[Proof of \ref{T}]First case.\end{proof}
\begin{proof}[Proof of \ref{T}]Second case.\end{proof}
\paragraph*{Conclusion of the proof of Theorem~1}
Last case.

\section{Applications}"""
        (a,) = parse(text, "tex")["math"]
        self.assertEqual(a["proofs"], [dict(start=3, end=3), dict(start=4, end=4)])
        self.assertEqual((a["completion"], a["completionEnd"]), (5, 6))

    def test_pdf_completion_preserves_original_title_and_rebuilds_v8(self):
        text = """Theorem 2.1. Main.
【PDF 第 4 页】
Proposition4.1(Tool). Estimate.
Proof. Done. □
Completion ofTheorem2.1
Apply (7).
Thisprovesthe claim andcompletes the proof.
Corollary4.2. Next."""
        previous = parse(text, "pdf")
        previous["versions"]["math"] = 8
        previous["math"] = []
        a, b, c = parse(text, "pdf", previous=previous)["math"]
        self.assertEqual((a["completion"], a["completionEnd"]), (5, 7))
        self.assertEqual(a["completionTitle"], "Completion ofTheorem2.1")
        self.assertEqual((a["proof"], b["proof"], b["proofEnd"], c["proof"]), (0, 4, 4, 0))
        for title in ("完成定理 2.1 的证明", "定理2.1的证明（完）", "定理 2.1 证明收尾"):
            a, b, c = parse(text.replace("Completion ofTheorem2.1", title), "pdf.txt")["math"]
            self.assertEqual((a["completion"], a["completionTitle"]), (5, title))

    def test_continuation_requires_an_explicit_finish_before_the_next_statement(self):
        for title in ("定理 2.1 的证明续", "定理2.1的证明（续）"):
            text = f"定理 2.1. 主结论。\n{title}\n尚未证毕。\n引理 2.1. 工具。\n证明. 证毕。"
            self.assertNotIn("completion", parse(text, "pdf")["math"][0])
            a, b = parse(text.replace("尚未证毕。", "余下情形。证毕。"), "pdf")["math"]
            self.assertEqual((a["completion"], a["completionEnd"], b["proof"]), (2, 3, 5))
        tex = r"""\newtheorem{thm}{定理}
\begin{thm}主结论。\end{thm}
\textbf{定理 1 的证明续}
余下情形。\qed"""
        self.assertEqual(parse(tex, "tex")["math"][0]["completionEnd"], 4)
        self.assertNotIn("completion", parse(tex.removesuffix(r"\qed"), "tex")["math"][0])

    def test_completion_requires_unique_standalone_heading_and_matching_target(self):
        heading = "Completion of Theorem 2.1"
        for tail in (
            "See the " + heading,
            heading + " is deferred.",
            heading + "′",
            heading + "0",
            heading + " and Theorem 2.2",
            "Completion of Lemma 2.1",
            "References\n" + heading,
            heading + "\nDone.\nTheorem 2.1. Duplicate.",
            heading + "\nDone.\n" + heading,
            heading + "\nLemma 2.2. No body.",
        ):
            with self.subTest(tail=tail):
                for item in parse("Theorem 2.1. Main.\n" + tail + "\nDone.", "pdf")["math"]:
                    self.assertNotIn("completion", item)
        tex = r"""\newtheorem{theorem}{Theorem}
\begin{theorem}Main.\end{theorem}
% \textbf{Completion of Theorem 1}
\footnote{Completion of Theorem 1}
\section{Completion of Theorem 1$'$}
\begin{verbatim}
\paragraph{Completion of Theorem 1}
\end{verbatim}
Done."""
        self.assertNotIn("completion", parse(tex, "tex")["math"][0])

    def test_pdf_conservative_statement_and_citation_boundaries(self):
        idx = parse(
            """【PDF 第 1 页】
arXiv:2401.12337v2 [math.CA]
A sample article
Ada∗ Bea†
7 Jan 2024
Abstract
Summary.

1 Introduction
Theorem 1.1 is mentioned here.
Theorem 1.1. Here is a statement
spanning two lines.
Proof. A proof
ends here. □
Some text.
References
[1] Author. Title. arXiv:2210.09581,
2022.
【PDF 第 2 页】
[2] Author. Title. https://example.org.
""",
            "pdf",
        )
        self.assertEqual(idx["meta"]["authors"], ["Ada", "Bea"])
        (a,) = idx["math"]
        self.assertEqual((a["line"], a["end"], a["proof"], a["proofEnd"]), (11, 12, 13, 14))
        self.assertEqual([i["key"] for i in idx["bibliography"]], ["1", "2"])
        self.assertEqual(idx["bibliography"][1]["url"], "https://example.org/")

    def test_adjacent_statements_and_remote_pdf_proof(self):
        a, b = parse(
            r"\begin{lemma}L\end{lemma}\begin{theorem}T\end{theorem}\begin{proof}T.\end{proof}", "tex"
        )["math"]
        self.assertEqual((a["proof"], b["proof"]), (0, 1))
        a, b = parse("Lemma 1. L\nTheorem 1. T\nProof of Lemma 1. Done. ∎\nMore.\n", "pdf")["math"]
        self.assertEqual((a["proof"], a["proofEnd"], b["proof"]), (3, 3, 0))

    def test_running_heads_do_not_break_or_redirect_proofs(self):
        text = """【PDF 第 1 页】
Proposition 5.3 (First). Suppose
31

【PDF 第 2 页】
32 5. THE UNCERTAINTY PRINCIPLE
(1) For any p
some formula
Proof. A. ∎
Proposition 5.4 (Second). Suppose

【PDF 第 3 页】
5. THE UNCERTAINTY PRINCIPLE 33
One could similarly
extend this to a disc.
Proof. B. ∎
Proposition 5.5. Here
6. OTHER SECTION
Proof. Unrelated.
Proposition 5.6. Another.
Lemma 5.7. Next statement.
Proof. For lemma.
"""
        a, b, c, d, e = parse(text, "pdf")["math"]
        self.assertEqual((a["proof"], b["proof"], c["proof"], d["proof"], e["proof"]), (9, 16, 0, 0, 22))
        self.assertEqual((a["line"], b["line"]), (2, 10))

    def test_chinese_pdf_examples_and_stale_index(self):
        from tenon_runtime.references import _math_hits

        text = (
            "【PDF 第 2 页】\n例1 (固定无量纲参数). 令 d ↓ 0。\n"
            "例1 也说明，仅有 d → 0 不够。\n例如 1.2。\n参见例1。\n例 2.1（缩放）"
        )
        previous = parse(text, "pdf")
        previous["math"] = []
        previous["versions"]["math"] -= 1
        block = parse(text, "pdf", previous=previous)
        self.assertEqual(
            [(m["kind"], m["number"], m["title"], m["line"]) for m in block["math"]],
            [("example", "1", "固定无量纲参数", 2), ("example", "2.1", "缩放", 6)],
        )
        for query in ("例 1", "Example 1"):
            self.assertEqual([m["line"] for m in _math_hits({"index": {"a": block}}, query)], [2])

    def test_split_pdf_keyword_preserves_original_positions(self):
        source = "Theorem 2\nPropositi\non 5.4. Example.\nProof. Done.\nLemma\n5. Another."
        first, second = parse(source, "pdf")["math"]
        self.assertEqual((first["end"], first["proof"]), (1, 0))
        self.assertEqual((second["kind"], second["number"]), ("proposition", "5.4"))
        self.assertEqual((second["line"], second["end"], second["proof"]), (2, 3, 4))
        self.assertEqual(len(parse(source, "md")["math"]), 1)
        self.assertFalse(parse("Propositi\n【PDF 第 2 页】\non 5.4. Example.", "pdf")["math"])

    def test_proposition_shorthand(self):
        from tenon_runtime.references import _math_hits

        def hits(q, more=""):
            block = parse(
                "Proposition 5.4. A\nProposition 15.4. B\nProposition 5.40. C\nLemma 5.4. D\n" + more, "pdf"
            )
            return [m["line"] for m in _math_hits({"index": {"a": block}}, q)]

        for q in ("P5.4", "Prop. 5.4", "proposition 5.4", "P54", "命题 5.4"):
            self.assertEqual(hits(q), [1])
        self.assertEqual(hits("P154", "Proposition 1.54. Ambiguous"), [])
        self.assertEqual(hits("P54", "Proposition 54. Exact"), [5])

    def test_plain_notes_chinese_and_truncation(self):
        idx = parse(
            "# 题记\n作者：甲、乙\n## 引理 1.2（名称）\n正文\n证明：略。\n参考文献\n[ABC] 著者。\narXiv:2401.12337",
            "md",
        )
        self.assertEqual(idx["meta"], dict(title="题记", authors=["甲", "乙"]))
        (a,) = idx["math"]
        self.assertEqual((a["kind"], a["title"], a["line"], a["proof"]), ("lemma", "名称", 3, 5))
        self.assertEqual(idx["bibliography"][0]["arxiv"], "2401.12337")
        self.assertTrue(parse("Theorem 1. A\n" * 3000, "txt")["truncated"])
        self.assertEqual(parse("Not a paper", "txt")["meta"], {})

    def test_inert_malformed_input_and_shared_lines(self):
        idx = parse(
            r"""\write18{echo ignored}
\title{Unfinished
\begin{lemma}No label\end{lemma}
\begin{thebibliography}{2}\bibitem{a} A.\bibitem{b} B.\end{thebibliography}""",
            "tex",
        )
        self.assertNotIn("title", idx["meta"])
        self.assertEqual(idx["math"][0]["line"], 3)
        self.assertEqual(idx["refs"], [[4, r"\bibitem{a} A."], [4, r"\bibitem{b} B."]])
