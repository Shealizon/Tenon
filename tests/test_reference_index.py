"""Navigation hints only. All fixtures are local, with no TeX execution or network."""

import unittest

from tenon_runtime.reference_index import normalize_title, parse


class PaperIndex(unittest.TestCase):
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
