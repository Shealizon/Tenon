"""Portable typeset reports built only from the monitor's public evidence.

TeX is a programming language. We generate each token in a fixed template,
admit only an explicit notation vocabulary and compile outside the project.
"""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from threading import BoundedSemaphore
from unicodedata import normalize

from .report import cumulative_usage, fork_usage
from .state import RunError


_ESC = {c: "\\" + c for c in "#$%&_{}"}
_ESC.update({"\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"})
_SYMBOLS = frozenset("ℝℤℕℚℂℍℓℒℳ¬±×÷·⟨⟩‖•")
_ARROWS = re.compile("[\u2190-\u21ff\u27f0-\u27ff]")
_SUB = "₀-₉₊₋₌₍₎ₐ-ₜᵢⱼᵣᵤᵥ"
_SUP = "⁰¹²³⁴-⁹⁺⁻⁼⁽⁾ⁱⁿᵃᵇᶜᵈᵉᶠᵍʰʲᵏˡᵐᵒᵖʳˢᵗᵘᵛʷˣʸᶻᵀ"
_EXP = rf"[{_SUP}]+(?:ᐟ[{_SUP}]+)?"
_SCRIPT = re.compile(rf"([{_SUB}]+)|{_EXP}")
# Bare powers from prose, including one nested exponent. No TeX commands.
_ATOM = rf"[A-Za-z0-9α-ωΑ-Ω+−=./() {_SUP}{_SUB}-]"
_INDEXED = re.compile(rf"[A-Za-zα-ωΑ-Ωℝℤℕℚℂ∂∫]?(?:[{_SUB}]+(?:{_EXP})?|{_EXP})")
_NOTATION = re.compile(
    rf"[A-Za-z][{_SUB}]*\^\{{(?:{_ATOM}|\^\{{{_ATOM}{{1,80}}\}}){{1,128}}\}}|{_INDEXED.pattern}"
)
_ALLOWED = set(
    """
alpha beta gamma delta epsilon varepsilon zeta eta theta vartheta iota kappa lambda mu nu xi pi varpi rho
varrho sigma varsigma tau upsilon phi varphi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega
le leq ge geq ne neq approx sim simeq cong equiv ll gg prec preceq succ succeq asymp propto
frac dfrac tfrac sqrt binom dbinom tbinom overline underline underbrace overbrace hat widehat tilde widetilde
dot ddot bar vec acute grave check breve mathbb mathbf mathsf mathcal mathfrak mathrm mathit mathscr boldsymbol
operatorname text textrm textbf textit mathop mathbin mathrel mathord mathinner displaystyle textstyle scriptstyle
left right big Big bigg Bigg bigl bigr Bigl Bigr biggl biggr Biggl Biggr lvert rvert lVert rVert vert Vert
langle rangle lceil rceil lfloor rfloor lbrace rbrace mid parallel perp dagger Pr det dim ker
cdot times star ast div circ bullet oplus otimes pm mp cap cup setminus in notin ni subset subseteq supset supseteq
emptyset varnothing forall exists nexists top bot neg land lor wedge vee iff implies to mapsto
rightarrow leftarrow leftrightarrow Rightarrow Leftarrow Leftrightarrow Longrightarrow Longleftrightarrow longrightarrow
hookrightarrow uparrow downarrow Uparrow Downarrow Updownarrow cdots dots ldots ddots vdots sum prod coprod int iint iiint oint bigcup bigcap
lim limsup liminf sup inf max min partial nabla infty ell hbar Re Im log ln exp sin cos tan cot sec arcsin arccos arctan
sinh cosh tanh arg mod bmod pmod limits nolimits quad qquad mathopen mathclose substack overset underset
""".split()
)
_ENV = r"(?:aligned|gathered|cases|[pbBvV]?matrix|smallmatrix)"
_MATH = re.compile(r"\\(?:begin|end)\{" + _ENV + r"\}|\\(?:[a-zA-Z]+|[|,;:! /%&{}_\\#])|[^\\]")
_SPAN = re.compile(
    r"(?<!\\)(?:\$\$(.{1,8192}?)\$\$|\$([^\n$]{1,8192})\$|\\\((.{1,8192}?)\\\)|\\\[(.{1,8192}?)\\\])", re.S
)
# The first four groups are the existing math delimiters. Code and formulas
# consume whole spans before any markup inside them can be interpreted.
_NOTE = re.compile(
    r"(?!\\\[\[(?:claim|project):)"
    + _SPAN.pattern
    + r"|\\(?P<escaped>\[\[|\\|\*\*)"
    + r"|\x60(?P<code>[^\x60\n]+)\x60|"
    + r"\[\[(?:project:(?P<project>[^:\[\]\n]+):)?claim:(?P<goal>[^\[\]\n]{1,512})\]\]"
    + r"|(?P<strong>\*\*)|(?P<paragraph>\n(?:[ \t]*\n)+)"
    + r"|^[ \t]*(?P<bullet>[-+*]|\d{1,4}[.)])[ \t]+",
    re.S | re.M,
)
_COMPILE = BoundedSemaphore(1)


def _scripts(s):
    # Normalize only the scripts. NFKC on ℝⁿ would discard the number system.
    def convert(m):
        body = normalize("NFKC", m[0]).replace("−", "-").replace("ᐟ", "/")
        return ("_" if m[1] else "^") + "{" + body + "}"

    return _SCRIPT.sub(convert, s)


def _escaped(value):
    buf = []
    for ch in str(value or ""):
        if ch == "ẑ":
            buf.append(r"\ensuremath{\hat{z}}")
        elif (
            ch in _SYMBOLS
            or _ARROWS.fullmatch(ch)
            or "Α" <= ch <= "ω"
            or ch in "ϑϕϵ"
            or 0x2200 <= ord(ch) <= 0x22FF
            or 0x1D400 <= ord(ch) <= 0x1D7FF
        ):
            buf.append(r"\ensuremath{" + ch + "}")
        elif ch in "\r\n\t":
            buf.append(" ")
        elif ch.isprintable():
            buf.append(_ESC.get(ch, ch))
    return "".join(buf)


def _formula(s):
    # No catcode changes, file IO, expansion tricks, macro definitions, links
    # or user-controlled environment names. Fall back to escaped source.
    s = _scripts(s)
    if not s or "^^" in s or len(s) > 8192:
        return None
    depth = 0
    stack = []
    end = 0
    for token in _MATH.finditer(s):
        t = token[0]
        if token.start() != end:
            return None
        end = token.end()
        if t.startswith("\\begin{"):
            stack.append((t[7:-1], depth))
        elif t.startswith("\\end{"):
            if not stack or stack.pop() != (t[5:-1], depth):
                return None
        elif t.startswith("\\"):
            if t[1].isalpha() and t[1:] not in _ALLOWED:
                return None
        elif t == "{":
            depth += 1
        elif t == "}":
            depth -= 1
        elif t in "#%$~\x7f" or (t == "&" and not stack) or (ord(t) < 32 and t not in "\n\t\r"):
            return None
        if not 0 <= depth <= 40:
            return None
    if end != len(s) or stack or depth:
        return None
    # The math font has no Han glyphs. Keep labels in the CJK text font.
    if r"\text" not in s:
        s = re.sub(r"[\u3400-\u9fff]+", r"\\text{\g<0>}", s)
    return " ".join(s.splitlines())


def _literal(value, math=False):
    value = str(value or "")
    chunks, at = [], 0
    for m in (_NOTATION if math else _INDEXED).finditer(value):
        raw = m[0]
        if not (body := _formula(raw)):
            continue
        # Keep the source order of stacked scripts for PDF readers that
        # support ActualText. Only generated hex is passed to the PDF driver.
        chunks.append(_escaped(value[at : m.start()]))
        chunks.append(r"\tenonmath{" + raw.encode("utf-16-be").hex() + "}{" + body + "}")
        at = m.end()
    return "".join(chunks) + _escaped(value[at:])


def _inline(value, math=True):
    # Inline code is always escaped, including when formula rendering falls back.
    return "".join(
        _identifier(piece) if index % 2 else _literal(piece, math)
        for index, piece in enumerate(re.split(r"\x60([^\x60\n]{1,2048})\x60", value))
    )


def _text(value, math=True):
    text = str(value or "")
    chunks, at = [], 0
    if math:
        for m in _SPAN.finditer(text):
            formula = _formula(m[m.lastindex])
            if not formula:
                continue
            chunks.append(_inline(text[at : m.start()]))
            if m.lastindex in (1, 4):
                chunks.append(r"\[\displaystyle " + formula + r"\]")
            else:
                chunks.append(r"\(" + formula + r"\)")
            at = m.end()
    chunks.append(_inline(text[at:], math))
    return "".join(chunks)


def _identifier(value):
    # Permit line breaks in long fully-qualified Lean names and file paths.
    value = str(value or "")
    code = (
        r"{\ttfamily\small "
        + r"\allowbreak{}".join(_literal(part) for part in re.findall(r"[^./_]{1,12}|[./_]", value))
        + "}"
    )
    # Keep short Lean fragments together in prose, e.g. a type annotation.
    return r"\mbox" + code if len(value) <= 36 and " " in value else code


def note_claims(value, run):
    if not isinstance(value, str):
        return
    for m in _NOTE.finditer(value):
        if m["goal"] and m["project"] in (None, run):
            yield m["goal"].strip()


def _spread(value):
    """Break only at top-level binary operators, never inside a macro or group."""
    if len(value) < 72 or any(
        mark in value for mark in (r"\begin", r"\left", r"\right", r"\text", r"\over", r"\under")
    ):
        return value
    pieces = []
    depth = start = 0
    for m in _MATH.finditer(value):
        t = m[0]
        if t in ("{", "(", "["):
            depth += 1
        elif t in ("}", ")", "]"):
            depth -= 1
        elif (
            not depth
            and m.start() - start >= 45
            and t in ("+", "-", "=", "≤", "≥", r"\le", r"\ge", r"\leq", r"\geq")
        ):
            if value[m.start() - 1] in "_^":
                continue
            pieces.append(value[start : m.start()])
            start = m.start()
    if not pieces or depth:
        return value
    return r"\begin{aligned}&" + r"\\&\quad {}".join([*pieces, value[start:]]) + r"\end{aligned}"


def _tex_inline(tokens, disabled, math=True, trace=True):
    out = []
    for token in tokens:
        kind, x = token[:2]
        if kind == "ref":
            out.append(r"\hyperlink{" + token[2] + "}{" + _literal(x) + "}")
        elif kind == "code":
            out.append(_identifier(x))
        elif kind in ("strong", "em", "strike"):
            macro = {"strong": r"\textbf", "em": r"\emph", "strike": r"\sout"}[kind]
            out.append(macro + "{" + _tex_inline(x, disabled, math, trace) + "}")
        elif kind in ("math", "raw"):
            n, serial = token[2:]
            value = _formula(x) if math and serial not in disabled else None
            if not value:
                if n:
                    out.append(rf"\hypertarget{{eq{n}}}{{({n})}}\quad ")
                out.append(r"\field{公式待核对}" + _identifier(x))
                continue
            if trace:
                out.append(rf"\typeout{{TNF:{serial}}}")
            if n and trace:
                out.append(r"\tenonequation{" + str(n) + "}{" + _spread(value) + "}")
            elif n:
                out.append(r"\[\displaystyle " + value + r"\]")
            elif trace and len(value) > 72:
                out.append(r"\tenoninline{" + value + "}")
            else:
                out.append(r"\(" + value + r"\)")
            if trace:
                out.append(r"\typeout{TNF:0}")
        else:
            out.append(_literal(x, math))
    return "".join(out)


def _tex_blocks(blocks, disabled, math=True, trace=True):
    lines = []

    def inline(tokens):
        return _tex_inline(tokens, disabled, math, trace)

    for b in blocks:
        k = b["type"]
        content = inline(b.get("text", []))
        if k == "claim":
            title = b["title"]
            extra = "　" + _literal(b["subtitle"]) if b.get("subtitle") else ""
            state = r"\quad\field{" + _literal(b["state"]) + "}" if b.get("state") else ""
            number = b["anchor"][4:]
            lines.append(
                r"\par\Needspace{4\baselineskip}\smallskip\noindent"
                + r"\tenonmark{\pdfbookmark[1]{"
                + title
                + "}{goal"
                + number
                + "}}"
                + r"{\large\bfseries \hypertarget{"
                + b["anchor"]
                + r"}{"
                + title
                + extra
                + "}}"
                + state
                + r"\par\nobreak"
            )
        elif k == "caption":
            lines.append(
                r"\par\Needspace{2.8\baselineskip}{\small\bfseries\color{soft}"
                + _literal(b["title"])
                + r"}\par\nobreak"
            )
        elif k == "list":
            indent = 1.65 * (b["depth"] + 1)
            lines.append(
                rf"\par\hangindent={indent:g}em\noindent\hspace*{{{indent - 1.65:g}em}}"
                + r"\makebox[1.65em][l]{"
                + (b["marker"] if b["marker"] != "-" else r"\textbullet")
                + "}"
                + content
                + r"\par"
            )
        elif k == "heading":
            lines.append(r"\par\Needspace{3\baselineskip}\textbf{" + content + r"}\par\nobreak")
        elif k == "quote":
            lines.append(r"{\leftskip=1.2em\color{soft}" + content + r"\par}")
        elif k == "code":
            lines.append(r"\begingroup\parskip=0pt\small\ttfamily")
            for line in b["value"].splitlines():
                space = min(10, len(line) - len(line.lstrip())) / 2
                lines.append(rf"\hspace*{{{space}em}}" + _identifier(line.lstrip()) + r"\par")
            lines.append(r"\endgroup")
        elif k == "table":
            size = len(b["rows"][0])
            if size > 6:
                for row in b["rows"][1:]:
                    for name, cell in zip(b["rows"][0], row):
                        lines.append(r"\textbf{" + inline(name) + r"}\quad " + inline(cell) + r"\par")
                continue
            col = r">{\raggedright\arraybackslash}p{\dimexpr\linewidth/" + str(size) + r"-2\tabcolsep\relax}"
            lines.append(
                r"\begingroup\small\setlength{\LTpre}{.4em}\setlength{\LTpost}{.4em}"
                + r"\begin{longtable}{"
                + col * size
                + r"}\toprule"
            )
            for i, row in enumerate(b["rows"]):
                lines.append(" & ".join(inline(cell) for cell in row) + r" \\")
                if not i:
                    lines.append(r"\midrule\endhead")
            lines.append(r"\bottomrule\end{longtable}\endgroup")
        else:
            lines.append(content + r"\par")
    return "\n".join(lines)


def render_note(value, run, ids, labels, *, markdown=False, math=True):
    from .report_markup import Reader, md_blocks

    parser = Reader(run, ids, labels)
    blocks = parser.blocks(value)
    parser.finish()
    return md_blocks(blocks) if markdown else _tex_blocks(blocks, set(), math, False)


_HEADER = r"""\documentclass[UTF8,11pt,fontset=fandol]{ctexart}
\usepackage[a4paper,top=26mm,bottom=26mm,left=25mm,right=25mm]{geometry}
\usepackage{amsmath,unicode-math,xcolor,fancyhdr,needspace}
\usepackage{array,booktabs,longtable,graphicx}
\usepackage[normalem]{ulem}
\newsavebox{\tenonscratch}
\newcommand{\tenoninline}[1]{%
  \sbox{\tenonscratch}{$#1$}%
  \ifdim\wd\tenonscratch>.95\linewidth\resizebox{.95\linewidth}{!}{\usebox{\tenonscratch}}%
  \else\usebox{\tenonscratch}\fi}
\newcommand{\tenonequation}[2]{%
  \par\smallskip\noindent\hypertarget{eq#1}{}%
  \sbox{\tenonscratch}{$\displaystyle #2$}%
  \makebox[.91\linewidth][c]{%
    \ifdim\wd\tenonscratch>.88\linewidth\resizebox{.88\linewidth}{!}{\usebox{\tenonscratch}}%
    \else\usebox{\tenonscratch}\fi}%
  \makebox[.08\linewidth][r]{\small\color{soft}(#1)}\par\smallskip}
\setmainfont{texgyrepagella-regular.otf}[BoldFont=texgyrepagella-bold.otf,ItalicFont=texgyrepagella-italic.otf]
\setmonofont{lmmono10-regular.otf}
\setmathfont{XITSMath-Regular.otf}
\newcommand{\tenonmath}[2]{\leavevmode\special{pdf:literal direct /Span << /ActualText <FEFF#1> >> BDC}\ensuremath{#2}\special{pdf:literal direct EMC}}
\usepackage[unicode,colorlinks=true,linkcolor=blue]{hyperref}
\IfFileExists{bookmark.sty}{\usepackage{bookmark}}{}
\definecolor{ink}{HTML}{182644}
\definecolor{accent}{HTML}{264AC1}
\definecolor{soft}{HTML}{566985}
\definecolor{rule}{HTML}{D9E0EB}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\sffamily\small\bfseries\color{accent}Tenon}
\fancyhead[R]{\sffamily\footnotesize\color{soft}LEAN \quad / \quad PROOF REPORT}
\fancyfoot[C]{\small\color{soft}\thepage}
\setlength{\headheight}{15pt}
\renewcommand{\headrulewidth}{.3pt}
\setlength{\parindent}{0pt}
\setlength{\parskip}{.35em}
\linespread{1.22}\emergencystretch=3em
\hypersetup{linkcolor=accent}
\newcommand{\tenonmark}[1]{\leavevmode\raisebox{1em}[0pt][0pt]{#1}}
\newcommand{\parttitle}[2]{\par\Needspace{8\baselineskip}\vspace{.85em}{\sffamily\bfseries\large\color{accent}\tenonmark{#2}#1}\par}
\newcommand{\field}[1]{{\small\color{soft}#1}\hspace{.8em}}
\begin{document}
\color{ink}\raggedright
"""
_METRICS = [
    ("active_s", "运行时长（秒）"),
    ("elapsed_s", "总跨度（秒）"),
    ("setup_s", "工程准备（秒）"),
    ("paused_s", "中断间隔（秒）"),
    ("peak_agents", "峰值并发"),
    ("calls", "请求尝试（已记录）"),
    ("tokens", "已记录 Token 明细"),
    ("cache_hit_pct", "输入缓存命中率（%）"),
    ("standard_credits", "标准点数估算"),
    ("cpu_s", "CPU 时间（秒）"),
    ("peak_rss_bytes", "峰值内存（字节）"),
]


def document(data, branches, *, stats=False, math=True, disabled=frozenset()):
    from .paper_report import compose
    from .report_markup import FIELDS

    def heading(title, slug):
        return rf"\parttitle{{{title}}}{{\pdfbookmark[0]{{{title}}}{{{slug}}}}}"

    paper = data.get("article") or compose(data, branches)
    ids = {e["goal"]: e["anchor"] for e in paper["appendix"]}
    parts = [
        _HEADER,
        r"{\LARGE\bfseries " + _literal(paper["title"]) + r"}\par",
        r"{\color{accent}\sffamily "
        + _literal(paper["status"])
        + r"}\quad{\small\color{soft} "
        + (_literal("创建于 " + data["created_local"]) if data.get("created_local") else "")
        + r"}\par",
    ]
    for chapter in paper["sections"]:
        parts.extend(
            [heading(chapter["title"], chapter["slug"]), _tex_blocks(chapter["blocks"], disabled, math)]
        )
    if paper["appendix"]:
        parts.append(r"\par\medskip")
        parts.append(heading("附录　形式化声明", "declarations"))
    links = {row["anchor"]: row["label"] for row in paper["appendix"]}
    for row in paper["appendix"]:
        token = row["anchor"]
        title = row["label"]
        label = row.get("alias") or row["goal"]
        prefix = (
            r"\hyperlink{" + token + r"}{" + title + "}"
            if title
            else r"\hypertarget{" + token + "}{相关命题}"
        )
        extra = r"\quad\field{否定声明}" if row.get("status") == "refuted" else ""
        parts.append(
            r"\par\Needspace{4\baselineskip}\smallskip\textbf{"
            + prefix
            + r"}\quad\field{目标 "
            + _literal(label)
            + "}"
            + extra
            + r"\par"
        )
        uses = [
            r"\hyperlink{" + ref + "}{" + links[ref] + "}" for ref in row.get("uses", ()) if links.get(ref)
        ]
        if uses:
            parts.append(r"\field{正文依据}" + "、".join(uses) + r"\par")
        for field, name in FIELDS:
            values = row.get(field)
            if not values:
                continue
            if field == "verification":
                parts.append(r"\field{" + name + "}" + _literal(values) + r"\par")
                continue
            if field == "signature":
                parts.append(r"\begingroup\parskip=0pt\footnotesize\ttfamily")
                for line in values.splitlines():
                    indent = min(8, len(line) - len(line.lstrip())) / 2
                    # Preserve ordinary signatures verbatim and permit line breaks inside
                    # identifiers only when a token would be too long to fit the column.
                    content = "".join(
                        _identifier(word) if i % 2 else _literal(word)
                        for i, word in enumerate(re.split(r"(\S{35,})", line.lstrip()))
                    )
                    parts.append(rf"\hspace*{{{indent}em}}" + content + r"\par")
                parts.append(r"\endgroup")
                continue
            if not isinstance(values, list):
                values = [values]
            content = "、\\par\n".join(
                "、".join(_identifier(v) for v in values[i : i + 16]) for i in range(0, len(values), 16)
            )
            parts.append(r"\field{" + name + "}" + content + r"\par")
    if data.get("citations"):
        parts.append(heading("关联资料索引", "references"))
        for row in data["citations"]:
            location = str(row["start"])
            if row["end"] != row["start"]:
                location += "–" + str(row["end"])
            parts.append(
                r"\hyperlink{"
                + ids[row["goal"]]
                + r"}{\field{"
                + _literal(row.get("claim_label") or row["goal"])
                + "}}"
                + _literal(row["title"])
                + r"\par\nobreak{\small\color{soft}"
                + _literal(row["source"])
                + r"\quad\mbox{第 "
                + location
                + r" 行}}\par"
            )
    parts.append(heading("核验与复现", "verification"))
    parts.append(r"\field{项目编号}" + _identifier(data["id"]) + r"\par")
    parts.append(r"验收依据为 Lean 声明与实际依赖。规划记录只说明思路，原文语义对应关系需另行确认。\par")
    if data.get("toolchain"):
        parts.append(r"\field{工具链}" + _identifier(data["toolchain"]) + r"\par")
    if data["can_export"]:
        parts.append(
            r"解压工程后进入 "
            + _identifier(data["entry"])
            + r" 目录，使用指定工具链运行 \texttt{lake build}。\par"
        )
    if stats:
        parts.extend(
            [
                r"\par\medskip\noindent\begin{minipage}{\linewidth}\small",
                r"{\sffamily\bfseries\large\color{accent}"
                r"\tenonmark{\pdfbookmark[0]{附录　运行统计}{statistics}}附录　运行统计}\par\smallskip",
            ]
        )
        rows, missing = [], []
        for metric, label in _METRICS:
            value = data.get(metric)
            if type(value) in (int, float):
                rows.append(r"\textcolor{soft}{" + _literal(label) + "} & " + format(value, ","))
            else:
                missing.append(label)
        if rows:
            parts.append(r"\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}lr@{\qquad}lr@{}}")
            for i in range(0, len(rows), 2):
                parts.append(" & ".join(rows[i : i + 2]) + r" \\")
            parts.append(r"\end{tabular*}\par")
        if missing:
            parts.append(r"\field{未记录}" + _literal("、".join(missing)) + r"\par")
        if note := cumulative_usage(data):
            parts.append(_literal(note) + r"\par")
        if note := fork_usage(data.get("fork")):
            parts.append(_literal(note) + r"\par")
        if data.get("partial"):
            parts.append(r"计量记录不完整。\par")
        parts.append(r"\end{minipage}\par")
    parts.append(r"\end{document}")
    # Check the arrows actually used, including Lean coercions in monospace
    # fragments, with the installed math face in the same sandboxed TeX run.
    arrows = sorted(set(_ARROWS.findall("\n".join(parts[1:]))))
    if arrows:
        checks = "".join(
            rf'\iffontchar\font"{ord(ch):X}\relax\else\typeout{{Missing character: (U+{ord(ch):04X})}}\fi'
            + "\n"
            for ch in arrows
        )
        parts.insert(
            1, r"\begingroup\font\checkface=[XITSMath-Regular.otf]\checkface" + "\n" + checks + r"\endgroup"
        )
    return "\n".join(parts).encode()


def _missing_character(content, line):
    match = re.search(rb"\(U\+([0-9A-Fa-f]{1,6})\)", line)
    if not match or int(match[1], 16) > 0x10FFFF:
        return "PDF 字体缺少字符，请导出 TeX 源码检查"
    code = int(match[1], 16)
    source = content.decode("utf-8", "replace")
    before, hit, _ = source.partition(chr(code))
    where = ""
    if hit:
        node = re.findall(r"\\hypertarget\{node([A-Z]?\d+)\}", before)
        field = re.findall(r"\\(?:field|parttitle)\{([\u4e00-\u9fff]+)\}", before.rpartition("\n")[2])
        where = (f"命题 {node[-1]}" if node else "") + (
            f"的{field[-1]}" if field and node else field[-1] if field else ""
        )
    return f"PDF 字体缺少字符 U+{code:04X}" + (f"（{where}）" if where else "") + "，请导出 TeX 源码检查"


class _BadFormula(Exception):
    pass


def _compile(content):
    binary = shutil.which("xelatex")
    if not binary:
        raise RunError("未找到 XeLaTeX，可先导出 TeX 源码")
    if len(content) > 6_000_000:
        raise RunError("报告过大，请导出 TeX 源码")
    with tempfile.TemporaryDirectory(prefix="tenon-tex-") as folder:
        root = Path(folder).resolve()
        (root / "delivery.tex").write_bytes(content)
        env = dict(
            PATH=str(Path(binary).parent) + ":/bin:/usr/bin",
            HOME=str(root),
            TMPDIR=str(root),
            LC_ALL="C",
            TEXMFHOME=str(root),
            TEXMFVAR=str(root),
            openin_any="p",
            openout_any="p",
        )
        args = [
            binary,
            "-no-shell-escape",
            "-interaction=nonstopmode",
            "-halt-on-error",
            "-no-parse-first-line",
            "delivery.tex",
        ]
        if sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").is_file():
            profile = """(version 1)(allow default)(deny network*)(deny file-write*)
            (deny file-read-data (subpath "/Users") (subpath "/Volumes"))
            (allow file-read* file-write* (subpath (param "ROOT")) (literal "/dev/null"))
            (allow file-read-data (subpath (param "ROOT")))"""
            args = ["/usr/bin/sandbox-exec", "-D", f"ROOT={root}", "-p", profile] + args
        # Run limits in a fresh process. preexec_fn is unsafe in an HTTP thread.
        guard = (
            "import os,resource,sys\n"
            "resource.setrlimit(resource.RLIMIT_CPU,(25,25))\n"
            "resource.setrlimit(resource.RLIMIT_FSIZE,(64<<20,64<<20))\n"
            "os.execv(sys.argv[1],sys.argv[1:])"
        )
        if sys.platform == "win32":
            from tenon._win32 import document_command

            command = document_command(args, env, root, 25, 64)
        else:
            command = [sys.executable, "-I", "-c", guard, *args]
        try:
            output = root / "delivery.pdf"
            outline = root / "delivery.out"
            for _ in range(2):
                proc = subprocess.run(
                    command,
                    env=env,
                    cwd=root,
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=35,
                )
                if proc.returncode or not output.is_file() or output.stat().st_size > 64 << 20:
                    log_path = root / "delivery.log"
                    if log_path.is_file():
                        # XeTeX logs only our generated numeric keys. Never include text from
                        # a diagnostic in the next document or in the response.
                        with log_path.open("rb") as f:
                            f.seek(max(0, log_path.stat().st_size - 65536))
                            marks = re.findall(rb"^TNF:(\d+)\s*$", f.read(), re.M)
                        if marks and int(marks[-1]):
                            raise _BadFormula(int(marks[-1]))
                    return None
                with (root / "delivery.log").open("rb") as log:
                    for line in log:
                        if line.startswith(b"Missing character:"):
                            raise RunError(_missing_character(content, line))
                # bookmark emits the outline in one pass. Plain hyperref writes
                # it to .out and reads it back only on a second pass.
                if not outline.is_file() or not outline.stat().st_size:
                    break
            pdf = output.read_bytes()
            return pdf if pdf.startswith(b"%PDF-") else None
        except (OSError, subprocess.TimeoutExpired) as e:
            raise RunError("PDF 编译失败，请检查 XeLaTeX 或导出 TeX 源码") from e


def render(data, branches, *, stats, source):
    tex = document(data, branches, stats=stats)
    if source:
        return {"delivery.tex": tex}
    if not _COMPILE.acquire(blocking=False):
        raise RunError("正在排版另一份报告，请稍后再试")
    try:
        pdf = None
        disabled = set()
        for _ in range(5):
            try:
                pdf = _compile(tex)
                break
            except _BadFormula as exc:
                serial = exc.args[0]
                if serial in disabled:
                    break
                disabled.add(serial)
                tex = document(data, branches, stats=stats, disabled=disabled)
        if not pdf:
            raise RunError("PDF 排版失败，请检查 XeLaTeX、ctex 和数学字体，或导出 TeX 源码")
        return {"delivery.pdf": pdf, "delivery.tex": tex}
    finally:
        _COMPILE.release()
