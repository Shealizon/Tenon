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

from .report import cumulative_usage, delivery_status, fork_usage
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


def render_note(value, run, ids, labels, *, markdown=False, math=True):
    """Render public delivery prose only. Anchors come from the exported scope."""
    aliases = {label.split()[0]: key for key, label in labels.items()}

    def literal(text):
        if markdown:
            return re.sub(r"([\\\x60*_$\[\]<>!|#])", r"\\\1", text)
        return _literal(text, math)

    # Pair emphasis only after consuming whole formulas and code spans.
    # An unmatched opener stays literal, without rescanning the rest of the line.
    text = value.replace("\r\n", "\n").strip()
    out, at, opening = [], 0, None
    for m in _NOTE.finditer(text):
        gap = text[at : m.start()]
        if "\n" in gap or "\n" in m[0]:
            opening = None
        out.append(literal(gap))
        at = m.end()
        if m["escaped"]:
            out.append(literal(m["escaped"]))
        elif m["code"]:
            out.append(m[0] if markdown else _identifier(m["code"]))
        elif m["goal"]:
            key = m["goal"].strip()
            if key not in ids:
                key = aliases.get(key)
            if m["project"] not in (None, run) or key not in ids or key not in labels:
                out.append("未收录的命题")
                continue
            label = literal(" ".join(labels[key].split()))
            dest = "node" + ids[key]
            out.append(f"[{label}](#{dest})" if markdown else rf"\hyperlink{{{dest}}}{{{label}}}")
        elif m["strong"]:
            if opening is not None and not text[m.start() - 1].isspace():
                out[opening] = "**" if markdown else r"\textbf{"
                if len(out) == opening + 2 and gap == "proved":
                    out[-1] = "已证明"
                out.append("**" if markdown else "}")
                opening = None
            else:
                opening = len(out) if at < len(text) and not text[at].isspace() else None
                out.append(literal(m[0]))
        elif m["paragraph"]:
            out.append("\n\n" if markdown else "\\par\n")
        elif m["bullet"]:
            marker = m["bullet"] if m["bullet"][0].isdigit() else "-"
            out.append(marker + " " if markdown else r"\par\hangindent=1.6em " + marker + r"\quad ")
        elif math and (formula := _formula(m[m.lastindex])):
            if markdown:
                out.append(m[0])
            elif m.lastindex in (1, 4):
                out.append(r"\[\displaystyle " + formula + r"\]")
            else:
                out.append(r"\(" + formula + r"\)")
        else:
            out.append(literal(m[0]))
    return "".join(out) + literal(text[at:])


_HEADER = r"""\documentclass[UTF8,11pt,fontset=fandol]{ctexart}
\usepackage[a4paper,top=26mm,bottom=26mm,left=25mm,right=25mm]{geometry}
\usepackage{amsmath,unicode-math,xcolor,fancyhdr,needspace}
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
\newcommand{\tenonmark}[1]{\leavevmode\raisebox{1em}[0pt][0pt]{#1}}
\newcommand{\parttitle}[2]{\par\Needspace{5\baselineskip}\vspace{.85em}{\sffamily\bfseries\large\color{accent}\tenonmark{#2}#1}\par}
\newcommand{\field}[1]{{\small\color{soft}#1}\hspace{.8em}}
\begin{document}
\color{ink}\raggedright
"""
_STATE = dict(
    proved="已证明",
    refuted="已证伪",
    conditional="条件通过",
    blocked="受阻",
    review="待复核",
    pending="未完成",
)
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


def document(data, branches, *, stats=False, math=True):
    # Emit anchors on the title line, after Needspace has decided the page.
    # Only template literals and validated display IDs enter the PDF outline.
    def heading(title, slug):
        return rf"\parttitle{{{title}}}{{\pdfbookmark[0]{{{title}}}{{{slug}}}}}"

    def text(value):
        return _text(value, math)

    _, status = delivery_status(data)
    ids = {key: str(i) for i, key in enumerate(branches, 1)}
    labels = {
        row["goal"]: _literal(row.get("claim_label") or row["goal"]) for row in data.get("citations", [])
    }
    titles = data.get("note_labels", {})
    labels.update({key: _literal(title) for key, title in titles.items()})
    root_ids = {item["goal"] for item in data["items"]}
    for item in data["items"]:
        tag = item.get("display_id")
        if isinstance(tag, str) and re.fullmatch(r"[TLCM][0-9]+", tag):
            ids[item["goal"]] = tag

    def prose(value):
        return render_note(value, data["id"], ids, titles, math=math)

    def route(entry):
        via, steps = entry.get("via"), entry.get("steps") or []
        if via or steps:
            parts.append(r"\field{原证明路线}" + text(via or "") + r"\par")
        for i, step in enumerate(steps, 1):
            parts.append(r"{\small\color{soft}" + f"{i:02d}" + r"}\quad " + text(step) + r"\par")

    def refs(k):
        children = branches.get(k, {}).get("children", [])
        targets = [
            r"\hyperlink{node" + ids[c] + r"}{" + labels.get(c, ids[c]) + "}" for c in children if c in ids
        ]
        return r"\field{依赖节点}" + "、".join(targets) + r"\par" if targets else ""

    title = data.get("title") or "数学证明报告"
    parts = [
        _HEADER,
        r"{\LARGE\bfseries " + _literal(title) + r"}\par",
        r"{\color{accent}\sffamily "
        + status
        + r"}\quad{\small\color{soft} "
        + (_literal("创建于 " + data["created_local"]) if data.get("created_local") else "")
        + r"}\par",
        r"\field{项目编号}" + _identifier(data["id"]) + r"\par",
    ]
    if not math:
        parts.append(r"\field{公式排版}部分公式不兼容，本报告保留原始公式文本。\par")
    if data.get("stop_reason"):
        parts.append(r"\field{停止原因}" + _literal(data["stop_reason"]) + r"\par")
    if data.get("proof_note"):
        parts.extend([heading("交付说明", "delivery"), prose(data["proof_note"]) + r"\par"])
    if data.get("assumptions"):
        parts.extend([heading("允许的假设", "assumptions"), text(data["assumptions"]) + r"\par"])
    if not data["items"]:
        parts.append(heading("目标", "goals") + r"\field{当前进度}尚无目标记录。\par")
    grouped = len(data["items"]) > 1
    for i, entry in enumerate(data["items"], 1):
        key = entry["goal"]
        node = ids.get(key, str(i))
        title = rf"\hypertarget{{node{node}}}{{目标 {labels.get(key, node)}}}　"
        title += _STATE.get(entry["status"], "未完成")
        mark = r"\pdfbookmark[0]{目标}{goals}" if grouped and i == 1 else ""
        mark += rf"\pdfbookmark[{int(grouped)}]{{目标 {node}}}{{goal{i}}}"
        parts.append(rf"\parttitle{{{title}}}{{{mark}}}")
        parts.append(text(entry["statement"]) + r"\par")
        if entry.get("draft_note"):
            parts.append(r"\field{已有草稿}" + _literal(entry["draft_note"]) + r"\par")
        if entry.get("source"):
            parts.append(r"\field{出处}" + _literal(entry["source"]) + r"\par")
        route(entry)
        parts.append(refs(key))
        if entry.get("reason"):
            parts.append(r"\field{说明}" + text(entry["reason"]) + r"\par")
    if data.get("counterexample_note") and not data["integrity"]:
        parts.append(r"\field{反例说明（交付说明）}" + prose(data["counterexample_note"]) + r"\par")
    if branches.keys() - root_ids:
        parts.append(heading("证明结构", "proof"))
    for k, g in branches.items():
        if k in root_ids:
            continue
        badge = "定义" if g["kind"] == "definition" else _STATE[g["status"]]
        parts.append(
            r"\par\Needspace{3\baselineskip}\smallskip\hypertarget{node"
            + ids[k]
            + r"}{\textbf{\color{accent}"
            + labels.get(k, ids[k])
            + r"}}\quad\field{"
            + badge
            + "}"
            + _identifier(g.get("declaration") or "")
            + r"\par"
        )
        if g["statement"]:
            parts.append(text(g["statement"]) + r"\par")
        route(g)
        parts.append(refs(k))
    evidence = [item for item in data["items"] if item.get("declaration")]
    if evidence:
        parts.append(heading("形式化声明", "declarations"))
    for entry in evidence:
        key = entry["goal"]
        parts.append(
            r"\par\Needspace{4\baselineskip}\field{目标 "
            + labels.get(key, ids.get(key, ""))
            + (" 的否定" if entry["status"] == "refuted" else "")
            + "}"
            + _identifier(entry["declaration"])
            + r"\par"
        )
        signature = branches.get(key, {}).get("signature")
        if signature:
            parts.append(r"\begingroup\parskip=0pt\footnotesize\ttfamily")
            for line in signature.splitlines():
                indent = min(8, len(line) - len(line.lstrip())) / 2
                parts.append(r"\hspace*{" + str(indent) + "em}" + _literal(line.lstrip()) + r"\par")
            parts.append(r"\endgroup")
        for k, label in [
            ("file", "文件"),
            ("calls", "实际调用"),
            ("preset_calls", "实际调用的预设声明"),
            ("dependencies", "依赖声明"),
        ]:
            values = entry.get(k)
            if values:
                if isinstance(values, list):
                    # Bound both the XeTeX input line and the paragraph composer
                    # for large transitive dependency lists. Keep every name in order.
                    content = "、\\par\n".join(
                        "、".join(_identifier(v) for v in values[i : i + 16])
                        for i in range(0, len(values), 16)
                    )
                else:
                    content = _identifier(values)
                parts.append(r"\field{" + label + "}" + content + r"\par")
    if data.get("citations"):
        parts.append(heading("关联资料索引", "references"))
        for row in data["citations"]:
            node = ids[row["goal"]]
            location = str(row["start"])
            if row["end"] != row["start"]:
                location += "–" + str(row["end"])
            parts.append(
                r"\hyperlink{node"
                + node
                + r"}{\field{"
                + labels[row["goal"]]
                + "}}"
                + _literal(row["title"])
                + " · "
                + _literal(row["source"])
                + r" · \mbox{第 "
                + location
                + r" 行}\par"
            )
    parts.append(heading("核验与复现", "verification"))
    parts.append(r"验收依据为 Lean 声明与实际依赖。数学概述仅供阅读，原文语义对应关系需另行确认。\par")
    if data.get("toolchain"):
        parts.append(r"\field{工具链}" + _identifier(data["toolchain"]) + r"\par")
    if data["can_export"]:
        parts.append(
            r"解压工程后进入 "
            + _identifier(data["entry"])
            + r" 目录，使用指定工具链运行 \texttt{lake build}。\par"
        )
    elif data.get("verdict") == "refuted":
        parts.append(r"原命题已证伪，核验对象为上述否定声明。\par")
    elif data.get("integrity") and data.get("export_error"):
        parts.append(_literal(data["export_error"]) + r"\par")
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
        where = " · ".join(v[-1] for v in (node, field) if v)
    return f"PDF 字体缺少字符 U+{code:04X}" + (f"（{where}）" if where else "") + "，请导出 TeX 源码检查"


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
        pdf = _compile(tex)
        if not pdf:
            # A malformed equation should not hide the rest of the report.
            tex = document(data, branches, stats=stats, math=False)
            pdf = _compile(tex)
        if not pdf:
            raise RunError("PDF 排版失败，请检查 XeLaTeX、ctex 和数学字体，或导出 TeX 源码")
        return {"delivery.pdf": pdf, "delivery.tex": tex}
    finally:
        _COMPILE.release()
