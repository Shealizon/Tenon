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

from .state import RunError


_ESC = {c: "\\" + c for c in "#$%&_{}"}
_ESC.update({"\\": r"\textbackslash{}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"})
_SYMBOLS = frozenset("ℝℤℕℚℂℍℓℒℳ⇒⇔⟹⟺⟶→←↔↦¬±×÷·⟨⟩‖•")
_SUB = "₀₁₂₃₄₅₆₇₈₉₊₋"
_SUP = "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻"
_CHARS = "0123456789+-"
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
hookrightarrow uparrow downarrow cdots dots ldots ddots vdots sum prod coprod int iint iiint oint bigcup bigcap
lim limsup liminf sup inf max min partial nabla infty ell hbar Re Im log ln exp sin cos tan cot sec arcsin arccos arctan
sinh cosh tanh arg mod bmod pmod limits nolimits quad qquad mathopen mathclose substack overset underset
""".split()
)
_ENV = r"(?:aligned|gathered|cases|[pbBvV]?matrix|smallmatrix)"
_MATH = re.compile(r"\\(?:begin|end)\{" + _ENV + r"\}|\\(?:[a-zA-Z]+|[|,;:! /%&{}_\\#])|[^\\]")
_SPAN = re.compile(
    r"(?<!\\)(?:\$\$(.{1,8192}?)\$\$|\$([^\n$]{1,8192})\$|\\\((.{1,8192}?)\\\)|\\\[(.{1,8192}?)\\\])", re.S
)
_COMPILE = BoundedSemaphore(1)


def _literal(value):
    buf = []
    for ch in str(value or ""):
        if ch in _SUB + _SUP:
            mark, chars = ("_", _SUB) if ch in _SUB else ("^", _SUP)
            buf.append(r"\ensuremath{{}" + mark + _CHARS[chars.index(ch)] + "}")
        elif ch == "ᵐ":
            buf.append(r"\ensuremath{{}^{m}}")
        elif ch in _SYMBOLS or "Α" <= ch <= "ω" or ch in "ϑϕϵ" or 0x2200 <= ord(ch) <= 0x22FF:
            buf.append(r"\ensuremath{" + ch + "}")
        elif ch in "\r\n\t":
            buf.append(" ")
        elif ch.isprintable():
            buf.append(_ESC.get(ch, ch))
    return "".join(buf)


def _formula(s):
    # No catcode changes, file IO, expansion tricks, macro definitions, links
    # or user-controlled environment names. Fall back to escaped source.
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
    return " ".join(s.splitlines())


def _text(value, math=True):
    text = str(value or "")
    chunks, at = [], 0
    if math:
        for m in _SPAN.finditer(text):
            formula = _formula(m[m.lastindex])
            if not formula:
                continue
            chunks.append(_literal(text[at : m.start()]))
            if m.lastindex in (1, 4):
                chunks.append(r"\[\displaystyle " + formula + r"\]")
            else:
                chunks.append(r"\(" + formula + r"\)")
            at = m.end()
    chunks.append(_literal(text[at:]))
    return "".join(chunks)


def _identifier(value):
    # Permit line breaks in long fully-qualified Lean names and file paths.
    return (
        r"{\ttfamily\small "
        + r"\allowbreak{}".join(
            _literal(part) for part in re.findall(r"[^./_]{1,12}|[./_]", str(value or ""))
        )
        + "}"
    )


_HEADER = r"""\documentclass[UTF8,11pt,fontset=fandol]{ctexart}
\usepackage[a4paper,top=26mm,bottom=26mm,left=25mm,right=25mm]{geometry}
\usepackage{amsmath,unicode-math,xcolor,fancyhdr,needspace}
\setmainfont{texgyrepagella-regular.otf}[BoldFont=texgyrepagella-bold.otf,ItalicFont=texgyrepagella-italic.otf]
\setmonofont{lmmono10-regular.otf}
\setmathfont{XITSMath-Regular.otf}
\usepackage[unicode,colorlinks=true,linkcolor=blue]{hyperref}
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
\newcommand{\parttitle}[1]{\par\Needspace{5\baselineskip}\vspace{.85em}{\sffamily\bfseries\large\color{accent}#1}\par}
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
    ("calls", "模型请求"),
    ("tokens", "Token 总量"),
    ("cache_hit_pct", "输入缓存命中率（%）"),
    ("standard_credits", "标准点数估算"),
    ("cpu_s", "CPU 时间（秒）"),
    ("peak_rss_bytes", "峰值内存（字节）"),
]


def document(data, branches, *, stats=False, math=True):
    def text(value):
        return _text(value, math)

    status = (
        "当前工程待复核"
        if data["integrity"]
        else "已通过 Lean 核验"
        if data["accepted"]
        else "阶段报告 · 未通过整体验收"
    )
    ids = {key: str(i) for i, key in enumerate(branches, 1)}
    root_ids = {item["goal"] for item in data["items"]}

    def refs(k):
        children = branches.get(k, {}).get("children", [])
        targets = [r"\hyperlink{node" + ids[c] + r"}{" + ids[c] + "}" for c in children if c in ids]
        return r"\field{依赖节点}" + "、".join(targets) + r"\par" if targets else ""

    title = data.get("title") or "数学证明报告"
    parts = [
        _HEADER,
        r"{\LARGE\bfseries " + _literal(title) + r"}\par",
        r"{\color{accent}\sffamily "
        + status
        + r"}\quad{\small\color{soft} "
        + _literal((data.get("created") or data["id"][:8])[:10])
        + r"}\par",
        r"\field{项目编号}" + _identifier(data["id"]) + r"\par",
    ]
    if not math:
        parts.append(r"\field{公式排版}部分公式不兼容，本报告保留原始公式文本。\par")
    if data.get("assumptions"):
        parts.extend([r"\parttitle{允许的假设}", text(data["assumptions"]) + r"\par"])
    if not data["items"]:
        parts.append(r"\parttitle{目标}\field{当前进度}尚无目标记录。\par")
    for i, entry in enumerate(data["items"], 1):
        key = entry["goal"]
        node = ids.get(key, str(i))
        parts.append(
            r"\parttitle{\hypertarget{node"
            + node
            + "}{目标 "
            + node
            + "}　"
            + _STATE.get(entry["status"], "未完成")
            + "}"
        )
        parts.append(text(entry["statement"]) + r"\par")
        if entry.get("source"):
            parts.append(r"\field{出处}" + _literal(entry["source"]) + r"\par")
        if entry.get("via"):
            parts.append(r"\field{证明路线}" + text(entry["via"]) + r"\par")
        parts.append(refs(key))
        if entry.get("reason"):
            parts.append(r"\field{说明}" + text(entry["reason"]) + r"\par")
    if branches.keys() - root_ids:
        parts.append(r"\parttitle{证明结构}")
    for k, g in branches.items():
        if k in root_ids:
            continue
        badge = "定义" if g["kind"] == "definition" else _STATE[g["status"]]
        parts.append(
            r"\par\Needspace{3\baselineskip}\smallskip\hypertarget{node"
            + ids[k]
            + r"}{\textbf{\color{accent}"
            + ids[k]
            + r"}}\quad\field{"
            + badge
            + "}"
            + _identifier(g.get("declaration") or "")
            + r"\par"
        )
        if g["statement"]:
            parts.append(text(g["statement"]) + r"\par")
        parts.append(refs(k))
    evidence = [item for item in data["items"] if item.get("declaration")]
    if evidence:
        parts.append(r"\parttitle{形式化声明}")
    for entry in evidence:
        key = entry["goal"]
        parts.append(
            r"\par\Needspace{4\baselineskip}\field{目标 "
            + ids.get(key, "")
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
        for k, label in [("file", "文件"), ("calls", "实际调用"), ("dependencies", "依赖声明")]:
            values = entry.get(k)
            if values:
                content = (
                    "、".join(_identifier(v) for v in values)
                    if isinstance(values, list)
                    else _identifier(values)
                )
                parts.append(r"\field{" + label + "}" + content + r"\par")
    parts.append(r"\parttitle{核验与复现}")
    parts.append(r"验收依据为 Lean 声明与实际依赖。数学概述仅供阅读，原文语义对应关系需另行确认。\par")
    if data.get("toolchain"):
        parts.append(r"\field{工具链}" + _identifier(data["toolchain"]) + r"\par")
    if data["can_export"]:
        parts.append(
            r"解压工程后进入 "
            + _identifier(data["entry"])
            + r" 目录，使用指定工具链运行 \texttt{lake build}。\par"
        )
    elif data.get("export_error"):
        parts.append(_literal(data["export_error"]) + r"\par")
    if stats:
        parts.append(r"\parttitle{附录　运行统计}")
        for metric, label in _METRICS:
            value = data.get(metric)
            parts.append(
                r"\field{"
                + _literal(label)
                + "}"
                + (format(value, ",") if type(value) in (int, float) else "未记录")
                + r"\par"
            )
        if data.get("partial"):
            parts.append(r"计量记录不完整。\par")
    parts.append(r"\end{document}")
    return "\n".join(parts).encode()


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
            (allow file-read* file-write* (subpath (param "ROOT")) (literal "/dev/null"))"""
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
            proc = subprocess.run(
                command,
                env=env,
                cwd=root,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=35,
            )
            output = root / "delivery.pdf"
            if proc.returncode or not output.is_file() or output.stat().st_size > 64 << 20:
                return None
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
