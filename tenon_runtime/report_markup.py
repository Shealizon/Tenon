"""A bounded, data-only document model shared by print, Markdown and the panel.

Only integer anchors generated here may become links. The reader supplies
no HTML, heading commands, TeX environments or file names to a renderer.
"""

import re

_TOKEN = re.compile(
    r"(?P<code>`+)(?P<literal>[^`\n]+)(?P=code)"
    r"|\\(?P<escape>\[\[|[\\`*_$#|~])"
    r"|(?P<claim>\[\[(?:project:(?P<project>[^\[\]:\n]+):)?claim:(?P<goal>[^\[\]\n]{1,512})\]\])"
    r"|(?P<eqref>\\(?:eqref|ref)\{(?P<name>[-\w:.]{1,80})\})"
    r"|(?P<display>\$\$(?P<dollar>.{1,8192}?)\$\$|\\\[(?P<bracket>.{1,8192}?)\\\])"
    r"|(?P<math>\$(?!\$)(?P<inline>(?:\\\$|[^$\n]){1,8192})\$|\\\((?P<paren>.{1,8192}?)\\\))"
    r"|(?P<env>\\begin\{(?P<kind>align\*?|equation\*?|gather\*?|aligned|gathered|cases|[pbBvV]?matrix)\}"
    r"(?P<body>.{1,8192}?)\\end\{(?P=kind)\})"
    r"|(?P<emph>\*\*|(?<!\w)__(?!\s)|(?<!\s)__(?!\w)|~~|\*|(?<!\w)_(?!\s)|(?<!\s)_(?!\w))"
    r"|(?P<link>!?\[(?P<caption>[^][\n]+)\]\([^)\n]{1,2048}\))",
    re.S,
)
_LABEL = re.compile(r"\\label\{([-\w:.]{1,80})\}")
_BULLET = re.compile(r"^([ \t]*)([-+*]|\d{1,4}[.)])\s+(.*)")
_FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})([^`]*)$")
_RULE = re.compile(r":?-{3,}:?")
_HEADING = re.compile(r"^ {0,3}#{1,6}\s+(.+?)\s*#*\s*$")


def _cells(line):
    """Do not split absolute values, code or escaped pipes."""
    line = line.strip().removeprefix("|")
    if line.endswith("|") and not line.endswith(r"\|"):
        line = line[:-1]
    cells, at, start = [], 0, 0
    for m in _TOKEN.finditer(line):
        for sep in re.finditer(r"\|", line[at : m.start()]):
            pos = at + sep.start()
            cells.append(line[start:pos].strip())
            start = pos + 1
        at = m.end()
    for sep in re.finditer(r"\|", line[at:]):
        pos = at + sep.start()
        cells.append(line[start:pos].strip())
        start = pos + 1
    return [*cells, line[start:].strip()]


class Reader:
    def __init__(self, run, ids, labels):
        self.run, self.ids, self.labels = run, ids, labels
        self.aliases = {}
        for key, label in labels.items():
            match = re.match(r"([TLCDM]\d+)(?:\s|$)", label)
            if match:
                tag = match[1]
                self.aliases[tag] = None if tag in self.aliases else key
        self.equations = {}
        self.references = []
        self.number = 0
        self.formulas = 0

    def finish(self):
        for token in self.references:
            n = self.equations.get(token[1])
            token[:] = ["ref", f"({n})", "eq" + str(n)] if n else ["text", "（公式编号待核对）"]

    def formula(self, value, display):
        from .tex_report import _formula

        self.formulas += 1
        number = 0
        if display:
            self.number += 1
            number = self.number
            for name in _LABEL.findall(value):
                self.equations[name] = None if name in self.equations else number
            value = _LABEL.sub("", value)
        value = value.strip()
        return ["math" if _formula(value) else "raw", value, number, self.formulas]

    def inline(self, text):
        result = []
        stack = []
        at = 0
        for m in _TOKEN.finditer(text):
            if m.start() > at:
                result.append(["text", text[at : m.start()]])
            at = m.end()
            if m["code"]:
                result.append(["code", m["literal"]])
            elif m["escape"]:
                result.append(["text", m["escape"]])
            elif m["claim"]:
                k = m["goal"].strip()
                if k not in self.ids:
                    k = self.aliases.get(k)
                if k in self.ids and k in self.labels and m["project"] in (None, self.run):
                    result.append(["ref", " ".join(self.labels[k].split()), "node" + self.ids[k]])
                else:
                    result.append(["text", "未收录的命题"])
            elif m["eqref"]:
                token = ["eqref", m["name"]]
                self.references.append(token)
                result.append(token)
            elif m["display"] or m["math"]:
                result.append(
                    self.formula(m["dollar"] or m["bracket"] or m["inline"] or m["paren"], bool(m["display"]))
                )
            elif m["env"]:
                name = m["kind"].rstrip("*")
                wrapper = {"align": "aligned", "gather": "gathered"}.get(name, name)
                value = (
                    m["body"]
                    if name == "equation"
                    else rf"\begin{{{wrapper}}}" + m["body"] + rf"\end{{{wrapper}}}"
                )
                result.append(self.formula(value, True))
            elif m["emph"]:
                marker = m[0]
                if stack and stack[-1][0] == marker and not text[m.start() - 1].isspace():
                    _, i = stack.pop()
                    style = "strike" if marker == "~~" else "strong" if len(marker) == 2 else "em"
                    inner = result[i + 1 :]
                    if inner == [["text", "proved"]]:
                        inner = [["text", "已证明"]]
                    result[i:] = [[style, inner]]
                else:
                    if at < len(text) and not text[at].isspace() and len(stack) < 12:
                        stack.append((marker, len(result)))
                    result.append(["text", marker])
            elif m["link"]:
                result.append(["text", m["caption"]])
        if at < len(text):
            result.append(["text", text[at:]])
        return result

    def blocks(self, value):
        if not value:
            return []
        lines = str(value).strip("\r\n").splitlines()
        i = 0
        blocks = []
        pending = []

        def flush():
            if pending:
                tokens = self.inline("\n".join(pending))
                pending.clear()
                if tokens:
                    blocks.append(dict(type="paragraph", text=tokens))

        while i < len(lines):
            line = lines[i].rstrip()
            i += 1
            if not line.strip():
                flush()
                continue
            if fence := _FENCE.match(line):
                flush()
                chunk = []
                while i < len(lines):
                    x = lines[i]
                    i += 1
                    if x.strip().startswith(fence[1]) and not x.strip().lstrip(fence[1][0]):
                        break
                    chunk.append(x)
                blocks.append(dict(type="code", value="\n".join(chunk)))
                continue
            # Consume multi-line math before interpreting bullets, emphasis or tables.
            if opener := re.search(
                r"(?<!\\)(\$\$|\\\[|\\begin\{(?:align\*?|equation\*?|gather\*?|aligned|gathered|cases|[pbBvV]?matrix)\})",
                line,
            ):
                close = {"$$": "$$", r"\[": r"\]"}.get(opener[0], opener[0].replace("begin", "end"))
                if close not in line[opener.end() :]:
                    end = i
                    size = len(line)
                    while end < len(lines) and size <= 8192:
                        size += len(lines[end]) + 1
                        end += 1
                        if close in lines[end - 1]:
                            line += "\n" + "\n".join(lines[i:end])
                            i = end
                            break
            if h := _HEADING.match(line):
                flush()
                blocks.append(dict(type="heading", text=self.inline(h[1])))
            elif (
                i < len(lines)
                and "|" in line
                and "|" in lines[i]
                and all(_RULE.fullmatch(c) for c in _cells(lines[i]))
            ):
                flush()
                header = _cells(line)
                i += 1
                table = [header]
                while i < len(lines) and "|" in lines[i] and lines[i].strip():
                    cells = _cells(lines[i])
                    if len(cells) > len(header):
                        break
                    table.append(cells + [""] * (len(header) - len(cells)))
                    i += 1
                blocks.append(dict(type="table", rows=[[self.inline(c) for c in row] for row in table]))
            elif bullet := _BULLET.match(line):
                flush()
                blocks.append(
                    dict(
                        type="list",
                        depth=min(6, len(bullet[1].expandtabs(2)) // 2),
                        marker=bullet[2] if bullet[2][0].isdigit() else "-",
                        text=self.inline(bullet[3]),
                    )
                )
            elif line.lstrip().startswith("> "):
                flush()
                blocks.append(dict(type="quote", text=self.inline(line.lstrip()[2:])))
            elif re.fullmatch(r"(?:-{3,}|\*{3,}|_{3,})", line.strip()):
                flush()
            else:
                pending.append(line)
        flush()
        return blocks


def md_escape(text):
    return re.sub(r"([\\`*_$\[\]<>!|#~])", r"\\\1", str(text))


def md_code(text):
    marker = "`" * (1 + max((len(m[0]) for m in re.finditer(r"`+", text)), default=0))
    return marker + (" " + text + " " if text.startswith("`") or text.endswith("`") else text) + marker


def md_inline(tokens, *, table=False):
    parts = []
    for token in tokens:
        kind, x = token[:2]
        if kind == "ref":
            parts.append(f"[{md_escape(x)}](#{token[2]})")
        elif kind == "code":
            parts.append(md_code(x))
        elif kind == "raw":
            if token[2]:
                parts.append(f'<a id="eq{token[2]}"></a>({token[2]}) ')
            parts.append("公式待核对 " + md_code(x))
        elif kind == "math":
            if table:
                # Escaping an absolute-value bar as a TeX double bar would
                # change the expression in renderers that parse math first.
                x = re.sub(r"\\\||\|", lambda m: r"\Vert{}" if m[0] == r"\|" else r"\vert{}", x)
            if n := token[2]:
                parts.append(f'\n\n<a id="eq{n}"></a>\n\n$$\n{x}\\tag{{{n}}}\n$$\n\n')
            else:
                parts.append("$" + x + "$")
        elif kind in ("em", "strong", "strike"):
            marker = {"em": "*", "strong": "**", "strike": "~~"}[kind]
            parts.append(marker + md_inline(x, table=table) + marker)
        else:
            parts.append(md_escape(x))
    return "".join(parts)


def md_blocks(blocks):
    lines = []
    previous = ""
    for block in blocks:
        k = block["type"]
        if lines and not (previous == k == "list"):
            lines.append("")
        previous = k
        content = md_inline(block.get("text", []))
        if k == "claim":
            lines.extend([f'<a id="{block["anchor"]}"></a>', ""])
            lines.append(
                "### "
                + "　".join(md_escape(block[x]) for x in ("title", "subtitle", "state") if block.get(x))
            )
        elif k == "list":
            lines.append("    " * block["depth"] + block["marker"] + " " + content)
        elif k == "caption":
            lines.append("**" + md_escape(block["title"]) + "**")
        elif k == "heading":
            lines.append("#### " + content)
        elif k == "quote":
            lines.append("> " + content)
        elif k == "code":
            fence = "`" * max(3, 1 + max((len(m[0]) for m in re.finditer(r"`+", block["value"])), default=0))
            lines.extend((fence, block["value"], fence))
        elif k == "table":
            for i, row in enumerate(block["rows"]):
                cells = [
                    re.sub(r"(?<!\\)\|", r"\\|", md_inline(cell, table=True)).replace("\n", " ")
                    for cell in row
                ]
                lines.append("| " + " | ".join(cells) + " |")
                if not i:
                    lines.append("| " + " | ".join(["---"] * len(row)) + " |")
        else:
            lines.append(content.strip())
    return "\n".join(lines)


FIELDS = (
    ("verification", "核验依据"),
    ("source_hash", "源文件 SHA-256"),
    ("declaration", "形式化声明"),
    ("signature", "声明原文"),
    ("file", "文件"),
    ("source", "出处"),
    ("calls", "实际调用"),
    ("imports", "外部调用"),
    ("preset_calls", "实际调用的预设声明"),
    ("dependencies", "依赖声明"),
)


def markdown_paper(data):
    paper = data["article"]
    lines = ["# " + md_escape(paper["title"]), "", paper["status"]]
    for part in paper["sections"]:
        lines += ["", "## " + part["title"], "", md_blocks(part["blocks"])]
    lines += ["", "## 核验与复现", "", f"项目编号 {md_code(data['id'])}"]
    if data.get("created_local"):
        lines += ["", "创建于 " + data["created_local"]]
    lines += ["", "核验范围为 Lean 代码与证明依赖，原文对应关系需另行确认。规划记录只说明思路。"]
    if data.get("toolchain"):
        lines += ["", "工具链 " + md_code(data["toolchain"])]
    link_labels = {row["anchor"]: row["label"] for row in paper["appendix"]}
    for row in paper["appendix"]:
        anchor = row["anchor"]
        name = row["label"]
        label = row.get("alias") or row["goal"]
        title = f"[{name}](#{anchor})" if name else f'<a id="{anchor}"></a>相关命题'
        lines += ["", f"### {title}　{md_code(label)}", ""]
        if row["status"] == "refuted":
            lines += ["核验对象为原断言的否定。", ""]
        if row["uses"]:
            lines += ["- 正文依据 " + "、".join(f"[{link_labels[link]}](#{link})" for link in row["uses"])]
        for key, label in FIELDS:
            values = row.get(key)
            if values:
                if isinstance(values, str):
                    values = [values]
                lines.append("- " + label + "　" + "、".join(md_code(v) for v in values))
    if data.get("citations"):
        lines += ["", "## 关联资料索引", ""]
        ids = {row["goal"]: row["anchor"] for row in paper["appendix"]}
        for cite in data["citations"]:
            location = str(cite["start"])
            if cite["end"] != cite["start"]:
                location += "–" + str(cite["end"])
            alias = md_escape(cite.get("claim_label") or cite["goal"])
            name = md_escape(cite["title"])
            lines.append(f"- [{alias}](#{ids[cite['goal']]})　{name}")
            lines.append(f"  - {md_escape(cite['source'])}　第 {location} 行")
    return lines
