"""Inert, bounded paper navigation. Every returned position is an original 1-based line."""

from collections import Counter
import re
import unicodedata

from . import documents, source
from .pilot_web import _url


# A document may be malformed, or a minified/generated source. Limit the
# derived data without altering any lines in the stored text or its digest.
_ROWS = 2048
_PAGE = re.compile(r"【PDF 第 \d+ 页】")
_YEAR = re.compile(r"\b(?:18|19|20)\d\d\b")
_DOI = re.compile(r"\b10\.\d{4,9}/[-._;()/:a-z0-9]+", re.I)
_ARXIV = re.compile(r"\barxiv(?:\.org/(?:abs|pdf|html)/|\s*[: ]\s*)(" + documents._ARXIV + r")(?![\w])", re.I)
_URL = re.compile(r"https?://[^\s<>{}\"\\]+", re.I)
_BIB = re.compile(r"\\bibitem\s*(?:\[[^\]]*\]\s*)?\{([^{}]{1,200})\}")
_NUM = re.compile(r"^(?:\[([^\]]{1,50})\]|(\d{1,4})[.)](?=\s+\S))\s*")
_ALIASES = dict(
    thm="theorem",
    lem="lemma",
    defn="definition",
    rem="remark",
    prop="proposition",
    cor="corollary",
    conj="conjecture",
    定理="theorem",
    引理="lemma",
    推论="corollary",
    定义="definition",
    命题="proposition",
    猜想="conjecture",
    例="example",
)
_KIND = source.PDF_KINDS + "|定理|引理|定义|命题|推论|猜想|例"
_PLAIN = re.compile(
    r"(" + _KIND + r")\s*((?-i:[A-Z])|\d+)((?:\.\d+)*)"
    r"(?=\.(?!\d)|[:：。．、]|\s*[(（]|$)",
    re.I,
)
_PROOF = re.compile(
    r"(?:proof(?:\s+of\s+(" + _KIND + r")\s+([\dA-Z]+(?:\.\d+)*))?|证明|证)"
    r"(?=\.(?!\d)|[:：。．]|$)",
    re.I,
)
# PDF text layers sometimes append a proof heading to the end of a display.
# Require a sentence boundary and a stand-alone heading, never a prose verb.
_PDF_PROOF = re.compile(r"(?<=[.。．])\s+(?:证明|证|Proof)(?=[.。．:：](?!\d))", re.I)
_EQUATION_TAG = re.compile(r"[(（]\d+(?:\.\d+)*[)）]")
_COUNTER = re.compile(
    r"\\(newtheorem|numberwithin|counterwithin|setcounter|addtocounter|appendix|chapter|(?:sub){0,2}section)\b(\*?)"
)
_THEOREM = re.compile(
    r"\s*\{([^{}]+)\}\s*(?:\[([^]]+)\]\s*)?\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}\s*(?:\[([^]]+)\])?"
)
_SCOPE = ("chapter", "section", "subsection", "subsubsection")
_COMPLETION = re.compile(
    r"(?:(?:completion|conclusion)\s*of\s*(?:the\s*)?proof\s*of|completion\s*of)\s*(.+)"
    r"|完成\s*(.+?)\s*的?证明|(.+?)\s*的?证明\s*"
    r"(?:的?(?:收尾|完成|结尾)|[（(](?:完|收尾)[）)]|(?P<continued>续|[（(]续[）)]))",
    re.I,
)
_COMPLETION_END = re.compile(
    r"(?:□|■|∎|QED|\\qed(?:here)?|(?<!未)证(?:明完)?毕|(?:completes|concludes|finishes)\s*the\s*proof)[.。．]?$",
    re.I,
)
_TEX_BREAK = re.compile(
    r"\\(?:part|chapter|(?:sub){0,2}section|(?:sub)?paragraph|appendix|bibliography|printbibliography)\b"
    r"|\\begin\{(?:thebibliography|proof)\}|\\end\{document\}"
)
_TEX_SKIP = re.compile(r"\\begin\{(verbatim\*?|lstlisting|minted|comment|proof|thebibliography)\}")
_TEX_MACRO = re.compile(r"\\(?:new|renew|provide)command\*?\s*\{\\([A-Za-z]+)\}\s*\[1\]\s*\{(.*)\}")
_BOLD_PARAGRAPH = re.compile(
    r"\\par\b\s*(?:\\(?:smallskip|medskip|bigskip|noindent)\b\s*)*"
    r"(?:\\textbf\s*\{|\{\s*\\bfseries\b)\s*(?:\\color\{[^{}]+\}\s*)?#1\s*\}\s*\\par"
)
_TEX_TITLE = re.compile(r"(?:\\noindent\s*)?\\([A-Za-z]+)\*?\s*\{([^{}]+)\}[.。:：]?")


def normalize_title(title):
    title = re.sub(r"\\(?:mathbb|mathbf|mathrm)\b", "", title)
    title = re.sub(r"\\([A-Z])\1\b", r"\1", title)
    return " ".join(re.findall(r"[^\W\d_]+|\d+", unicodedata.normalize("NFKC", title).casefold()))


def _compact(value):
    return " ".join(value.split())


def _groups(text, name):
    """Read balanced arguments without expanding macros or executing TeX."""
    pos = 0
    for match in re.finditer(r"\\(?:" + name + r")\s*(?:\[[^\]]*\]\s*)?\{", text):
        if match.start() < pos:
            continue
        depth = 1
        for brace in re.finditer(r"\\.|[{}]", text[match.end() : match.end() + 4096]):
            depth += (brace[0] == "{") - (brace[0] == "}")
            if not depth:
                pos = match.end() + brace.end()
                yield match.start(), pos, text[match.end() : pos - 1]
                break


def _metadata(text, lines, tex, pdf):
    meta = {}
    head = "\n".join(lines[:200])[:25000]
    front = re.split(
        r"(?im)^\s*(?:【PDF 第 2 页】|(?:#+\s*)?references\b|参考文献|\\(?:section|bibitem)\b)", text[:900], 1
    )[0]
    stamp = documents._STAMP.search(re.sub(r"(?m)^%\s*", "", front))
    if stamp:
        meta["arxiv"] = stamp[1]
    if tex:
        header = re.split(r"\\(?:maketitle\b|begin\{abstract\}|section\b|bibitem\b)", head, 1)[0]
        for _, _, title in _groups(header, "title"):
            meta["title"] = _compact(title)[:500]
            break
        authors = []
        for _, _, names in _groups(header, "author"):
            for start, end, _ in reversed(list(_groups(names, "thanks|email|footnote|affil|inst"))):
                names = names[:start] + names[end:]
            authors.extend(_compact(s) for s in re.split(r"\\and\b|\s+and\s+|\\\\", names) if s.strip())
        meta["authors"] = authors[:80]
        for _, _, date in _groups(header, "date"):
            if year := _YEAR.search(date):
                meta["year"] = year[0]
        if doi := re.search(r"\\doi\{\s*(" + _DOI.pattern + ")", header, re.I):
            meta["doi"] = doi[1].rstrip(".,;")
        if summary := re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", head, re.S):
            meta["summary"] = _compact(summary[1])[:2400]
    else:
        if title := re.search(r"(?m)^#\s+(.+)", head):
            meta["title"] = title[1][:500]
        abstract = re.search(r"(?im)^(?:abstract|摘要)\b\s*[.:：。]?\s*", head)
        before = head[: abstract.start()] if abstract else head
        if abstract:
            body = head[abstract.end() :]
            meta["summary"] = _compact(re.split(r"\n\n|\n1[. ]|\n(?:关键词|Keywords)\b", body, 1)[0])[:2400]
        if pdf and (abstract or stamp):
            header = [
                s
                for s in before.splitlines()[:12]
                if s and not _PAGE.match(s) and not documents._STAMP.match(s)
            ]
            if header and len(header[0]) > 3:
                meta["title"] = header[0][:500]
            if len(header) > 1 and re.search(r"[∗†‡]|\s+and\s+", header[1]):
                meta["authors"] = [s.strip() for s in re.split(r"[∗†‡]|\s+and\s+", header[1]) if s.strip()]
            if year := _YEAR.search(" ".join(header[2:4])):
                meta["year"] = year[0]
        for field, value in re.findall(
            r"(?im)^(title|authors?|year|doi|标题|作者|年份)\s*[:：]\s*(.+)", before[:1000]
        ):
            field = field.lower()
            if field in ("title", "标题"):
                meta["title"] = value[:500]
            elif field in ("author", "authors", "作者"):
                meta["authors"] = [x.strip() for x in re.split(r"[;；、]|\s+and\s+", value) if x.strip()]
            elif field == "doi" and (doi := _DOI.search(value)):
                meta["doi"] = doi[0].rstrip(".,;")
            elif field in ("year", "年份") and (year := _YEAR.search(value)):
                meta["year"] = year[0]
    return {k: v for k, v in meta.items() if v}


def citation(key, line, text):
    """Retain verbatim citation text alongside conservative locator hints."""
    body = _NUM.sub("", _BIB.sub("", text, 1), 1).strip()
    arxiv, doi, url = _ARXIV.search(body), _DOI.search(body), _URL.search(body)
    title = ""
    if quote := re.search(r"(?:''|“|\"|\x60\x60)(.+?)(?:''|”|\")", body):
        title = quote[1].rstrip(",.")
    elif part := re.search(r"(?:^|\b[a-zA-Z]{2,}\.\s+)([^.]{6,})\.(?:\s|$)", body):
        # Prefer the fragment following a surname over an author list.
        title = part[1]
        if part.start() == 0 and (next_part := re.match(r"([^.]{6,})\.", body[part.end() :])):
            title = next_part[1]
    return dict(
        key=key,
        line=line,
        text=text,
        title=title[:350],
        arxiv=arxiv[1] if arxiv else "",
        doi=doi[0].rstrip(".,;") if doi else "",
        url=(_url(url[0].rstrip(".,;")) or "") if url else "",
    )


def _bibliography(lines):
    active = False
    items = []
    length = 0
    truncated = False
    parts = (
        (i, part.strip())
        for i, line in enumerate(lines, 1)
        for part in (
            re.split(r"(?=\\(?:bibitem|end\{thebibliography\}))", line)
            if "\\bibitem" in line or "\\end{thebibliography}" in line
            else (line,)
        )
    )
    for i, s in parts:
        if not s or _PAGE.match(s) or s.isdigit():
            continue
        if re.fullmatch(
            r"(?i)(?:#{1,5}\s*)?(?:references|bibliography|参考文献|文献|\\begin\{thebibliography\}.*)", s
        ):
            active = True
            continue
        if s.startswith((r"\end{thebibliography}", r"\end{document}", r"\section", r"\chapter", "#")):
            active = False
        item = _BIB.match(s) or (active and _NUM.match(s))
        if item:
            if len(items) >= _ROWS:
                return items, True
            active = True
            items.append([next(g for g in item.groups() if g), i, ""])
            length = 0
        if active and items and not s.startswith(r"\end{"):
            if length + len(s) + bool(length) > 1600:
                truncated = True
            if length < 1600:
                items[-1][2] = (items[-1][2] + " " + s[:1600]).lstrip()[:1600]
                length = len(items[-1][2])
    return items, truncated


def _external(lines, refs):
    """Remember filenames and first source locations, never read a path supplied by TeX."""
    if not any(r"\bibliography" in s or r"\addbibresource" in s for s in lines):
        return None
    names, keys = {}, {}
    embedded = {key for key, _, _ in refs}
    commands = re.compile(
        r"(?<!\\)\\(bibliography|addbibresource|(?i:(?:paren|text|auto|foot|smart)?cite[pt]?))"
        r"\*?\s*(?:\[[^]\n]{0,512}\]\s*){0,2}\{([^{}]{1,4096})\}"
    )
    source_lines = []
    verbatim = ""
    for text in lines:
        if not verbatim and (env := re.match(r"\\begin\{(verbatim\*?|lstlisting|minted|comment)\}", text)):
            verbatim = env[1]
        source_lines.append("" if verbatim else re.sub(r"\\verb\*?([^\w\s]).*?\1", "", text))
        if verbatim and r"\end{" + verbatim + "}" in text:
            verbatim = ""
    body = "\n".join(source_lines)
    line, start = 1, 0
    for match in commands.finditer(body):
        line += body.count("\n", start, match.start())
        start = match.start()
        for value in match[2].split(","):
            key = value.strip()
            if not key or len(key) > 200 or "\\" in key:
                continue
            if match[1] in ("bibliography", "addbibresource"):
                if len(names) < 64:
                    names[key if key.lower().endswith(".bib") else key + ".bib"] = None
            elif key != "*" and key not in embedded and len(keys) < _ROWS:
                keys.setdefault(key, line)
    return dict(files=list(names), keys=keys) if names and keys else None


def _record(kind, number, title, first, last, label="", proof=None):
    kind = kind.lower()
    return dict(
        kind=_ALIASES.get(kind, kind)[:80],
        number=number[:40],
        title=title[:200],
        line=first,
        end=last,
        label=label,
        proof=proof.start if proof else 0,
        proofEnd=proof.end if proof else 0,
    )


def _section_proofs(lines, sections, proofs):
    # Outside proof environments require a named heading, or both explicit
    # opening and closing references to the same theorem.
    # A proof of Theorem X′ is not a proof of Theorem X.
    primed = re.compile(r"\{([^{}]+)\}\s*(?:\$\^?\{?)?(?:'|′|\\prime)")
    for key, spans in proofs.items():
        if isinstance(key, str):
            spans[:] = [span for span in spans if key not in primed.findall(lines[span.start - 1])]
    last = next(
        (i - 1 for i, s in enumerate(lines, 1) if s.startswith(r"\begin{thebibliography}")), len(lines)
    )
    for title, spans in sections.items():
        if len(spans) == 1 and re.fullmatch(
            r"(?i)proof of (?:\w+[ ~]*)?\\(?:c?ref|autoref)\{[^{}]+\}\.?", title
        ):
            refs = source._refs(title)
            span = spans[0]
            if len(refs) == 1 and not proofs.get(refs[0]) and span.start <= last:
                proofs[refs[0]].append(source._Span("proof", span.start, min(span.end, last)))
    named = {}
    target = r"\s+\w+[~ ]*\\ref\{([^{}]+)\}"
    opening = re.compile(r"\bbegin (?:the )?proof of" + target, re.I)
    closing = re.compile(r"\b(?:completes|concludes|finishes) (?:the )?proof of" + target, re.I)
    for i, s in enumerate(lines, 1):
        if "ref" not in s:
            continue
        if start := opening.search(s):
            named[start[1]] = i
        if end := closing.search(s):
            if end[1] in named and not proofs.get(end[1]):
                proofs[end[1]].append(source._Span("proof", named.pop(end[1]), i))


def _tex_index(lines):
    # Get statement spans from source.read's parser and interleave them
    # with counter edits. Counters are hints, never substitutes for labels.
    events, sections = [], []

    def collect(block, m):
        events.append((block.start, m.start(), "claim", (m[2], m.end(), block)))
        if len(sections) <= _ROWS:
            sections.append([block.start, lines[block.start - 1][:160]])

    for i, s in enumerate(lines, 1):
        if "\\" not in s:
            continue
        events.extend((i, m.start(), m[1], m[2]) for m in _COUNTER.finditer(s))
        if (
            s.startswith(
                (r"\chapter", r"\section", r"\subsection", r"\subsubsection", r"\label", r"\begin{equation}")
            )
            and len(sections) <= _ROWS
        ):
            sections.append([i, s[:160]])

    labels, headings, proofs, _ = source._Document("\n".join(lines)).scan(collect)
    names = {}
    for key, spans in labels.items():
        if len(spans) == 1 and len(key) <= 300:
            # The first label usually names the statement. Later labels
            # may refer to items in an embedded enumerate/list.
            names.setdefault(id(spans[0]), key)
    _section_proofs(lines, headings, proofs)

    scopes, kinds = {}, {}
    levels, values = Counter(), Counter()
    appendix = False

    def prefix(counter):
        scope = scopes.get(counter)
        result = ""
        if scope in _SCOPE:
            for level in _SCOPE[: _SCOPE.index(scope) + 1]:
                if level in levels or level == scope:
                    n = levels[level]
                    result += (chr(64 + n) if appendix and not result and 1 <= n <= 26 else str(n)) + "."
        return result

    index = []
    for i, pos, action, arg in sorted(events):
        s = lines[i - 1]
        if action == "appendix":
            appendix = True
            levels.clear()
        elif action in _SCOPE:
            if not arg:
                levels[action] += 1
                for child in _SCOPE[_SCOPE.index(action) + 1 :]:
                    levels.pop(child, None)
        elif action == "newtheorem":
            if m := _THEOREM.match(s, pos + len(action) + 1 + len(arg)):
                name, shared, title, scope = m.groups()
                kind = re.search(r"\b(?:" + _KIND + r")\b", title, re.I)
                kinds[name] = (
                    kind[0] if kind else title.strip().partition(" ")[0] or name,
                    "" if arg else shared or name,
                )
                if scope:
                    scopes[name] = scope
        elif action == "claim":
            if len(index) >= _ROWS:
                return sorted(sections)[:_ROWS], index, True
            name, start, block = arg
            kind, counter = kinds.get(name, (name.rstrip("*"), ""))
            number = ""
            if counter:
                part = prefix(counter)
                values[counter, part] += 1
                number = part + str(values[counter, part])
            label = names.get(id(block), "")
            linked = proofs.get(label) or proofs.get(id(block), [])
            # A joint proof can name several statements, and a statement can
            # participate in several proofs. Repeated labels still name one span.
            spans = {(p.start, p.end): p for p in linked}
            proof = next(iter(spans.values())) if len(spans) == 1 else None
            title = re.match(r"\s*\[([^]]*)\]", s[start:])
            item = _record(kind, number, title[1] if title else "", i, block.end, label, proof)
            if len(spans) > 1:
                item["proofs"] = [spans[key].bounds() for key in sorted(spans)]
            index.append(item)
        elif m := re.match(r"\s*\{([^{}]+)\}\s*\{([^{}]+)\}", s[pos + len(action) + 1 :]):
            key, value = m.groups()
            if action in ("counterwithin", "numberwithin"):
                scopes[key] = value
            elif re.fullmatch(r"-?\d{1,6}", value):
                counts, target = (levels, key) if key in _SCOPE else (values, (key, prefix(key)))
                counts[target] = (counts[target] if action == "addtocounter" else 0) + int(value)
    return sorted(sections)[:_ROWS], index, len(sections) > _ROWS


def _completion_heads(lines, tex):
    """Only standalone titles can name a completion. Never expand a TeX macro."""
    heads = {}
    commands = {"part", *_SCOPE, "paragraph", "subparagraph", "textbf"}
    skip = ""
    for i, s in enumerate(lines, 1):
        if tex:
            if not skip and (env := _TEX_SKIP.match(s)):
                skip = r"\end{" + env[1] + "}"
            if skip:
                if skip in s:
                    skip = ""
                continue
            if macro := _TEX_MACRO.fullmatch(s):
                if _BOLD_PARAGRAPH.fullmatch(macro[2].strip()):
                    commands.add(macro[1])
                else:
                    commands.discard(macro[1])
                continue
        elif s.lower() in ("references", "bibliography", "参考文献"):
            break
        if len(s) > 240 or not re.search(r"completion|conclusion|证明", s, re.I):
            continue
        style = None
        if tex:
            heading = _TEX_TITLE.fullmatch(s)
            if not heading or heading[1] not in commands:
                continue
            style, s = heading[1], heading[2].strip()
        title = re.sub(r"[.。．:：]$", "", s).replace("~", " ").strip()
        if m := _COMPLETION.fullmatch(title):
            if target := _PLAIN.fullmatch(next(g for g in m.groups() if g).strip()):
                kind = target[1].lower()
                key = _ALIASES.get(kind, kind), target[2] + target[3]
                heads[i] = key, s, style, m["continued"]
                if len(heads) > _ROWS:
                    return {}
    return heads


def _link_completions(lines, heads, index, sections, tex):
    # Resolve against the entire file so a later duplicate also rules out a link.
    targets = {}
    for item in index:
        key = item["kind"], item["number"]
        targets[key] = item if key not in targets else None
    counts = Counter(row[0] for row in heads.values())
    stops = {m["line"] for m in index} if tex else {i for i, _ in sections}
    for start, (key, title, style, continued) in heads.items():
        item = targets.get(key)
        if not item or counts[key] != 1 or item["end"] >= start:
            continue
        end = start
        for i in range(start + 1, len(lines) + 1):
            s = lines[i - 1]
            if i in stops or i in heads or (_TEX_BREAK.match(s) if tex else _PROOF.match(s)):
                break
            if tex and (heading := _TEX_TITLE.fullmatch(s)) and heading[1] == style:
                break
            if not s or _PAGE.fullmatch(s):
                continue
            if s.lower() in ("references", "bibliography", "参考文献"):
                break
            end = i
            if _COMPLETION_END.search(s):
                break
        # A continuation can itself be unfinished. Require a closing mark.
        if end > start and (not continued or _COMPLETION_END.search(lines[end - 1])):
            item.update(completion=start, completionEnd=end, completionTitle=title)


def _plain_index(lines, *, pdf=False, completions=()):
    sections, index, named = [], [], {}
    statement = proof = None
    # Ignore only repeated running heads directly after a page marker.
    # A new section or mathematical entry must still close the previous one.
    heads = {
        i + 1: re.sub(r"^\d+\s+|\s+\d+$", "", lines[i]).strip()
        for i, line in enumerate(lines, 1)
        if _PAGE.fullmatch(line) and i < len(lines) and not _PLAIN.match(lines[i])
    }
    repeats = Counter(heads.values())
    for i, s in enumerate(lines, 1):
        if i in completions:
            statement = proof = None
            continue
        if _PAGE.fullmatch(s) or (i in heads and repeats[heads[i]] > 1 and heads[i] != s):
            continue
        s = re.sub(r"^(?:#+\s+|\*\*|\s*> )", "", s)
        heading = re.match(r"^(?:\d+(?:\.\d+){0,4}\.?\s+[A-Z\u4e00-\u9fff]|第.{1,10}[章节])", s)
        claim = _PLAIN.match(s)
        section = lines[i - 1]
        # PDFKit may split a heading inside the keyword ("Propositi\non 5.4").
        # Join for matching only. Never move the cited line or join a number.
        if pdf and not claim and i < len(lines) and len(s) < len("proposition") and s.isalpha():
            joined = _PLAIN.match(s + lines[i])
            if joined and joined.end(1) > len(s):
                claim = joined
                section = s = joined.string
        if heading or lines[i - 1].startswith("#") or claim:
            if len(sections) >= _ROWS:
                return sections, index, True
            sections.append([i, section[:160]])
            statement = proof = None
        if claim:
            title = re.match(r"\s*[(（]([^)）]+)[)）]", s[claim.end() :])
            assignment = re.match(r"\s*(:=|=|＝)\s*(.+)", s[claim.end() + title.end() :]) if title else None
            if assignment and claim[1].casefold() in ("定义", "definition") and claim[2].isalpha():
                name = claim[2] + title[0].strip()
                rhs = re.split(r"[。；;]|\.(?=\s|$)", assignment[2], maxsplit=1)[0]
                statement = _record(claim[1], name, assignment[1] + " " + rhs, i, i)
            else:
                statement = _record(claim[1], claim[2] + claim[3], title[1] if title else "", i, i)
            index.append(statement)
            key = statement["kind"], statement["number"]
            named[key] = statement if key not in named else None
        elif m := _PROOF.match(s):
            target = (
                named.get((m[1].lower(), m[2]))
                if m[1]
                else (statement if statement and i - statement["line"] <= 40 else None)
            )
            statement = proof = None
            if target and not target["proof"]:
                proof = target
                proof["proof"] = i
        elif not s:
            # Poppler can separate a display, each of its rows, and its number
            # with blank lines. Bridge only gaps next to a distinct equation tag.
            if pdf and statement and 1 < i < len(lines):
                near = [lines[i - 2], lines[i]]
                if i + 2 < len(lines) and not lines[i + 1] and re.search(r"[=<>≥≤∈∉≠≈∼≡]", lines[i]):
                    near.append(lines[i + 2])
                if any(_EQUATION_TAG.fullmatch(line) for line in near):
                    continue
            if not (i < len(lines) and _PAGE.fullmatch(lines[i])):
                proof = None
                if i == len(lines) or not _PROOF.match(lines[i]):
                    statement = None
        elif s.lower() in ("references", "bibliography", "参考文献"):
            statement = proof = None
        elif statement:
            if i - statement["line"] > 40 or s.startswith(("As noted", "We now", "In this", "下面")):
                statement = None
            else:
                statement["end"] = i
        if pdf and statement and (joined := _PDF_PROOF.search(lines[i - 1])):
            # Both spans include this line. Keep the stored transcript and
            # line numbers intact, even for old citations into the statement.
            proof, statement = statement, None
            proof.update(end=i, proof=i, proofOffset=joined.start())
        if proof:
            proof["proofEnd"] = i
            if re.search(r"(□|■|∎|QED)\.?\s*$", s):
                proof = None
    return sections, index, False


# Each section can evolve independently without re-reading the other indexes.
VERSIONS = {"meta": 1, "math": 9, "bibliography": 3}


def parse(text, fmt, *, previous=None):
    previous = previous or {}
    versions = {} if previous.get("truncated") else previous.get("versions", {})
    fmt = fmt.lower().lstrip(".")
    tex = fmt in ("tex", "latex") or bool(
        re.search(r"\\(?:documentclass|newtheorem|begin\{(?:theorem|lemma|document)\})", text[:10000])
    )
    lines = []
    truncated = False
    commands = 0
    for s in text.splitlines():
        if len(lines) >= 250000 or commands > 150000:
            truncated = True
            break
        if len(s) > 16384:
            truncated = True
            s = s[:16384]
        if tex:
            if "%" in s:
                s = source._COMMENT.split(s, 1)[0]
            commands += s.count("\\")
        lines.append(s.strip())
    result = dict(versions=VERSIONS.copy())
    if tex:
        # A paper's notation is local. Never expand arbitrary TeX.
        symbols = re.findall(
            r"\\(?:newcommand|providecommand)\s*\{(\\[A-Za-z]{1,16})\}\s*\{(\\mathbb\{[A-Z]\})\}",
            "\n".join(lines[:250])[:30000],
        )
        if symbols:
            result["symbols"] = dict(symbols[:48])
    if versions.get("meta") == VERSIONS["meta"]:
        result["meta"] = previous["meta"]
    else:
        result["meta"] = _metadata(text, lines, tex, fmt in ("pdf", "pdf.txt"))
    if versions.get("math") == VERSIONS["math"]:
        result.update(sections=previous["sections"], math=previous["math"])
    else:
        pdf = fmt in ("pdf", "pdf.txt")
        heads = _completion_heads(lines, tex) if tex or pdf else {}
        sections, index, cut = _tex_index(lines) if tex else _plain_index(lines, pdf=pdf, completions=heads)
        truncated |= cut
        if heads and not truncated:
            _link_completions(lines, heads, index, sections, tex)
        result.update(sections=sections, math=index)
    if versions.get("bibliography") == VERSIONS["bibliography"]:
        result.update(refs=previous["refs"], bibliography=previous["bibliography"])
        if "external" in previous:
            result["external"] = previous["external"]
    else:
        refs, extra = _bibliography(lines)
        truncated |= extra
        result.update(refs=[[i, s] for _, i, s in refs], bibliography=[citation(*row) for row in refs])
        if tex and (external := _external(lines, refs)):
            result["external"] = external
    return dict(result, truncated=truncated)
