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
)
_KIND = r"theorem|lemma|proposition|corollary|definition|conjecture|remark|example|claim|定理|引理|定义|命题|推论|猜想"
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
_COUNTER = re.compile(
    r"\\(newtheorem|numberwithin|counterwithin|setcounter|addtocounter|appendix|chapter|(?:sub){0,2}section)\b(\*?)"
)
_THEOREM = re.compile(
    r"\s*\{([^{}]+)\}\s*(?:\[([^]]+)\]\s*)?\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}\s*(?:\[([^]]+)\])?"
)
_SCOPE = ("chapter", "section", "subsection", "subsubsection")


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
            proof = linked[0] if len(linked) == 1 else None
            title = re.match(r"\s*\[([^]]*)\]", s[start:])
            index.append(_record(kind, number, title[1] if title else "", i, block.end, label, proof))
        elif m := re.match(r"\s*\{([^{}]+)\}\s*\{([^{}]+)\}", s[pos + len(action) + 1 :]):
            key, value = m.groups()
            if action in ("counterwithin", "numberwithin"):
                scopes[key] = value
            elif re.fullmatch(r"-?\d{1,6}", value):
                counts, target = (levels, key) if key in _SCOPE else (values, (key, prefix(key)))
                counts[target] = (counts[target] if action == "addtocounter" else 0) + int(value)
    return sorted(sections)[:_ROWS], index, len(sections) > _ROWS


def _plain_index(lines):
    sections, index, named = [], [], {}
    statement = proof = None
    for i, s in enumerate(lines, 1):
        if _PAGE.match(s):
            continue
        s = re.sub(r"^(?:#+\s+|\*\*|\s*> )", "", s)
        heading = re.match(r"^(?:\d+(?:\.\d+){0,4}\.?\s+[A-Z\u4e00-\u9fff]|第.{1,10}[章节])", s)
        claim = _PLAIN.match(s)
        if heading or lines[i - 1].startswith("#") or claim:
            if len(sections) >= _ROWS:
                return sections, index, True
            sections.append([i, lines[i - 1][:160]])
            statement = proof = None
        if claim:
            title = re.match(r"\s*[(（]([^)）]+)[)）]", s[claim.end() :])
            statement = _record(claim[1], claim[2] + claim[3], title[1] if title else "", i, i)
            index.append(statement)
            key = statement["kind"], statement["number"]
            named[key] = statement if key not in named else None
        elif m := _PROOF.match(s):
            target = (
                named.get((m[1].lower(), m[2]))
                if m[1]
                else (index[-1] if index and i - index[-1]["end"] <= 3 else None)
            )
            statement = proof = None
            if target and not target["proof"]:
                proof = target
                proof["proof"] = i
        elif not s or s.lower() in ("references", "bibliography", "参考文献"):
            statement = proof = None
        elif statement:
            if i - statement["line"] > 40 or s.startswith(("As noted", "We now", "In this", "下面")):
                statement = None
            else:
                statement["end"] = i
        if proof:
            proof["proofEnd"] = i
            if re.search(r"(□|■|∎|QED)\.?\s*$", s):
                proof = None
    return sections, index, False


# Each section can evolve independently without re-reading the other indexes.
VERSIONS = {"meta": 1, "math": 1, "bibliography": 2}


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
        sections, index, cut = (_tex_index if tex else _plain_index)(lines)
        truncated |= cut
        result.update(sections=sections, math=index)
    if versions.get("bibliography") == VERSIONS["bibliography"]:
        result.update(refs=previous["refs"], bibliography=previous["bibliography"])
    else:
        refs, extra = _bibliography(lines)
        truncated |= extra
        result.update(refs=[[i, s] for _, i, s in refs], bibliography=[citation(*row) for row in refs])
    return dict(result, truncated=truncated)
