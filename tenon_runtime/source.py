"""Run-local, bounded TeX lookups. Source locations are hints, never proof evidence."""

import hashlib
import re
from array import array
from bisect import bisect_left, bisect_right
from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property, lru_cache
from itertools import accumulate, chain
from json.encoder import encode_basestring
from threading import Lock

from .state import RunError, encode


_HEADINGS = ("part", "chapter", "section", "subsection", "subsubsection")
_CLAIMS = {
    "theorem",
    "thm",
    "lemma",
    "lem",
    "proposition",
    "prop",
    "corollary",
    "cor",
    "conjecture",
    "definition",
    "defn",
    "remark",
    "rem",
    "example",
}
_ENVIRONMENTS = {"proof", "equation", "align", "alignat", "gather", "multline", "figure", "table"}
_MARK = re.compile(
    r"\\(part|chapter|section|subsection|subsubsection|begin|end|label|newtheorem)\*?\s*"
    r"(?:\[[^]]*\]\s*)?\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}"
)
_REF = re.compile(r"\\(?:ref|eqref|[Cc]ref|autoref|nameref|pageref|vref)\*?\s*\{([^{}]+)\}")
_COMMENT = re.compile(r"(?<!\\)%")
_OUTLINE = re.compile(
    r"\\(?:(?:sub)*section|chapter|part|title|label|begin\{"
    r"(?:thm|theorem|lem|prop|cor|def|conjecture|abstract))"
)
_PARTS = ("statement", "proof", "refs")
_BREAKS = "\r\n\v\f\x1c\x1d\x1e\x85\u2028\u2029"


@dataclass
class _Span:
    kind: str
    start: int
    end: int

    def bounds(self):
        return dict(start=self.start, end=self.end)


def _refs(line):
    return [k.strip() for group in _REF.findall(line) for k in group.split(",") if k.strip()]


class _Document:
    def __init__(self, text):
        self.version = hashlib.sha256(text.encode()).hexdigest()
        self.text = text
        self.offsets = array("Q", accumulate(map(len, text.splitlines(keepends=True)), initial=0))
        self.size = len(self.offsets) - 1

    def line(self, n):
        return self.text[self.offsets[n - 1] : self.offsets[n]].rstrip(_BREAKS)

    @cached_property
    def outline(self):
        if self.size <= 180 and len(self.text) <= 23000:
            return list(range(1, self.size + 1))
        numbers = list(range(1, min(20, self.size) + 1))
        for match in _OUTLINE.finditer(self.text):
            i = bisect_right(self.offsets, match.start())
            if i > numbers[-1] and not _COMMENT.search(self.text, self.offsets[i - 1], match.start()):
                numbers.append(i)
        return numbers

    @cached_property
    def structure(self):
        return self.scan()

    def scan(self, on_claim=None):
        # Match common TeX environments without running macros. A proof can
        # immediately follow a statement, or name it much later in the paper.
        labels, sections, proofs = defaultdict(list), defaultdict(list), defaultdict(list)
        headings, stack, references = [], [], []
        claims = _CLAIMS.copy()
        previous = None
        for i in range(1, self.size + 1):
            line = self.line(i).strip()
            if "%" in line:
                line = _COMMENT.split(line, 1)[0].rstrip()
            # A layout-only page break does not interrupt an adjacent proof.
            if not line or (
                line.startswith("\\")
                and re.fullmatch(r"\\(?:(?:new|clear|cleardouble)page|pagebreak(?:\s*\[[0-4]\])?)", line)
            ):
                continue
            if "ref" in line and (refs := _refs(line)):
                references.append((i, refs))
            adjacent, previous = previous, None
            for m in _MARK.finditer(line):
                command, value = m.groups()
                if command == "newtheorem":
                    claims.add(value.rstrip("*"))
                elif command in _HEADINGS:
                    while headings and _HEADINGS.index(headings[-1].kind) >= _HEADINGS.index(command):
                        headings.pop().end = i - 1
                    part = _Span(command, i, self.size)
                    headings.append(part)
                    for key in {value, str(i)}:
                        sections[key].append(part)
                    previous = part
                elif command == "label":
                    part = stack[-1] if stack else previous or adjacent or _Span("line", i, i)
                    labels[value].append(part)
                    if part.kind in _HEADINGS and sections[value][-1:] != [part]:
                        sections[value].append(part)
                elif value.rstrip("*") in _ENVIRONMENTS or value.rstrip("*") in claims:
                    env = value.rstrip("*")
                    if command == "begin":
                        block = _Span(env, i, i)
                        stack.append(block)
                        if on_claim and env in claims:
                            # Include unlabelled claims. The enclosing scan
                            # fills in the span end at the matching \end.
                            on_claim(block, m)
                        if env == "proof":
                            title = re.match(r"\s*\[([^]]*)\]", line[m.end() :])
                            targets = _refs(title[1]) if title else []
                            for key in targets:
                                proofs[key].append(block)
                            prior = previous or adjacent
                            if not targets and prior and prior.kind in claims:
                                # Indexes can distinguish two claims on the same line.
                                proofs[id(prior) if on_claim else prior.start].append(block)
                    elif stack and stack[-1].kind == env:
                        block = stack.pop()
                        block.end = i
                        if env in claims:
                            previous = block
        return labels, sections, proofs, references

    @cached_property
    def claim_numbers(self):
        """Recognize ordinary independent and shared TeX counters without expanding macros."""
        kinds = dict(thm="theorem", lem="lemma", cor="corollary", prop="proposition")
        counters, count, unnumbered, found = {}, defaultdict(int), set(), {}
        for match in re.finditer(
            r"\\newtheorem(\*?)\s*\{(\w+)\}\s*(?:\[(\w+)\]\s*)?\{[^{}\n]*\}\s*(\[\w+\])?",
            self.text,
        ):
            star, env, shared, reset = match.groups()
            if _COMMENT.search(self.text, self.text.rfind("\n", 0, match.start()) + 1, match.start()):
                continue
            counters[env] = shared or env
            if star or reset:
                unnumbered.add(env)
        # Custom resetting and formatting cannot be reproduced safely from a span.
        unnumbered.update(
            re.findall(r"\\(?:setcounter|addtocounter|numberwithin|counterwithin)\s*\{(\w+)\}", self.text)
        )

        def collect(span, mark):
            env = span.kind
            counter = counters.get(env, env)
            if mark[2].endswith("*") or counter in unnumbered or env in unnumbered:
                return
            count[counter] += 1
            kind = kinds.get(env, env)
            if kind in kinds.values():
                found[span.start] = None if span.start in found else dict(kind=kind, number=count[counter])

        labels, *_ = self.scan(collect)
        for label, spans in labels.items():
            if len(spans) == 1 and re.fullmatch(r"[\w:.-]{1,120}", label):
                span = spans[0]
                if found.get(span.start) and kinds.get(span.kind, span.kind) == found[span.start]["kind"]:
                    found[span.start].setdefault("label", label)
        return found

    def matches(self, query, start, end, tex=None):
        # Find only matching lines, even for a section deep in a book.
        pos, stop = self.offsets[start - 1], self.offsets[end]
        while pos < stop:
            if tex:
                match = tex.search(self.text, pos, stop)
                if not match:
                    break
                hit = match.start()
            else:
                hit = self.text.find(query, pos, stop)
                if hit < 0:
                    break
            line = bisect_right(self.offsets, hit)
            text = self.line(line)
            if tex and len(text) > 600:
                width = max(600, 64 + match.end() - hit)
                left = max(0, min(len(text) - width, hit - self.offsets[line - 1] - 64))
                text = text[left : left + width]
            else:
                text = text[:600]
            yield line, dict(line=line, text=text)
            pos = self.offsets[line]


# Multiple role threads share immutable snapshots. Include inode and ctime to
# notice in-place rewrites as well as atomic replacements of the run copy.
_lock = Lock()


@lru_cache(maxsize=3)
def _load(path, stamp):
    return _Document(path.read_text(encoding="utf-8"))


def _document(path):
    with _lock:
        if path.is_symlink() or not path.is_file():
            raise RunError("未找到本轮原文副本")
        stat = path.stat()
        return _load(path, (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns))


def paper_claims(folder, document, items):
    """Only attribute a paper number to a unique, pinned statement span."""
    if not isinstance(document, dict) or not document.get("sha256"):
        return {}
    try:
        path = folder / "input/paper.tex"
        if path.resolve() != path:
            return {}
        doc = _document(path)
        if doc.version != document["sha256"]:
            return {}
        numbers = doc.claim_numbers
    except (OSError, RunError, ValueError):
        return {}
    selected = {}
    for item in items:
        start = item.get("start")
        if type(start) is int and numbers.get(start):
            selected[start] = None if start in selected else item["goal"]
    return {goal: numbers[line] for line, goal in selected.items() if goal}


def _cursor(doc, tool, args):
    params = sorted((k, v) for k, v in args.items() if k not in ("cursor", "limit") and v != "")
    key = hashlib.sha256(encode([doc.version, tool, params]).encode()).hexdigest()[:20]
    cursor = args.get("cursor")
    if not cursor:
        return key, 0, 0
    m = re.fullmatch(r"([0-9a-f]+)\.(\d{1,15})\.(\d{1,15})", cursor)
    if not m or m[1] != key:
        raise RunError("续读位置无效或原文版本、查询条件已变化，请重新查询")
    return key, int(m[2]), int(m[3])


def _page(result, key, items, limit, column=0):
    """Paginate whole entries within the model budget. Split an oversized line losslessly."""
    remaining = 23800 - len(encode(result))
    for count, (pos, field, item) in enumerate(items):
        if count >= limit:
            result.update(truncated=True, next_cursor=f"{key}.{pos}.0")
            break
        if column:
            if field != "excerpt" or column >= len(item[1]):
                raise RunError("原文续读位置越界")
            item = [item[0], item[1][column:]]
            result["first_column"] = column + 1
        if field == "excerpt":
            # Same compact [line,"text"], encoding as encode(), without
            # constructing a full JSON encoder for each source line.
            cost = (
                remaining + 1
                if len(item[1]) >= remaining
                else len(encode_basestring(item[1])) + len(str(item[0])) + 4
            )
        else:
            cost = len(encode(item)) + 1
        if cost > remaining:
            offset = 0
            if not count and field == "excerpt":
                # Even escape-heavy text fits at six encoded characters per character.
                take = max(1, (remaining - 40) // 6)
                result[field].append([item[0], item[1][:take]])
                offset = column + take
            result.update(truncated=True, next_cursor=f"{key}.{pos}.{offset}")
            break
        result[field].append(item)
        remaining -= cost
        column = 0
    return result


def _outline(doc, result, key, offset, column):
    numbers = doc.outline
    full = doc.size <= 180 and len(doc.text) <= 23000
    result.update(outline=True, excerpt=[])
    items = (
        (k, "excerpt", [numbers[k], doc.line(numbers[k]) if full else doc.line(numbers[k])[:300]])
        for k in range(offset, len(numbers))
    )
    return _page(result, key, items, 220, column)


def _entries(doc, spans, references, offset):
    # Adjacent TeX environments may share a physical line.
    base = last = 0
    for span in sorted(spans, key=lambda s: s.start):
        start = max(span.start, last + 1)
        for n in range(start + max(0, offset - base), span.end + 1):
            yield base + n - start, "excerpt", [n, doc.line(n)]
        base += max(0, span.end - start + 1)
        last = max(last, span.end)
    for k in range(max(0, offset - base), len(references)):
        yield base + k, "refs", references[k]


# Same lexical boundaries as Panel's formulaMatch. Only fold typography that
# preserves a code point per symbol. NFKC also changes super/subscripts and ℝ.
_WIDTH = "（）［］｛｝＋－＊／＝＜＞＾：％０１２３４５６７８９"
_ITALIC = "".join(chr(n) if n != 0x1D455 else "ℎ" for n in range(0x1D434, 0x1D468))
_MATH_WIDTH = str.maketrans(
    _WIDTH + _ITALIC, "()[]{}+-*/=<>^:%0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
)
_VARIANTS = {chr(v): "[" + re.escape(chr(v) + chr(k)) + "]" for k, v in _MATH_WIDTH.items()}
_MATH_OP = re.compile(r"[=≠≤≥<>∈∉≈≡↔→+×*÷∧∨^∣%]")
_WORD = r"[^\W\u3400-\u9fff]"
_MATH_TOKEN = re.compile(_WORD + r"+'*|\S")


def formula_tokens(query):
    query = query.translate(_MATH_WIDTH)
    typed = re.search(r"^(?:theorem |lemma |\(|\[|\{).*:", query)
    if (_MATH_OP.search(query) or typed) and re.search(r"\w", query):
        return _MATH_TOKEN.findall(query)
    return None


def formula_hit(tokens, text):
    """Rank an entire expression above a subexpression, retaining the source offset."""
    if not text:
        return 0, 0
    if not text.isascii():
        text = text.translate(_MATH_WIDTH)
    if not all(t in text for t in tokens):
        return 0, 0
    spans = list(_MATH_TOKEN.finditer(text))
    terms = [m[0] for m in spans]
    best = (0, 0)
    for i in range(len(terms) - len(tokens) + 1):
        end = i + len(tokens)
        if terms[i] != tokens[0] or terms[i:end] != tokens:
            continue
        if tokens[0] in ("theorem", "lemma") and ":" in tokens and end < len(terms):
            continue
        if (i and _MATH_OP.fullmatch(terms[i - 1])) or (end < len(terms) and _MATH_OP.fullmatch(terms[end])):
            if not best[0]:
                best = (1, spans[i].start())
        else:
            return 2, spans[i].start()
    return best


_HAN_DIGIT = re.compile(r"(?<=[\u3400-\u9fff])\s*(?=[0-9])|(?<=[0-9])\s*(?=[\u3400-\u9fff])")
_LOCATION = re.compile(r"(?:第\s*)?[0-9]+(?:\s*[-–]\s*[0-9]+)?\s*[行页]")
_RANGE = re.compile(r"([0-9]+)\s*[-–]\s*([0-9]+)")
PDF_KINDS = "theorem|lemma|proposition|corollary|definition|conjecture|remark|example|claim"
_NUMBERED = re.compile(rf"(completion *of *)?({PDF_KINDS}) *([0-9]+(?:\.[0-9]+)*)", re.I | re.ASCII)


def location_query(query):
    text = query.translate(_MATH_WIDTH)
    return bool(_LOCATION.fullmatch(text) or _RANGE.fullmatch(text))


def pdf_pattern(query):
    tokens = formula_tokens(query)
    if tokens:
        # Repeated operands and operator order matter. No substring hit on
        # “12” for “2”, and spaces between separate words cannot disappear.
        word = re.compile(_WORD)
        parts = []
        for i, token in enumerate(tokens):
            if i:
                parts.append(r"\s+" if word.match(tokens[i - 1]) and word.match(token) else r"\s*")
            parts.extend(_VARIANTS.get(c, re.escape(c)) for c in token)
        if word.match(tokens[0]):
            parts.insert(0, rf"(?<!{_WORD})")
        if word.match(tokens[-1]):
            parts.append(rf"(?!{_WORD}|')")
        return re.compile("".join(parts))

    def digits(s):
        return "".join(_VARIANTS[c] if c in "0123456789" else re.escape(c) for c in s)

    # A bare range also matches the other dash *inside* a printed citation.
    # Keep the literal alternative for arithmetic outside a citation.
    text = query.translate(str.maketrans("０１２３４５６７８９－", "0123456789-"))
    # A page can contain both spaced and joined references. Match them in
    # source order, retaining exact spans and full dotted-number boundaries.
    if m := _NUMBERED.fullmatch(text.replace("．", ".")):
        boundary = r"(?<![\w.'’])"
        if m[1]:
            prefix = boundary + r"completion *of *"
        else:
            prefix = rf"(?:{boundary}|(?<={boundary}completion of)|(?<={boundary}completionof))"
        number = digits(m[3]).replace(r"\.", "[.．]")
        return re.compile(prefix + m[2] + " *" + number + r"(?![\w'’′]|[.．][\w])", re.I)
    if match := _RANGE.fullmatch(text):
        cite = r"\s*".join(("第", digits(match[1]), "[-–]", digits(match[2]), "[行页]"))
        return re.compile(cite + "|" + digits(text))
    if _LOCATION.fullmatch(text):
        parts = re.findall(r"[0-9]+|\S", text)
        return re.compile(r"\s*".join("[-–]" if item in ("-", "–") else digits(item) for item in parts))
    if len(text) == 1 and text.translate(_MATH_WIDTH) in _VARIANTS and not text.isdigit():
        letter = text.translate(_MATH_WIDTH)
        if letter.isalpha():
            return re.compile(_VARIANTS[letter])
    return re.compile(r"\s*".join(map(digits, _HAN_DIGIT.split(text))))


def source_hits(query, line, start, end, markers=()):
    """Yield original offsets; only join a math continuation within one PDF page."""
    pattern = pdf_pattern(query)
    skip = set(markers)
    wrapped = bool(skip and formula_tokens(query))
    for n in range(start, end + 1):
        if n in skip:
            continue
        text = line(n)
        size = len(text)
        if wrapped and n < end and n + 1 not in skip:
            left = text.rstrip()
            right = line(n + 1)
            # Plain extracted text has no geometry. Require a continuation
            # operator, reject blank lines, column gaps and page markers.
            if (
                left
                and right.strip()
                and (_MATH_OP.fullmatch(left[-1]) or _MATH_OP.match(right.lstrip()))
                and not re.search(r"\t| {4,}", left.strip() + right.lstrip())
            ):
                text += "\n" + right
        for hit in pattern.finditer(text):
            if hit.start() >= size:
                break
            yield n, text if hit.end() > size else text[:size], hit


def _word_candidates(doc, query, start, end, markers, *, excerpt=False):
    """Page hints only. The viewer must confirm the spaces on the original page."""
    if not re.fullmatch(r"[a-zA-Z]+(?: +[a-zA-Z]+){1,11}", query) or len(query) < 6:
        return []
    words = query.split()
    pattern = re.compile(r"(?<![\w.])" + r" *".join(words) + r"(?![\w'])")
    found = {}
    for n in range(start, end + 1):
        text = doc.line(n)
        if words[0] not in text:
            continue
        for hit in pattern.finditer(text):
            page = bisect_right(markers, n)
            # Repeated phrases on the same page cannot identify a unique line.
            if page in found:
                found[page] = None
                continue
            row = dict(page=page, line=n)
            if excerpt:
                left = max(0, hit.start() - 80)
                row.update(text=text[left : left + 600], extracted=hit[0])
            found[page] = row
            if len(found) > 12:
                return []
    return [row for row in found.values() if row]


def _pdf_hits(doc, query, start, end, offset, result, limit, markers, reader):
    # Text search lists lines. The PDF viewer navigates individual matches,
    # including repeats on one line. Retain only one bounded page of results.
    rows, counts, total = [], defaultdict(int), 0
    last = 0
    hits = source_hits(query, doc.line, start, end, markers)
    grouped = None
    if re.fullmatch(r"[1-9][0-9]{3,17}", query):
        first = next(hits, None)
        if first:
            hits = chain((first,), hits)
        else:
            grouped = format(int(query), ",")
            hits = source_hits(grouped, doc.line, start, end, markers)
    for n, text, hit in hits:
        if not reader and last == n:
            continue
        page = bisect_right(markers, n)
        # Count every original glyph sequence for PDF.js. Only list a fallback
        # match when the full number is the value of a known report metric.
        occurrence = counts[page]
        counts[page] += 1
        if grouped and (
            not re.search(
                r"(?:Token\s*总量|模型请求|峰值并发|峰值内存（字节）)\s*[:：]?\s*$",
                text[max(0, hit.start() - 40) : hit.start()],
            )
            or not re.match(r"(?:\s|$)", text[hit.end() :])
        ):
            continue
        last = n
        if offset <= total <= offset + limit:
            left = max(0, min(len(text) - 600, hit.start() - 80))
            row = dict(line=n, text=text[left : left + 600])
            if "\n" in text:
                row["end"] = n + 1
            if reader:
                row.update(page=page, occurrence=occurrence)
            if grouped:
                row["matchedQuery"] = grouped
            rows.append((total, "matches", row))
        total += 1
    if offset > total:
        raise RunError("搜索续读位置越界")
    if reader:
        for _, _, row in rows:
            row["pageCount"] = counts[row["page"]]
    result["matchCount"] = total
    return rows


def tex_identifier(query):
    """Ignore only Tenon's literal break hints within a single identifier."""
    if 1 < len(query) <= 200 and re.fullmatch(r"[\w'./]+", query):
        return re.compile(r"(?:\\allowbreak\{\})?".join(r"\\?_" if c == "_" else re.escape(c) for c in query))


def _read(doc, tool, args, source, pdf_lines=None, tex=None):
    key, offset, column = _cursor(doc, tool, args)
    result = dict(source=source, version=doc.version, lines=doc.size, truncated=False)
    label, section = args.get("label"), args.get("section")
    include = args.get("include", [])
    if not isinstance(include, list) or any(p not in _PARTS for p in include):
        raise RunError("include 只支持 statement、proof、refs")
    if (section or label or include) and ("start" in args or "end" in args):
        raise RunError("不能同时按行和按原文结构读取")
    if section or label or include:
        labels, sections, proofs, refs = doc.structure
    start, end = 1, doc.size
    for field, selector in (("section", section), ("label", label)):
        if not selector:
            continue
        index = sections if field == "section" else labels
        options = [s for s in index.get(selector, []) if start <= s.start <= end]
        if len(options) != 1:
            result.update(status="ambiguous" if options else "not_found", candidates=[])
            return _page(
                result, key, ((k, "candidates", options[k].bounds()) for k in range(offset, len(options))), 24
            )
        chosen = options[0]
        start, end = chosen.start, chosen.end
        result[field] = chosen.bounds()
    if tool in ("source.search", "pdf.search"):
        query, limit = args["query"], args.get("limit", 12)
        if not query.strip() or any(b in query for b in _BREAKS):
            raise RunError("搜索词需要单行非空文本")
        if type(limit) is not int or not 1 <= limit <= 100:
            raise RunError("limit 范围为 1 至 100")
        result["matches"] = []
        if pdf_lines is not None:
            reader = tool == "pdf.search"
            # PDF hits are indivisible. Use the cursor's column slot for direction,
            # with the reverse offset just past the last requested match.
            reverse = reader and column == 1
            first = max(0, offset - limit) if reverse else offset
            items = _pdf_hits(doc, query, start, end, first, result, limit, pdf_lines, reader)
            if not result["matchCount"] and pdf_lines and (reader or args.get("raw")):
                candidates = _word_candidates(doc, query, start, end, pdf_lines, excerpt=not reader)
                if candidates:
                    result["wordCandidates"] = candidates
            if reverse:
                if not 0 < offset <= result["matchCount"]:
                    raise RunError("搜索续读位置越界")
                # Spend the response budget from the end so even long lines
                # cannot displace the hit immediately before the cursor.
                _page(result, key, reversed(items[: offset - first]), limit)
                result["matches"].reverse()
                result["truncated"] = offset < result["matchCount"]
                if result["truncated"]:
                    result["next_cursor"] = f"{key}.{offset}.0"
                else:
                    result.pop("next_cursor", None)
                offset -= len(result["matches"])
            else:
                _page(result, key, items, limit)
            if reader:
                result["matchOffset"] = offset
                if offset or result["truncated"]:
                    result["previous_cursor"] = f"{key}.{offset or result['matchCount']}.1"
            return result
        if offset > end:
            raise RunError("搜索续读位置越界")
        items = ((n, "matches", hit) for n, hit in doc.matches(query, max(start, offset), end, tex))
        return _page(result, key, items, limit)
    if not label and not section and args.get("include") == [] and not {"start", "end"} & args.keys():
        return _outline(doc, result, key, offset, column)
    start, end = args.get("start", start), args.get("end", end)
    if (
        type(start) is not int
        or type(end) is not int
        or not 1 <= start <= end <= doc.size
        or (tool != "reference.read" and "end" in args and end - start >= 180)
    ):
        raise RunError("原文读取须在范围内，每次 1 至 180 行")
    spans, targets, linked = [_Span("range", start, end)], [], []
    if label:
        include = include or _PARTS
        linked = proofs.get(start, []) + (proofs.get(label, []) if len(labels[label]) == 1 else [])
        result["statement"] = result.pop("label")
        result["proof"] = [p.bounds() for p in linked[:32]]
        if len(linked) > 32:
            result["proof_ranges_truncated"] = True
        if "statement" not in include:
            spans = []
        if "proof" in include:
            spans.extend(linked)
    if "refs" in include:
        result["refs"] = []
        seen = {label}
        for span in spans or [chosen, *linked]:
            for k in range(bisect_left(refs, (span.start,)), bisect_left(refs, (span.end + 1,))):
                n, names = refs[k]
                for name in names:
                    if name not in seen:
                        seen.add(name)
                        targets.append(
                            dict(
                                line=n, label=name[:300], targets=[x.start for x in labels.get(name, [])[:8]]
                            )
                        )
        if include == ["refs"]:
            spans = []
    result["excerpt"] = []
    return _page(result, key, _entries(doc, spans, targets, offset), 180, column)


def source_lookup(path, tool, args, *, text=None, source="paper.tex", pdf_lines=None, tex=None):
    doc = _document(path) if path is not None else _Document(text)
    return _read(doc, tool, args, source, pdf_lines, tex)


def paper_context(path, start=None, end=None, *, known_version=None):
    if not path.is_file() or path.is_symlink():
        return None
    doc = _document(path)
    if start is None and known_version == doc.version:
        return dict(version=doc.version, lines=doc.size, unchanged=True)
    args = {"start": start, "end": end} if start is not None else {"include": []}
    return _read(doc, "source.read", args, "paper.tex")
