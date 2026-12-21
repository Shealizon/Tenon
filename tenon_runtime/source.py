"""Run-local, bounded TeX lookups. Source locations are hints, never proof evidence."""

import hashlib
import re
from array import array
from bisect import bisect_left, bisect_right
from collections import defaultdict
from dataclasses import dataclass
from functools import cached_property, lru_cache
from itertools import accumulate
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
            if not line:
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

    def matches(self, query, start, end):
        # Find only matching lines, even for a section deep in a book.
        pos, stop = self.offsets[start - 1], self.offsets[end]
        while pos < stop:
            hit = self.text.find(query, pos, stop)
            if hit < 0:
                break
            line = bisect_right(self.offsets, hit)
            yield line, dict(line=line, text=self.line(line)[:600])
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


def _read(doc, tool, args, source):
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
    if tool == "source.search":
        query, limit = args["query"], args.get("limit", 12)
        if not query.strip() or any(b in query for b in _BREAKS):
            raise RunError("搜索词需要单行非空文本")
        if type(limit) is not int or not 1 <= limit <= 100:
            raise RunError("limit 范围为 1 至 100")
        result["matches"] = []
        if offset > end:
            raise RunError("搜索续读位置越界")
        items = ((n, "matches", hit) for n, hit in doc.matches(query, max(start, offset), end))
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


def source_lookup(path, tool, args, *, text=None, source="paper.tex"):
    doc = _document(path) if path is not None else _Document(text)
    return _read(doc, tool, args, source)


def paper_context(path, start=None, end=None, *, known_version=None):
    if not path.is_file() or path.is_symlink():
        return None
    doc = _document(path)
    if start is None and known_version == doc.version:
        return dict(version=doc.version, lines=doc.size, unchanged=True)
    args = {"start": start, "end": end} if start is not None else {"include": []}
    return _read(doc, "source.read", args, "paper.tex")
