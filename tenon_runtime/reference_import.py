"""Read pasted citations locally. Only explicit lookups send a title or identifier."""

from functools import lru_cache
from http.client import HTTPException
import json
import re
from urllib.parse import quote, urlencode

from . import documents, papers
from .pilot_web import _url
from .reference_index import citation, normalize_title
from .state import RunError
from .version import USER_AGENT

_DOI = re.compile(r"\b10\.\d{4,9}/[^\s{}<>\"'，；]+", re.I)
_ARXIV = re.compile(r"(?<![\w./])(" + documents._ARXIV + r")(?![\w/])", re.I)
_URL = re.compile(r"https://[^\s<>\[\]{}\"'，；]+")
_BIB = re.compile(r"(?im)^[ \t]*@\w+[ \t]*[{(]")
_BIB_KEY = re.compile(r"(?i)^@\w+\s*[{(]\s*([^,\s{}]{1,200})\s*,")
_RIS = re.compile(r"(?m)^TY  - ")
_NUMBERED = re.compile(r"(?m)^[ \t]*(?:\[[^\]\n]{1,16}\]|\d{1,4}[.)][ \t]+(?=\S)|\\bibitem\b)")


def _split(text):
    if not isinstance(text, str) or not text.strip() or len(text.encode()) > 1048576 or "\0" in text:
        raise RunError("请粘贴 1 MiB 以内的题录")
    text = re.sub(r"(?im)^[ \t]*(?:references|bibliography|参考文献)[ \t]*$", "", text)
    cuts = sorted({m.start() for pat in (_BIB, _RIS, _NUMBERED) for m in pat.finditer(text)})
    if len(cuts) > 200:
        raise RunError("一次最多识别 200 项")
    for start, end in zip([0, *cuts], [*cuts, len(text)]):
        segment = text[start:end].strip()
        if not segment:
            continue
        split = 0
        if _BIB.match(segment):
            opened, quotes = 0, False
            for brace in re.finditer(r'\\.|[{}()"]', segment):
                c = brace[0]
                if c == '"':
                    quotes = not quotes
                elif not quotes and c in ("{", "("):
                    opened += 1
                elif not quotes and c in ("}", ")"):
                    opened -= 1
                    if not opened:
                        split = brace.end()
                        break
        elif _RIS.match(segment):
            end_record = re.search(r"(?m)^ER  -[^\n]*", segment)
            split = end_record.end() if end_record else 0
        if split:
            yield segment[:split]
            segment = segment[split:].strip()
        elif _BIB.match(segment) or _RIS.match(segment) or _NUMBERED.match(segment):
            yield segment
            continue
        for line in segment.splitlines():
            line = line.strip()
            if not line:
                continue
            pieces = re.split(r"[\s,，;；]+", re.sub(r"(?i)arxiv:\s+", "arXiv:", line))
            if len(pieces) > 1 and all(
                papers.identifier(p) or _DOI.fullmatch(p) or _url(p) for p in pieces if p
            ):
                yield from filter(None, pieces)
            else:
                yield line


def _bibfields(text):
    # BibTeX quoted or braced fields, including nested math braces. Never run TeX.
    pos = 0
    field = re.compile(r'\b(\w+)\s*=\s*([{"]?)')
    while True:
        match = field.search(text, pos)
        if not match:
            break
        left = pos = match.end()
        delim = match[2]
        depth = 1 if delim == "{" else 0
        while pos < len(text):
            c = text[pos]
            if c == "\\":
                pos += 2
                continue
            if c == "{":
                depth += 1
            if c == "}":
                depth -= 1
                if depth <= 0 and delim != '"':
                    break
            if not depth and (c == delim or not delim and c == ","):
                break
            pos += 1
        yield match[1].lower(), " ".join(text[left:pos].split())
        pos += 1


def _ungroup(value):
    """Remove just a complete outer BibTeX group. Keep TeX, math and raw records intact."""
    if value.startswith("{") and value.endswith("}"):
        depth = 0
        for m in re.finditer(r"\\.|[{}]", value):
            depth += (m[0] == "{") - (m[0] == "}")
            if not depth:
                if m.end() == len(value):
                    return value[1:-1].strip()
                break
    return value


def _authors(value):
    # A corporate author can itself contain " and ".
    depth = start = 0
    for m in re.finditer(r"\\.|[{}]| and ", value, re.I):
        depth += (m[0] == "{") - (m[0] == "}")
        if not depth and m[0].lower() == " and ":
            yield _ungroup(value[start : m.start()])
            start = m.end()
    yield _ungroup(value[start:])


def _describe(text):
    fields, authors = {}, []
    if _BIB.match(text):
        fields = dict(_bibfields(text))
        authors = list(_authors(fields.get("author", "")))
        fields["title"] = _ungroup(fields.get("title", ""))
    elif _RIS.match(text):
        for code, val in re.findall(r"(?m)^([A-Z0-9]{2})  - (.+)$", text):
            if code in ("AU", "A1"):
                authors.append(val.strip())
            if code in ("TI", "T1", "PY", "Y1", "UR"):
                fields["title" if code.startswith("T") else "url" if code == "UR" else "year"] = val.strip()
    url = _URL.search(fields.get("url") or text)
    url = _url(url[0].rstrip(".,;。")) if url else ""
    arxiv = papers.identifier(url) or papers.identifier(text)
    doi = _DOI.search(text)
    if not arxiv:
        number = _ARXIV.search(fields.get("eprint") or text)
        arxiv = number[1] if number else ""
    year = re.search(r"\b(?:19|20)\d\d\b", fields.get("year", "") or text)
    title = fields.get("title", "")
    if not title and _NUMBERED.match(text):
        title = citation("", 1, text)["title"]
    if not title and not fields and not arxiv and not doi and not url:
        quoted = re.search(r"(?:``|[“\"])(.+?)(?:''|[”\"])", text)
        title = quoted[1] if quoted else _NUMBERED.sub("", text).strip()
    return dict(
        text=text[:4000],
        **({"key": match[1]} if (match := _BIB_KEY.match(text)) else {}),
        title=" ".join(title.split())[:350],
        authors=[a[:140] for a in authors if a][:32],
        year=year[0] if year else "",
        doi=doi[0].rstrip(".,;。") if doi else "",
        arxiv=arxiv,
        url=url or "",
    )


def clean(item):
    if not isinstance(item, dict):
        raise RunError("题录无效")
    out = {}
    for k, n in (("text", 4000), ("title", 350), ("year", 4), ("arxiv", 80), ("doi", 512), ("url", 2048)):
        value = item.get(k) or ""
        if not isinstance(value, str) or len(value) > n or "\0" in value:
            raise RunError("题录字段过长或格式无效")
        out[k] = value.strip()
    authors = item.get("authors", [])
    if (
        not isinstance(authors, list)
        or len(authors) > 64
        or any(not isinstance(a, str) or len(a) > 300 for a in authors)
    ):
        raise RunError("作者格式无效")
    out["authors"] = [a.strip() for a in authors if a.strip()]
    if out["url"] and not _url(out["url"]):
        raise RunError("请提供有效的 HTTPS 地址")
    if out["doi"] and not _DOI.fullmatch(out["doi"]):
        raise RunError("DOI 格式无效")
    if out["arxiv"] and not papers.identifier(out["arxiv"]):
        raise RunError("arXiv 编号无效")
    if out["year"] and not re.fullmatch("[0-9]{4}", out["year"]):
        raise RunError("年份须为四位数字")
    out["arxiv"] = papers.identifier(out["arxiv"]) or papers.identifier(out["url"]) or ""
    if not any(out.get(k) for k in ("text", "title", "arxiv", "doi", "url")):
        raise RunError("缺少题录信息")
    return out


def identify(text):
    result = []
    for entry in _split(text):
        if len(result) >= 200:
            raise RunError("一次最多识别 200 项")
        result.append(_describe(entry))
    return result


@lru_cache(maxsize=256)
def _crossref(doi, title):
    path = (
        "/works/" + quote(doi, safe="") if doi else "/works?" + urlencode({"query.title": title, "rows": 3})
    )
    conn = papers._PublicHTTPS("api.crossref.org", timeout=7)
    try:
        conn.request("GET", path, headers={"User-Agent": USER_AGENT, "Accept": "application/json"})
        with conn.getresponse() as res:
            if res.status != 200:
                raise RunError("未取得 DOI 题录")
            body = json.loads(documents._bounded(res, 1024 * 1024))["message"]
        entries = []
        for item in [body] if doi else body["items"]:
            key = item.get("DOI", "")
            if not _DOI.fullmatch(key) or (doi and doi.casefold() != key.casefold()) or not item.get("title"):
                continue
            by = [
                " ".join(a.get(k, "") for k in ("given", "family")).strip()
                for a in item.get("author", [])[:32]
            ]
            year = str(item.get("published", {}).get("date-parts", [[""]])[0][0])
            entries.append(
                dict(
                    title=item["title"][0][:350],
                    doi=key,
                    authors=by,
                    year=year,
                    url="https://doi.org/" + key,
                    arxiv="",
                )
            )
        return entries
    except (HTTPException, OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as exc:
        raise RunError("DOI 查询暂不可用") from exc
    finally:
        conn.close()


def recognize(item):
    item = clean(item)
    if item["arxiv"]:
        result = papers.search(item["arxiv"])
        if not result["results"]:
            raise RunError(result.get("error") or "未找到 arXiv 记录")
        return [dict(item, **r) for r in result["results"]]
    if item["doi"]:
        papers.validate(item["doi"])
        records = _crossref(item["doi"], "")
        return [dict(item, **r) for r in records]
    if item["url"]:
        return [item]
    title = item["title"]
    if len(title) < 4 or len(title) > 300:
        raise RunError("请补充论文题名或编号")
    papers.validate(title)
    result = papers.search(title)
    records = result["results"]
    exact = [r for r in records if normalize_title(r["title"]) == normalize_title(title)]
    if not exact:
        try:
            records = records + _crossref("", title)
        except RunError:
            if not records:
                raise RunError(result.get("error") or "未找到文献")
        exact = [r for r in records if normalize_title(r["title"]) == normalize_title(title)]
    return [dict(item, **r, uncertain=not bool(exact)) for r in (exact or records)[:5]]
