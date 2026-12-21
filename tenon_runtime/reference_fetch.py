"""Resolve one cited paper. No model text is a download destination or proof input."""

from functools import lru_cache
import json
import re

from . import documents, papers, reference_import, references as refs
from .reference_index import normalize_title
from .state import BudgetExhausted, RunError


_NO_PUBLIC = "缺少可核对的公开题录，请提供 arXiv 编号、DOI 或通过 Pilot 确认"


def _fail(key, reason, status="unavailable", *, bibliographic=False):
    return dict(status=status, key=key, reason=reason, bibliographic=bibliographic)


def _ready(key, doc, *, existing=True):
    if not doc["parsed"] or doc["status"] == "failed":
        return _fail(key, "原件已入库，解析未完成", bibliographic=True)
    return dict(
        status="ready",
        key=key,
        existing=existing,
        id=doc["id"],
        title=doc["title"],
        arxiv=doc["arxiv"],
        doi=doc["doi"],
        digest=doc["files"][0]["digest"],
        mathCount=doc["mathCount"],
        refCount=doc["refCount"],
    )


def _name(item):
    if item.get("arxiv"):
        return "arxiv:" + item["arxiv"].lower()
    if item.get("doi"):
        return "doi:" + item["doi"].casefold()
    return "title:" + refs._hash(
        normalize_title(item["title"]) + "|" + "|".join(_surnames(item.get("authors", ())))
    )


def _surnames(authors):
    # arXiv Atom uses given-name first, while /abs often has "family, given".
    return sorted(words[-1] for name in authors if (words := normalize_title(name.split(",")[0]).split()))


def _matches(item, record):
    if item.get("arxiv"):
        number = record.get("arxiv", "").lower()
        if item["arxiv"].lower() not in (number, re.sub(r"v\d+$", "", number)):
            return False
    if item.get("title") and normalize_title(item["title"]) != normalize_title(record["title"]):
        return False
    expected = _surnames(item.get("authors", ()))
    return not expected or expected == _surnames(record.get("authors", ()))


def _citations(db, docs, query):
    """Use the script index only. User/Pilot edits are never outbound search terms."""
    prefix = query.split(maxsplit=1)[0].strip("[]").casefold()
    title = normalize_title(query)
    rows = db.execute(
        """SELECT f.doc,f.digest,f.fmt,a.body FROM files f JOIN analysis a
                          ON f.digest=a.digest AND f.fmt=a.fmt AND a.version=?
                          ORDER BY f.fmt='tex' DESC""",
        (refs._PARSER,),
    )
    for doc, digest, fmt, body in rows:
        parent = docs[doc]
        for entry in json.loads(body)["bibliography"]:
            name = entry.get("title", "")
            if not (
                (prefix and prefix == entry["key"].casefold()) or (title and title == normalize_title(name))
            ):
                continue
            authors = []
            if name and name in entry["text"]:
                lead = entry["text"].split(name, 1)[0]
                lead = re.sub(r"^(?:\\bibitem(?:\[[^]]+\])?\{[^}]*\}|\[[^]]+\]|\d+[.)])", "", lead)
                lead = re.sub(r"\\\w+\s*\{?\s*$", "", lead).strip(' \t,.;:{\x60"“')
                authors = re.split(r"\s+and\s+|;\s*|,\s+(?=[A-Z]\.)", lead) if lead else []
            yield dict(
                title=name,
                authors=authors,
                arxiv=entry.get("arxiv") or papers.identifier(entry.get("url")) or "",
                doi=entry.get("doi", ""),
                public=digest in parent.get("publicFiles", ()),
                origin=(parent["arxiv"], fmt, digest),
            )


def prepare(journal, query):
    """Resolve exact local identities before assigning an asynchronous download."""
    if not isinstance(query, str) or len(query) > 512 or not query.isprintable() or not query.strip():
        return _fail("", "请提供一个书目键、论文题名、arXiv 编号或 DOI")
    query = query.strip()
    number = papers.identifier(query)
    doi = re.sub(r"^(?:https://doi\.org/|doi:\s*)", "", query, flags=re.I)
    doi = doi if reference_import._DOI.fullmatch(doi) else ""
    item = dict(arxiv=number or "", doi=doi, title="", authors=[])
    config = journal.info()["config"]
    with refs._store(journal.path) as db:
        refs._seed(journal.home, journal.path, db, config)
        refs._upgrade(db)
        docs = refs._catalog(db)
        if not number and not doi:
            entries = list(_citations(db, docs, query))
            if len({(_name(e), tuple(_surnames(e["authors"]))) for e in entries}) > 1:
                return _fail("query:" + refs._hash(query), "书目键有多个对应项，请指定论文编号", "ambiguous")
            if entries:
                item = max(entries, key=lambda entry: (entry["public"], bool(entry["origin"][0])))
            else:
                item["title"] = query

    key = _name(item)
    if not any(item.get(k) for k in ("arxiv", "doi", "title")):
        return _fail(key, _NO_PUBLIC, bibliographic=True)
    matches = []
    for doc in docs.values():
        if item["doi"] and doc["doi"].casefold() != item["doi"].casefold():
            continue
        if item["arxiv"] and doc["files"] and not doc.get("publicFiles"):
            continue  # A local stamp is not evidence of a downloaded edition.
        expected = item if doc["files"] or doc["authors"] else dict(item, authors=[])
        if _matches(expected, doc):
            matches.append(doc)
    if len(matches) > 1:
        return _fail(key, "本项目有多个版本，请指定版本号", "ambiguous")
    if matches and matches[0]["parsed"]:
        return _ready(key, matches[0])
    if matches and not item["arxiv"] and not item["doi"]:
        item.update(arxiv=papers.identifier(matches[0]["arxiv"]) or "", doi=matches[0]["doi"])
        key = _name(item)
    if not (item["arxiv"] or item["doi"] or item.get("public") or item.get("origin", ("",))[0]):
        return _fail(key, _NO_PUBLIC, bibliographic="origin" in item)
    return dict(item, status="queued", key=key, query=query, id=matches[0]["id"] if matches else "")


@lru_cache(maxsize=32)
def _public_digest(number, fmt):
    """Older intake attachments lack publicFiles. Verify them against a pinned public edition."""
    if not re.fullmatch(documents._ARXIV, number, re.ASCII | re.I):
        return ""
    if fmt == "tex":
        text = documents.arxiv_tex(dict(arxiv=number))["content"]
    elif fmt == "pdf":
        with documents._slot():
            raw = documents._arxiv("pdf/" + number)
        text = documents.parse_pdf(raw)["content"]
    else:
        return ""
    return refs._hash(text)


def _locate(item, search):
    if item["arxiv"]:
        return [item["arxiv"]]
    if item["doi"]:
        if item["doi"].lower().startswith("10.48550/arxiv."):
            number = papers.identifier(item["doi"].split(".", 2)[-1])
            if number:
                return [number]
        records = reference_import.recognize({"doi": item["doi"]})
        if len(records) != 1 or not _matches(item, records[0]):
            return []
        item.update(title=records[0]["title"], authors=records[0]["authors"])
    elif not item.get("public"):
        number, fmt, digest = item["origin"]
        if _public_digest(number, fmt) != digest:
            raise RunError("本地稿与 arXiv 版本不一致，请提供所引论文的公开编号或通过 Pilot 确认")

    # Remove a terminal math fragment only for retrieval. Verify the complete
    # title, including formula tokens, and authors on each returned record.
    title = item["title"]
    prefix = re.sub(r"\s+(in|of|for|on|with|and)$", "", title.split("$", 1)[0].strip(), flags=re.I)
    query = prefix if len(prefix.split()) >= 4 else normalize_title(title)
    papers.validate(query)
    results = papers.search(query)["results"]
    numbers = {r["arxiv"] for r in results if _matches(item, r)}
    if not numbers and search:
        for value in (search(query) or [])[:4]:
            if number := papers.identifier(value):
                for record in papers.search(number)["results"]:
                    if _matches(item, record):
                        numbers.add(record["arxiv"])
    return sorted(numbers)


def fetch(journal, request, search=None):
    """Run outside the writer lock. No raw query is sent to a network client."""
    if request["status"] != "queued":
        return request
    key = request["key"]
    item = prepare(journal, request["query"])
    if key != item["key"]:
        return _fail(key, "书目已变更，请重新查阅")
    if item["status"] != "queued":
        return item
    try:
        numbers = _locate(item, search)
        if not numbers:
            return _fail(key, "未找到题名与作者一致的公开原文")
        if len(numbers) > 1:
            return _fail(key, "多个公开版本匹配，请指定 arXiv 编号与版本", "ambiguous")
        number = papers.identifier(numbers[0])
        if not number:
            return _fail(key, _NO_PUBLIC)
        paper = papers.fetch(journal.home, number)
        if not _matches(dict(item, arxiv=number), paper):
            return _fail(key, "原文身份与题录不符")
        if item["doi"]:
            paper["doi"] = item["doi"]
        doc = refs.add_paper(journal.home, journal.path, paper, key=item["id"] or None, resolve_links=False)
        if not _matches({"arxiv": paper["arxiv"]}, doc):
            return _fail(key, "资料卡已变更，请核对论文版本")
        return _ready(key, doc, existing=False)
    except BudgetExhausted:
        raise
    except RunError as exc:
        return _fail(key, str(exc))
    except papers._ERRORS:
        return _fail(key, "公开文献检索暂不可用")
