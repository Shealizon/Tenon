"""Paper search displays, with explicit retrieval from an authorized transcript."""

from hashlib import sha256
import json
import re
import threading

from . import papers, pilot_drafts as drafts
from .commission import validate_documents
from .state import RunError, encode


def remember(groups, result, *, local=False):
    """Keep ranked editions in their own scope. Never turn local cards into web evidence."""
    seen = {
        (group["location"], item.get("arxiv") or item.get("id") or item.get("url"))
        for group in groups
        for item in group["results"]
    }
    location = "project" if local else "arxiv"
    rows = []
    for item in result["results"]:
        identity = (location, item.get("arxiv") or item.get("id") or item.get("url"))
        if identity in seen or not identity[1]:
            continue
        seen.add(identity)
        rows.append(item)
        if len(rows) == papers.SEARCH_LIMIT:
            break
    if rows:
        groups.append(dict(location=location, results=rows))


def context(result):
    """A long abstract must not push later titles or citation numbers out of the tool reply."""
    text = encode(result)
    if len(text) <= 14000:
        return text
    # Preserve complete metadata for display. Trim only the model-facing copy.
    for summary, authors, title in ((480, 2, 350), (160, 1, 350), (0, 1, 180), (0, 0, 100)):
        rows = [
            dict(
                item,
                summary=item.get("summary", "")[:summary],
                authors=[a[:100] for a in item.get("authors", [])[:authors]],
                title=item["title"][:title],
            )
            for item in result.get("results", [])
        ]
        text = encode(dict(result, results=rows))
        if len(text) <= 14000:
            return text
    return encode(
        dict(results=[{k: v for k, v in r.items() if k in ("id", "arxiv", "citation")} for r in rows])
    )


def prepare(home, paper, files, known):
    """Publish a complete TeX/PDF pair atomically with its content and original receipts."""
    from .references import _origin, receipt

    available = paper["files"]
    validate_documents([dict(name=f["name"], content=f["content"]) for f in available])
    downloads = list(files)
    result = dict(paper, files=[])
    previews = []

    def same_version(file, f):
        meta = _origin(home, file.get("origin"), file["content"])
        return (
            meta.get("id") == f["id"]
            and file["content"] == f["content"]
            and meta.get("arxiv", "") == (paper.get("arxiv") or "")
        )

    for f in available:
        name = f["name"]
        prior = next((d for d in downloads if d["name"] == name), None)
        if (prior and not same_version(prior, f)) or (name in known and known[name] != f["content"]):
            stamp = sha256(encode([f["id"], paper.get("arxiv")]).encode()).hexdigest()
            name = stamp[:8] + "-" + name
        file = next((prev for prev in downloads if prev["name"] == name), None)
        if file:
            if not same_version(file, f):
                raise RunError("附件重名，请先选择具体版本")
        else:
            file = dict(name=name, content=f["content"], origin=receipt(home, f, result))
            downloads.append(file)
        info = dict(drafts.reference(file), id=f["id"], format=f["format"], pages=f.get("pages"))
        result["files"].append(info)
        previews.append(dict(name=name, preview=file["content"][: 6000 if not previews else 1600]))
    validate_documents(downloads)
    return result, downloads, previews


def _selection(db, run, thread, at, citation):
    from .pilot import _at, _thread

    row = _thread(db, run, thread)
    if (
        row["review_version"] is not None
        or db.execute("SELECT access FROM preferences WHERE id=1").fetchone()[0] != "confirm"
    ):
        raise RunError("助手处于只读模式")
    if row["pending"] or row["archived"] or row["preset"]:
        raise RunError("请在空闲的普通对话中操作")
    msg = _at(db, row, at, ("pilot",))
    if msg["id"] <= row["handoff"]:
        raise RunError("附件不在当前对话范围内")
    card = json.loads(msg["card"] or "{}")
    sources = card.get("sources") or []
    if type(citation) is not int or not 1 <= citation <= len(sources):
        raise RunError("请选择检索结果中的论文")
    url = sources[citation - 1]["url"]
    for group in card.get("paper_results") or []:
        if group["location"] != "arxiv":
            continue
        for item in group["results"]:
            if item.get("citation") != citation or item.get("url") != url:
                continue
            key = papers.identifier(item.get("arxiv"))
            if key and key == item.get("arxiv") and url == "https://arxiv.org/abs/" + key:
                return msg, card, key
    raise RunError("请选择检索结果中的论文")


def _saved(msg, card):
    return dict(papers=card["papers"], files=json.loads(msg["names"] or "[]"))


_lock = threading.Lock()
_active = set()


def fetch_candidate(home, run, thread, data):
    """Only an explicit click on a pinned source may download. No model, project or library write."""
    from .pilot import _store

    if not thread or set(data) - {"action", "run", "thread", "at", "citation"}:
        raise RunError("请选择检索结果中的论文")
    at, citation = data.get("at"), data.get("citation")
    token = (home, run, thread)
    with _lock:
        if token in _active:
            raise RunError("正在获取全文，请稍后重试")
        _active.add(token)
    try:
        with _store(home) as db:
            msg, card, key = _selection(db, run, thread, at, citation)
            if any(p.get("citation") == citation for p in card.get("papers", [])):
                return _saved(msg, card)
            if len(json.loads(msg["names"] or "[]")) >= 8:
                raise RunError("最多可添加 8 个文件")
            prior = sha256((msg["card"] or "").encode()).digest()
        # Do not hold a conversation transaction over the network. Re-check
        # ownership, profile, permissions and edition before publishing any files.
        download = papers.fetch(home, key)
        version = download.get("arxiv") or ""
        if (
            not download.get("files")
            or key not in (version, re.sub(r"v\d+$", "", version))
            or download.get("url") != "https://arxiv.org/abs/" + version
        ):
            raise RunError("该版本与请求不符，请核对论文编号")
        with _store(home) as db:
            msg, card, selected = _selection(db, run, thread, at, citation)
            if any(p.get("citation") == citation for p in card.get("papers", [])):
                return _saved(msg, card)
            if selected != key or sha256(msg["card"].encode()).digest() != prior:
                raise RunError("消息已更新，请重新选择论文")
            files = json.loads(msg["files"] or "[]")
            result, downloads, _ = prepare(home, download, files, {f["name"]: f["content"] for f in files})
            result["citation"] = citation
            card.setdefault("papers", []).append(result)
            names = [{"name": f["name"]} for f in downloads]
            db.execute(
                "UPDATE messages SET card=?,names=?,files=? WHERE thread=? AND id=?",
                (encode(card), encode(names), encode(downloads), thread, at),
            )
            return dict(papers=card["papers"], files=names)
    finally:
        with _lock:
            _active.discard(token)
