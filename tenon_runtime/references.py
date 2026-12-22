"""Project bibliography. Keep original bytes immutable and index text outside proof inputs."""

from contextlib import closing, contextmanager
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sqlite3
import stat
import tempfile
from uuid import uuid4

from . import documents, papers, reference_index, reference_import
from .source import source_lookup
from .state import RunError, encode, now


def _hash(text):
    return sha256(text.encode()).hexdigest()


def receipt(home, file, paper=None):
    """An opaque local upload receipt binds the original to its exact text."""
    key = uuid4().hex
    meta = {k: file[k] for k in ("id", "format", "pages", "arxiv") if file.get(k)}
    if paper:
        meta.update({k: paper[k] for k in ("title", "authors", "arxiv", "url", "summary") if paper.get(k)})
    meta["digest"] = _hash(file["content"])
    (papers._storage(home) / (key + ".origin")).write_text(encode(meta))
    return key


def parse_upload(home, raw, *, partial=False):
    out = documents.parse_pdf(raw, allow_empty=partial)
    item = papers._save(home, raw, "paper.pdf.txt", out["content"], "", format="pdf")
    out["origin"] = receipt(home, {**item, **out})
    return out


def _origin(home, key, content):
    if not key:
        return {}
    if not isinstance(key, str) or not re.fullmatch(r"[a-f0-9]{32}", key):
        raise RunError("原件凭据无效")
    path = papers._storage(home) / (key + ".origin")
    if (
        path.is_symlink()
        or not path.is_file()
        or path.stat().st_uid != os.getuid()
        or path.stat().st_nlink != 1
    ):
        raise RunError("找不到上传的原件，请重新选择文件")
    info = json.loads(path.read_bytes())
    if content is not None and info.pop("digest") != _hash(content):
        raise RunError("附件内容与原件不匹配")
    return info


def tex_companion(home, data):
    """Keep both originals when the user chooses TeX as the proof input."""
    if set(data) != {"arxiv", "pdf"}:
        return documents.arxiv_tex(data)
    pdf = _origin(home, data["pdf"], None)
    if (
        pdf.get("format") != "pdf"
        or not isinstance(data["arxiv"], str)
        or pdf.get("arxiv") not in (None, data["arxiv"])
    ):
        raise RunError("PDF 与所选论文版本不符")
    tex = documents.arxiv_tex(dict(arxiv=data["arxiv"]))
    token = uuid4().hex
    meta = dict(format="tex", arxiv=data["arxiv"], digest=_hash(tex["content"]), pdf=pdf)
    (papers._storage(home) / (token + ".origin")).write_text(encode(meta))
    return dict(tex, origin=token)


@contextmanager
def _store(folder):
    path = folder / "references.sqlite3"
    for suffix in ("", "-journal", "-wal", "-shm"):
        f = Path(str(path) + suffix)
        # The SQLite rollback journal can disappear at any commit, so inspect
        # its identity once and never follow symlinks.
        try:
            info = f.lstat()
        except FileNotFoundError:
            continue
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_nlink != 1:
            raise RunError("资料索引不可用")
    with closing(sqlite3.connect(path, timeout=12)) as db, db:
        db.row_factory = sqlite3.Row
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("CREATE TABLE IF NOT EXISTS docs (id TEXT PRIMARY KEY, data TEXT, created TEXT)")
        db.execute(
            "CREATE TABLE IF NOT EXISTS files (doc TEXT, digest TEXT, raw TEXT, name TEXT, fmt TEXT, "
            "pages INTEGER, content TEXT, PRIMARY KEY(doc,digest,raw))"
        )
        db.execute(
            "CREATE TABLE IF NOT EXISTS notes (doc TEXT, field TEXT, value TEXT, actor TEXT, stamp TEXT)"
        )
        db.execute("CREATE INDEX IF NOT EXISTS notes_for_doc ON notes(doc)")
        db.execute("CREATE INDEX IF NOT EXISTS files_by_hash ON files(raw,digest)")
        db.execute(
            "CREATE TABLE IF NOT EXISTS cites (doc TEXT, digest TEXT, line INTEGER, goal TEXT, actor TEXT, "
            "PRIMARY KEY(doc,digest,line,goal))"
        )
        db.execute("CREATE TABLE IF NOT EXISTS indexed (version TEXT PRIMARY KEY)")
        db.execute("""CREATE TABLE IF NOT EXISTS analysis (
                     digest TEXT, fmt TEXT, version TEXT, summary TEXT, body TEXT,
                     PRIMARY KEY(digest,fmt))""")
        db.execute(
            "CREATE TABLE IF NOT EXISTS links (doc TEXT,digest TEXT,line INTEGER,data TEXT,PRIMARY KEY(doc,digest,line))"
        )
        db.execute("""CREATE TABLE IF NOT EXISTS batches (
            job TEXT, pos INTEGER, op TEXT, doc TEXT, digest TEXT, payload TEXT, created TEXT,
            state TEXT DEFAULT 'pending', result TEXT, error TEXT DEFAULT '', pid INTEGER,
            PRIMARY KEY(job,pos))""")
        db.execute("CREATE INDEX IF NOT EXISTS active_jobs ON batches(doc,op) WHERE pid IS NOT NULL")
        yield db


def _plain(value, limit=320):
    if not isinstance(value, str) or len(value) > limit or "\0" in value:
        raise RunError("资料字段过长或格式无效")
    return value.strip()


# Keep proof inputs immutable. Only derived indexes change on parser upgrades.
_PARSER = ".".join(map(str, reference_index.VERSIONS.values()))


def _metadata(text, name, info):
    stamp = (
        documents._STAMP.search(re.sub(r"(?m)^%\s*", "", text[:900])) if info.get("format") != "pdf" else None
    )
    number = info.get("arxiv") or (stamp[1] if stamp else "")
    filename = name.lower()
    kind = (
        "论文"
        if number or filename.endswith((".tex", ".pdf.txt"))
        else "书籍"
        if (info.get("pages") or 0) > 200
        else "笔记"
        if filename.endswith((".md", ".txt"))
        else "其他"
    )
    return dict(
        title=info.get("title") or name.removesuffix(".txt").rsplit(".", 1)[0] or name,
        authors=info.get("authors", []),
        arxiv=number,
        year=info.get("year", ""),
        doi=info.get("doi", ""),
        url=info.get("url", ""),
        summary=info.get("summary", ""),
        kind=info.get("kind") or kind,
    )


def _public_index(home, digest, fmt, text):
    # Share only script results for authenticated public editions. No annotations.
    cache = papers._storage(home) / (digest + "." + fmt + "." + _PARSER + ".index")
    try:
        if cache.is_file() and not cache.is_symlink() and cache.stat().st_size < 8 << 20:
            entry = json.loads(cache.read_bytes())
            if entry["digest"] == digest and isinstance(entry.get("body"), dict):
                return entry["body"]
    except (ValueError, KeyError, OSError):
        pass
    body = reference_index.parse(text, fmt)
    try:
        with tempfile.NamedTemporaryFile(dir=cache.parent, delete=False) as tmp:
            try:
                tmp.write(encode(dict(digest=digest, body=body)).encode())
                tmp.close()
                os.replace(tmp.name, cache)
            finally:
                Path(tmp.name).unlink(missing_ok=True)
    except OSError:
        pass
    return body


def _analyse(db, key, digest, fmt, text, *, retry=False, public=None):
    old = db.execute(
        "SELECT version,summary FROM analysis WHERE digest=? AND fmt=?", (digest, fmt)
    ).fetchone()
    if old and old[0] == _PARSER and not (retry and json.loads(old[1]).get("error")):
        return
    try:
        if public:
            body = _public_index(public, digest, fmt, text)
        elif old and old[0] != _PARSER and not json.loads(old[1]).get("error"):
            cached = db.execute(
                "SELECT body FROM analysis WHERE digest=? AND fmt=?", (digest, fmt)
            ).fetchone()
            prev = dict(json.loads(cached[0]), meta=json.loads(old[1])["meta"])
            body = reference_index.parse(text, fmt, previous=prev)
        else:
            body = reference_index.parse(text, fmt)
        meta = body.pop("meta")
        if any(not isinstance(x, dict) for x in body["bibliography"]):
            raise ValueError
        summary = dict(
            math=len(body["math"]), refs=len(body["bibliography"]), truncated=body.get("truncated", False)
        )
    except (ValueError, OverflowError, IndexError, KeyError, RecursionError, RunError, re.error):
        # One malformed document must not make the rest of the shelf unavailable.
        body = dict(sections=[], refs=[], math=[], bibliography=[])
        meta, summary = {}, dict(math=0, refs=0, error=True)
    if old:
        db.execute("DELETE FROM links WHERE digest=?", (digest,))
    db.execute(
        "INSERT OR REPLACE INTO analysis VALUES (?,?,?,?,?)",
        (digest, fmt, _PARSER, encode(dict(summary, meta=meta, size=len(text))), encode(body)),
    )
    # Previous releases stored a single regex index per file in notes.
    db.execute("DELETE FROM notes WHERE doc=? AND field='index' AND actor='script'", (key,))


def _upgrade(db, key=None, *, retry=False):
    # Older workspaces and interrupted upgrades are recovered in place.
    if key and retry:
        data = json.loads(db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()[0])
        if data.pop("deferred", False):
            db.execute("UPDATE docs SET data=? WHERE id=?", (encode(data), key))
    sql = """SELECT f.doc,f.digest,f.fmt,f.content FROM files f
             LEFT JOIN analysis a ON f.digest=a.digest AND f.fmt=a.fmt
             WHERE (? IS NULL OR f.doc=?) AND (a.version IS NULL OR a.version!=? OR ?)"""
    for r in db.execute(sql, (key, key, _PARSER, retry)):
        if not retry and json.loads(
            db.execute("SELECT data FROM docs WHERE id=?", (r[0],)).fetchone()[0]
        ).get("deferred"):
            continue
        _analyse(db, *r, retry=retry)


def seed(journal):
    config = journal.info()["config"]
    with _store(journal.path) as db:
        _seed(journal.home, journal.path, db, config)


def _identity(rows):
    index = {}
    for row in rows:
        for field, value in _keys(row):
            index.setdefault((field, value), set()).add(row["id"])
    return index


def _keys(item):
    arxiv = item.get("arxiv") or ""
    if arxiv:
        yield "arxiv", arxiv.lower()
        if re.search(r"v\d+$", arxiv):
            yield "arxiv", re.sub(r"v\d+$", "", arxiv.lower())
    if item.get("doi"):
        yield "doi", item["doi"].casefold()
    if item.get("url") and not arxiv:
        yield "url", item["url"]
    name = reference_index.normalize_title(item.get("title") or "")
    if len(name) >= 15:
        yield "title", name


def _match(index, item, *, by_title=True):
    # Never fall back from an explicitly requested revision to a different one.
    for field, value in _keys(item):
        if field == "title" and not by_title:
            continue
        ids = index.get((field, value), set())
        if len(ids) == 1:
            return next(iter(ids))
        if ids or field in ("arxiv", "doi"):
            break
    return ""


def _import_target(index, docs, item):
    key = _match(index, item, by_title=False)
    number = item.get("arxiv", "")
    if key and number and docs[key]["files"] and not docs[key].get("publicFiles"):
        # A stamp or manual note does not authenticate an uploaded file.
        # Check the actual bytes after fetching the requested edition.
        return ""
    if not key and re.search(r"v\d+$", number):
        # A placeholder saved before resolving the current arXiv revision.
        base = re.sub(r"v\d+$", "", number)
        for candidate in index.get(("arxiv", base.lower()), ()):
            doc = docs[candidate]
            if not doc["files"] and doc["arxiv"] == base:
                return candidate
    return key


def _link(doc, items, index):
    for block in doc["index"].values():
        for entry in block["bibliography"]:
            other = _match(index, entry)
            if other and other != doc["id"]:
                entry["doc"] = other
                if not items[other]["parsed"]:
                    entry["metadataOnly"] = True
                for k in ("arxiv", "doi", "url"):
                    if not entry.get(k) and items[other].get(k):
                        entry[k] = items[other][k]
            if not entry.get("url"):
                entry["url"] = (
                    "https://arxiv.org/abs/" + entry["arxiv"]
                    if entry.get("arxiv")
                    else "https://doi.org/" + entry["doi"]
                    if entry.get("doi")
                    else ""
                )
        # A matched local record or source URL is not proof of full-text availability.
        block["linkedCount"] = sum(bool(e.get("doc") or e.get("url")) for e in block["bibliography"])
    doc["linkedCount"] = next((b["linkedCount"] for b in doc["index"].values() if b["bibliography"]), 0)


def _add(db, home, file, source, *, info=None, fields=None, key=None, auto=True, public=False):
    name, text = _plain(file["name"], 255), file["content"]
    if not isinstance(text, str) or len(text.encode()) > documents._TEXT_LIMIT or "\0" in text:
        raise RunError("请上传不超过 10 MiB 的文本")
    if info is None:
        info = _origin(home, file.get("origin"), text)
    digest = _hash(text)
    raw = info.get("id") or digest
    if not text.strip() and not info.get("id"):
        raise RunError("资料不能为空")
    fmt = info.get("format") or name.rsplit(".", 1)[-1].lower()
    meta = _metadata(text, name, info)
    number = meta["arxiv"]
    # Only a server-verified edition may merge separate files by arXiv ID.
    identity = "arxiv:" + number if number and info.get("url") else raw
    found = db.execute("SELECT doc FROM files WHERE raw=? AND digest=?", (raw, digest)).fetchone()
    if key and number:
        row = db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()
        existing = json.loads(row[0]).get("arxiv", "") if row else ""
        if (
            existing
            and number != existing
            and not (re.sub(r"v\d+$", "", number) == existing or re.sub(r"v\d+$", "", existing) == number)
        ):
            raise RunError("arXiv 编号或版本不同，请单独添加")
    key = key or (found[0] if found else _hash(identity)[:20])
    if found and found[0] != key:
        raise RunError("该原件已收录在另一份资料中")
    meta.update(source=source)
    if not auto:
        meta["deferred"] = True
    db.execute("INSERT OR IGNORE INTO docs VALUES (?,?,?)", (key, encode(meta), now()))
    db.execute(
        "INSERT OR IGNORE INTO files VALUES (?,?,?,?,?,?,?)",
        (key, digest, raw, name, fmt, info.get("pages"), text),
    )
    if source == "intake" or public:
        data = json.loads(db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()[0])
        if source == "intake":
            data["pinned"] = True
        if public:
            data["publicFiles"] = sorted(set(data.get("publicFiles", [])) | {digest})
        db.execute("UPDATE docs SET data=? WHERE id=?", (encode(data), key))
    if auto:
        _analyse(db, key, digest, fmt, text, public=home if public else None)
    if fields:
        _annotate(db, key, fields, "user")
    if info.get("pdf"):
        pdf = info["pdf"]
        if not db.execute("SELECT 1 FROM files WHERE raw=?", (pdf["id"],)).fetchone():
            raw, _mime, _name = papers.read(home, pdf["id"])
            companion = documents.parse_pdf(raw, allow_empty=True)
            if _hash(companion["content"]) != pdf["digest"]:
                raise RunError("PDF 文字层已变化，原文未替换")
            _add(
                db,
                home,
                dict(name=name.rsplit(".", 1)[0] + ".pdf.txt", content=companion["content"]),
                source,
                key=key,
                info=pdf,
                auto=auto,
            )
    return key


def _annotate(db, key, fields, actor):
    if (
        not isinstance(fields, dict)
        or not fields
        or fields.keys()
        - {
            "title",
            "authors",
            "summary",
            "kind",
            "bibliography",
            "note",
            "text",
            "year",
            "arxiv",
            "url",
            "doi",
        }
    ):
        raise RunError("不支持的资料字段")
    for field, value in fields.items():
        value = _plain(
            value, documents._TEXT_LIMIT if field == "text" else 350 if field in ("title", "kind") else 10000
        )
        if not value or field == "kind" and value not in ("书籍", "笔记", "论文", "其他"):
            raise RunError("资料字段无效")
        if field in ("year", "arxiv", "url", "doi"):
            value = reference_import.clean({"text": "field", field: value})[field]
        if field == "text":
            if actor != "user":
                raise RunError("智能体补充内容请使用注释")
            _add(db, None, dict(name="补充文本.txt", content=value), "user", info={}, key=key)
            continue  # The immutable version already holds the full text.
        if field == "authors":
            value = [n.strip() for n in value.split(",") if n.strip()]
        db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, field, encode(value), actor, now()))


def _seed(home, folder, db, config):
    # Original inputs are never rewritten. Historical file_ranges retain their line numbers.
    names = config.get("files") or []
    identity = [names, config.get("revision"), config.get("document"), config.get("origins")]
    if config.get("reference_files"):
        identity.append(config["reference_files"])
    version = _hash(encode(identity))
    if db.execute("SELECT 1 FROM indexed WHERE version=?", (version,)).fetchone():
        return
    root = folder.resolve() / "input"
    uploads = [root / ".uploads" / name for name in names if Path(name).name == name]
    if not uploads and config.get("input") == "paper":
        uploads = [root / "paper.tex"]
    for path in uploads:
        if not path.is_file() or path.resolve() != path:
            continue
        stat = path.stat()
        if stat.st_uid != os.getuid() or stat.st_nlink != 1 or stat.st_size > documents._TEXT_LIMIT:
            continue
        text = path.read_bytes().decode()
        origin = config.get("origins", {}).get(path.name)
        item = dict(name=path.name, content=text)
        try:
            info = _origin(home, origin, text)
        except RunError:
            info = {}
        _add(db, home, item, "intake", info=info)
    for scan in config.get("reference_files", []):
        _add(db, home, dict(scan, content=""), "intake")
    db.execute("INSERT OR IGNORE INTO indexed VALUES (?)", (version,))


def _card(db, key, detail=False):
    row = db.execute("SELECT data,created FROM docs WHERE id=?", (key,)).fetchone()
    if not row:
        raise RunError("未找到项目资料")
    doc = json.loads(row["data"])
    doc.pop("existing", None)
    cols = ",a.body" if detail else ""
    rows = db.execute(
        f"""SELECT f.name,f.fmt,f.pages,f.digest,f.raw,f.raw!=f.digest AS original,
                          CASE WHEN a.summary IS NULL THEN length(f.content) END AS size,
                          a.summary{cols} FROM files f LEFT JOIN analysis a ON
                          f.digest=a.digest AND f.fmt=a.fmt AND a.version=?
                          WHERE doc=? ORDER BY f.digest!=? DESC,f.fmt='tex' DESC,f.rowid""",
        (_PARSER, key, _hash("")),
    )
    files, by_digest, indexes = [], {}, {}
    for rowfile in rows:
        f = dict(rowfile)
        if f["fmt"] != "pdf" or not f["original"]:
            f.pop("raw")
        summary = json.loads(f.pop("summary") or "{}")
        f["size"] = summary.get("size", f["size"])
        if f["size"] is None:
            f["size"] = db.execute(
                "SELECT length(content) FROM files WHERE doc=? AND digest=?", (key, f["digest"])
            ).fetchone()[0]
        by_digest[f["digest"]] = summary
        f["status"] = (
            "pending"
            if not summary
            else "failed"
            if summary.get("error") or not f["size"]
            else "partial"
            if summary.get("truncated")
            else "ready"
        )
        if detail:
            indexes[f["digest"]] = json.loads(f.pop("body") or "{}") or dict(
                sections=[], refs=[], math=[], bibliography=[]
            )
        files.append(f)
    cites = [dict(x) for x in db.execute("SELECT * FROM cites WHERE doc=?", (key,))]
    doc.update(id=key, created=row["created"], files=files, citations=cites)
    if detail:
        doc.update(index=indexes, annotations=[])
    # Trust verified source metadata over in-document guesses. Preserve manual edits.
    inferred = {}
    summaries = by_digest.values()
    for summary in reversed(summaries):
        inferred.update({k: v for k, v in summary.get("meta", {}).items() if v})
    default_title = bool(
        files and doc["title"] in {f["name"].removesuffix(".txt").rsplit(".", 1)[0] for f in files}
    )
    fallback = (
        default_title
        or doc["title"].lower().startswith("arxiv-")
        or doc.get("text", "")[:180] == doc["title"]
    )
    for k in ("title", "authors", "year", "doi", "summary", "arxiv"):
        if inferred.get(k) and (not doc.get(k) or (fallback and k in ("title", "authors"))):
            doc[k] = inferred[k]
    if inferred.get("title"):
        fallback = False
    user = set()
    for entry in db.execute(
        "SELECT * FROM notes WHERE doc=? AND field NOT IN ('text','index') ORDER BY rowid", (key,)
    ):
        field, value = entry["field"], json.loads(entry["value"])
        if field == "extraction":
            digest = value["digest"]
            if digest in by_digest:
                for part, count in (("math", "math"), ("bibliography", "refs")):
                    extra = value.get(part, [])
                    if by_digest[digest]:
                        by_digest[digest][count] += len(extra)
                    if detail:
                        indexes[digest][part].extend(extra)
            continue
        manual = entry["actor"] == "user"
        suggested = (
            entry["actor"] == "Pilot"
            and field not in user
            and (not doc.get(field) or field == "title" and fallback)
        )
        if (manual or suggested) and field != "note":
            doc[field] = value
            if field == "title":
                fallback = False
            if manual:
                user.add(field)
        if detail:
            doc["annotations"].append(
                dict(field=field, value=value, actor=entry["actor"], time=entry["stamp"])
            )
    if detail:
        for line in db.execute("SELECT digest,line,data FROM links WHERE doc=?", (key,)):
            for entry in indexes.get(line[0], {}).get("bibliography", []):
                if entry["line"] == line[1]:
                    entry.update(json.loads(line[2]))
                    break
    if doc.get("publicFiles"):
        from .reference_jobs import resolving

        doc["resolving"] = resolving(db, key)
    doc["parsed"] = any(x["size"] for x in files)
    doc.setdefault("year", "")
    doc.setdefault("doi", "")
    if doc.get("arxiv") and not doc.get("url"):
        doc["url"] = "https://arxiv.org/abs/" + doc["arxiv"]
    # Parallel TeX and PDF versions must not inflate document totals.
    doc["mathCount"] = next((item["math"] for item in summaries if item.get("math")), 0)
    doc["refCount"] = next((item["refs"] for item in summaries if item.get("refs")), 0)
    paper = doc["kind"] in ("论文", "书籍")
    pending = any(not x for x in summaries)
    partial = any(x.get("truncated") or x.get("error") for x in summaries)
    modules = dict(
        text="ready" if doc["parsed"] else "failed" if files else "pending",
        meta="partial" if paper and (fallback or not doc["authors"]) else "ready",
        math="ready" if doc["mathCount"] else "partial" if paper else "na",
        bibliography="ready" if doc["refCount"] else "partial" if paper else "na",
    )
    if pending or partial:
        modules.update(
            math="pending" if pending else "partial", bibliography="pending" if pending else "partial"
        )
    doc["modules"] = modules
    doc["status"] = (
        "pending"
        if pending
        else "failed"
        if files and (not doc["parsed"] or all(x.get("error") for x in summaries))
        else "partial"
        if any(v in ("partial", "pending") for v in modules.values())
        else "ready"
    )
    return doc


def _catalog(db):
    return {
        key: _card(db, key) for (key,) in db.execute("SELECT id FROM docs ORDER BY created DESC,rowid DESC")
    }


def _detail(db, key, items=None):
    doc = _card(db, key, True)
    items = items if items is not None else _catalog(db)
    _link(doc, items, _identity(items.values()))
    return doc


def add_paper(home, folder, paper, source="arxiv", fields=None, *, key=None, record=None, resolve_links=True):
    """Accept only a server-side fetch or a paper from a saved Pilot response."""
    for item in paper["files"]:
        papers.read(home, item["id"], item["name"])
    with _store(folder) as db:
        # A local PDF may already be cited. Add its verified TeX companion to
        # that same record even though the fetch returns the TeX first.
        db.execute("BEGIN IMMEDIATE")
        if not key:
            docs = _catalog(db)
            key = _import_target(_identity(docs.values()), docs, paper)
            if key and docs[key]["files"]:
                key = None
        if key:
            card = _card(db, key)
            if card["files"]:
                return card
            prior = json.loads(db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()[0])
        else:
            prior = record or {}
        # An ordinary PDF download only knows its filename. Preserve the
        # citation, but take versioned identity from the actual fetched paper.
        paper = dict(paper)
        for k in ("title", "authors", "year", "doi"):
            if prior.get(k) and (not paper.get("arxiv") or not paper.get(k)):
                paper[k] = prior[k]
        placeholder = key
        for item in paper["files"]:
            row = db.execute(
                "SELECT doc, data FROM files JOIN docs ON doc=id WHERE raw=? AND digest=?",
                (item["id"], _hash(item["content"])),
            ).fetchone()
            if row:
                key = row["doc"]
                if placeholder and key != placeholder:
                    # Keep the existing original and its line citations. Only
                    # an empty record can be consolidated into that card.
                    db.execute("UPDATE notes SET doc=? WHERE doc=?", (key, placeholder))
                    db.execute("DELETE FROM docs WHERE id=?", (placeholder,))
                meta = json.loads(row["data"])
                if paper.get("arxiv") and not meta.get("url"):
                    meta.update(
                        {k: paper[k] for k in ("arxiv", "url", "authors", "title", "summary") if paper.get(k)}
                    )
                    meta["kind"] = "论文"
                    db.execute("UPDATE docs SET data=? WHERE id=?", (encode(meta), key))
                break
        if key and key == placeholder:
            meta = _metadata("", paper["title"], paper)
            db.execute("UPDATE docs SET data=? WHERE id=?", (encode(dict(meta, source=source)), key))
        public = bool(paper.get("arxiv") and paper.get("url") == "https://arxiv.org/abs/" + paper["arxiv"])
        for item in paper["files"]:
            key = _add(
                db,
                home,
                item,
                source,
                info={**item, **paper},
                key=key,
                public=public and item.get("format") in ("tex", "pdf"),
            )
        if fields:
            _annotate(db, key, fields, "user")
        doc = _detail(db, key)
    if resolve_links and public and doc["refCount"] > doc["linkedCount"]:
        from .reference_enrich import schedule

        doc["resolving"] = schedule(home, folder, key)
    doc.pop("index")
    doc.pop("linkedCount")
    doc.pop("annotations")
    return doc


def _attachment(home, run, data):
    from . import pilot

    with pilot._store(home) as db:
        row = pilot._thread(db, run, data["thread"])
        msg = pilot._at(db, row, data["at"], ("user", "pilot"))
        files = json.loads(msg["files"] or "[]")
        card = json.loads(msg["card"] or "{}") or {}
    by_name = {f["name"]: f for f in files}
    selected = by_name.get(data["name"])
    if not selected:
        raise RunError("请选择对话中已有的资料")
    # A single Pilot answer can contain several papers. Use the saved card's
    # content keys, including for older answers predating upload receipts.
    if msg["role"] == "pilot":
        for paper in card.get("papers", []):
            if not any(ref["name"] == selected["name"] for ref in paper["files"]):
                continue
            group = []
            for ref in paper["files"]:
                file = by_name.get(ref["name"])
                if not file or pilot.drafts.reference(file)["key"] != ref["key"]:
                    raise RunError("对话中的论文附件与原件不匹配")
                group.append(dict(ref, content=file["content"]))
            return dict(paper, files=group), None
    return None, selected


def _library(db):
    docs = {
        key: _card(db, key, True)
        for (key,) in db.execute("SELECT id FROM docs ORDER BY created DESC,rowid DESC")
    }
    index = _identity(docs.values())
    for doc in docs.values():
        _link(doc, docs, index)
    return docs


def _target(query):
    text = query.casefold().strip()
    for a, b in (
        ("定理", "theorem"),
        ("引理", "lemma"),
        ("命题", "proposition"),
        ("推论", "corollary"),
        ("定义", "definition"),
    ):
        text = text.replace(a, b)
    return re.sub(r"\s+", "", text)


def _math_hits(doc, query):
    target = _target(query)
    for digest, block in doc["index"].items():
        matches = []
        for item in block["math"]:
            name = item["kind"] + " " + item["number"]
            if (
                not target
                or target in (_target(name), _target(item["label"]), item["number"].lower())
                or (len(target) >= 3 and target in _target(item["title"]))
            ):
                matches.append(
                    dict(
                        item,
                        digest=digest,
                        snippet=" ".join(filter(None, (name, item["title"], item["label"])))[:220],
                    )
                )
        if matches:
            return matches
    return []


def _find(db, query, ref=""):
    if not query.strip():
        return [doc for key, doc in _catalog(db).items() if not ref or ref == key]
    docs = _library(db)
    # A bibliography key is only a shorthand when it has a unique target in this library.
    prefix, _, rest = query.strip().partition(" ")
    aliases = {
        e["doc"]
        for d in docs.values()
        for b in d["index"].values()
        for e in b["bibliography"]
        if e.get("doc") and e["key"].casefold() == prefix.strip("[]").casefold() and prefix
    }
    if not ref and len(aliases) == 1 and re.search(r"[a-zA-Z]", prefix):
        ref = next(iter(aliases))
        query = rest
    words = query.casefold().split()
    found = []
    for key, doc in docs.items():
        if ref and ref != key:
            continue
        title = " ".join(
            [
                doc["title"],
                doc["arxiv"],
                doc.get("doi", ""),
                *doc["authors"],
                *[f["name"] for f in doc["files"]],
            ]
        ).casefold()
        if words and not all(w in title for w in words):
            hits = _math_hits(doc, query)
            hit = hits[0] if hits else None
            if len(hits) > 1:
                doc["matches"] = hits[:8]
            if not hit:
                for f in db.execute("SELECT digest,content FROM files WHERE doc=?", (key,)):
                    for n, text in enumerate(f["content"].splitlines(), 1):
                        folded = text.casefold()
                        if all(w in title or w in folded for w in words):
                            start = max(0, max(folded.find(w) for w in words) - 52)
                            hit = dict(line=n, digest=f["digest"], snippet=text[start : start + 170])
                            break
                    if hit:
                        break
            if not hit:
                continue
            doc["hit"] = hit
        for k in ("index", "linkedCount", "annotations"):
            doc.pop(k)
        found.append(doc)
    return found


def _record(db, item):
    # An explicitly saved bibliographic record is not a full text.
    key = _hash(
        "record:" + str(item["arxiv"] or item["doi"] or item["url"] or item["text"] or item["title"])
    )[:20]
    row = dict(
        item,
        source="user",
        kind="论文",
        summary="",
        title=item["title"] or item["text"][:180] or item["arxiv"] or item["doi"] or item["url"],
    )
    db.execute("INSERT OR IGNORE INTO docs VALUES (?,?,?)", (key, encode(row), now()))
    return _card(db, key)


def _entries(home, folder, op, data):
    if op == "identify":
        items = reference_import.identify(data.get("text"))
    else:
        items = [reference_import.clean(data.get("item"))]
    with _store(folder) as db:
        docs = _catalog(db)
        index = _identity(docs.values())
        for item in items:
            item["existing"] = _import_target(index, docs, item)
        if op == "identify":
            return {"items": items}
        item = items[0]
        if item["existing"] and docs[item["existing"]]["parsed"]:
            return {"items": items} if op == "recognize" else docs[item["existing"]]
        if op == "import" and data.get("metadataOnly") is True:
            return docs.get(item["existing"]) or _record(db, item)
    if op == "recognize":
        hits = reference_import.recognize(item)
        for hit in hits:
            hit["existing"] = _import_target(index, docs, hit)
            if hit["existing"] and not docs[hit["existing"]]["parsed"]:
                hit["existing"] = ""
        return {"items": hits}
    locator = item["arxiv"] or item["url"]
    if not locator:
        raise RunError("缺少原文链接，可先保存题录")
    paper = papers.fetch(home, locator)
    return add_paper(home, folder, paper, key=item["existing"] or None, record=item)


def _protected(doc):
    if doc.get("pinned") or doc["source"] == "intake":
        return "委托原稿"
    return "已引用" if doc["citations"] else ""


def _remove(db, doc):
    key = doc["id"]
    if _protected(doc):
        raise RunError("委托原稿或已关联命题的资料不能移除")
    for table in ("links", "notes", "files"):
        db.execute("DELETE FROM " + table + " WHERE doc=?", (key,))
    db.execute("DELETE FROM docs WHERE id=?", (key,))
    db.execute("""DELETE FROM analysis WHERE NOT EXISTS (SELECT 1 FROM files f
                  WHERE f.digest=analysis.digest AND f.fmt=analysis.fmt)""")
    return {"removed": True}


def _lookup(db, data, actor, *, task=None):
    op = data["action"]
    key = data.get("id", "")
    if op in ("remove", "annotate", "cite", "unlink") and not db.in_transaction:
        db.execute("BEGIN IMMEDIATE")
    _upgrade(db, key or None)
    if op in ("search", "list"):
        results = _find(db, _plain(data.get("query", ""), 200), key)
        if actor != "user":
            return {
                "items": [
                    {
                        k: v
                        for k, v in row.items()
                        if k
                        in (
                            "id",
                            "title",
                            "arxiv",
                            "hit",
                            "matches",
                            "parsed",
                            "mathCount",
                            "refCount",
                            "status",
                        )
                    }
                    for row in results[:60]
                ],
                "total": len(results),
            }
        return {"items": results}
    if op in ("detail", "index"):
        doc = _detail(db, key)
        if op == "detail":
            return doc
        query = _plain(data.get("query", ""), 200)
        offset = data.get("start", 0)
        if type(offset) is not int or offset < 0:
            raise RunError("索引位置无效")
        if data.get("scope") == "bibliography":
            entries = [
                dict(entry, digest=d)
                for d, b in doc["index"].items()
                for entry in b["bibliography"]
                if query.casefold() in entry["text"].casefold()
            ]
        else:
            entries = _math_hits(doc, query)
            if not entries:
                # Proof steps belong to their indexed statement. Return the
                # enclosing entry and its proof span, never a made-up step.
                step = re.fullmatch(
                    r"(.+?\d)\s*[,，:：·]?\s*(?:step\s+\d+|第\s*[一二三四五六七八九十\d]+\s*步)", query, re.I
                )
                if step:
                    entries = _math_hits(doc, step[1])
        return dict(id=key, total=len(entries), items=entries[offset : offset + 20], modules=doc["modules"])
    doc = _card(db, key)
    if op == "remove" and actor == "user":
        return _remove(db, doc)
    if op == "annotate":
        fields = data.get("fields") if "fields" in data else {data.get("field"): data.get("value")}
        _annotate(db, key, fields, actor)
        return {"id": key, "updated": True}
    if not doc["files"]:
        raise RunError("仅有题录，请先补充原件")
    version = data.get("digest") or doc["files"][0]["digest"]
    raw = _plain(data["raw"], 64) if "raw" in data else None
    file = db.execute(
        "SELECT * FROM files WHERE doc=? AND digest=? AND (? IS NULL OR raw=?)", (key, version, raw, raw)
    ).fetchone()
    if not file:
        raise RunError("资料版本不存在")
    if op == "read":
        if not file["content"]:
            raise RunError("暂无可检索的文本，请先补充解析")
        args = {
            k: v
            for k, v in data.items()
            if k in ("start", "end", "label", "section", "include", "cursor", "query", "limit")
            and v not in ("", None, 0)
        }
        if data.get("page"):
            page = data["page"]
            offset = file["content"].find(f"【PDF 第 {page} 页】")
            if offset < 0:
                raise RunError("此版本没有对应页，请选择 PDF")
            args["start"] = file["content"].count("\n", 0, offset) + 1
        if args.get("start") and not args.get("query") and not args.get("end"):
            args["end"] = min(len(file["content"].splitlines()), args["start"] + 119)
        result = source_lookup(
            None,
            "source.search" if args.get("query") else "reference.read",
            args,
            text=file["content"],
            source=file["name"],
        )
        if actor == "user" and data.get("pdf") and file["fmt"] == "pdf":
            if result["version"] != version:
                raise RunError("PDF 文本版本已变化")
            # Use the importer's line numbering, including blank pages.
            markers = [
                (i, int(m[1]))
                for i, s in enumerate(file["content"].splitlines(), 1)
                if (m := re.fullmatch(r"【PDF 第 ([0-9]{1,4}) 页】", s))
            ]
            if len(markers) == file["pages"] and all(page == n for n, (_, page) in enumerate(markers, 1)):
                result["pageLines"] = [i for i, _ in markers]
        if actor != "user":
            # Notes are suggestions with provenance. Do not splice them into
            # the source excerpt or change its line numbering and hash.
            notes = db.execute(
                """SELECT actor,field,value FROM notes
                WHERE doc=? AND field IN ('note','summary','bibliography')
                ORDER BY rowid DESC LIMIT 4""",
                (key,),
            )
            result["notes"] = [
                dict(actor=n["actor"], field=n["field"], value=json.loads(n["value"])[:500]) for n in notes
            ]
            result["versions"] = [dict(format=f["fmt"], digest=f["digest"]) for f in doc["files"]]
        return dict(result, id=key, digest=version)
    if op in ("cite", "unlink"):
        line = data.get("line", 1)
        goal = task or data.get("goal")
        if not goal or type(line) is not int or not 1 <= line <= len(file["content"].splitlines()):
            raise RunError("请选择有效的命题和资料位置")
        if op == "cite":
            db.execute("INSERT OR IGNORE INTO cites VALUES(?,?,?,?,?)", (key, version, line, goal, actor))
        elif actor == "user":
            db.execute(
                "DELETE FROM cites WHERE doc=? AND digest=? AND line=? AND goal=?", (key, version, line, goal)
            )
        return dict(id=key, line=line, digest=version, goal=goal)
    raise RunError("资料操作无效")


def lookup(journal, op, actor, *, task=None):
    # Registered program names can coincide with local annotation provenance.
    if actor in ("user", "script", "Pilot"):
        actor = "agent:" + actor
    config = journal.info()["config"]
    with _store(journal.path) as db:
        _seed(journal.home, journal.path, db, config)
        return _lookup(db, op, actor, task=task)


def dispatch(home, data, *, byte_range=None, language=None):
    from .pilot import _project
    from .state import home_path

    home = home_path(home)
    run = data.get("run")
    if data.get("action") in ("batch", "batch_status", "batch_retry", "stage"):
        from .reference_jobs import dispatch as batch

        return batch(home, data, language)
    if run == "@library":
        from .reference_library import _area, dispatch as library

        folder = _area(home)
        result = library(home, data, byte_range=byte_range, language=language)
    else:
        if not run:
            raise RunError("请先选择项目")
        folder, row, config = _project(home, run)
        if data["action"] == "copy":
            from .reference_library import copy_to

            return copy_to(home, data, folder, row, config)
        result = _dispatch(home, data, folder, row, config, run, byte_range=byte_range)
    if data["action"] in ("list", "search", "detail"):
        from .reference_jobs import progress

        return progress(folder, result)
    return result


def _dispatch(home, data, folder, row, config, run, *, byte_range=None):
    op = data["action"]
    if op in ("identify", "recognize", "import", "deep", "parse"):
        with _store(folder) as db:
            if run and row["state"] not in ("preparing", "setup_failed"):
                _seed(home, folder, db, config)
            if op in ("parse", "deep"):
                _card(db, data["id"])
                _upgrade(db, data["id"], retry=True)
                doc = _detail(db, data["id"])
        if op in ("parse", "deep"):
            from .reference_enrich import enrich

            return enrich(home, folder, run, config, doc, deep=op == "deep")
        return _entries(home, folder, op, data)
    if op == "resolve":
        number = papers.identifier(data["key"])
        if not number:
            raise RunError("请输入 arXiv 编号或链接")
        return add_paper(home, folder, papers.fetch(home, number))
    if op == "attach":
        paper, file = _attachment(home, run, data)
        if paper:
            return add_paper(home, folder, paper, "pilot", data.get("fields"))
    if op == "cite":
        from .monitor_data import snapshot

        if data.get("goal") not in snapshot(home, run)["goals"]:
            raise RunError("未知命题")
    with _store(folder) as db:
        if run and row["state"] not in ("preparing", "setup_failed"):
            _seed(home, folder, db, config)
        if op in ("upload", "attach"):
            if op == "upload":
                file = data["file"]
                if (
                    not isinstance(file, dict)
                    or not isinstance(file.get("name"), str)
                    or "content" not in file
                ):
                    raise RunError("附件需要文件名和文本内容")
                name = file["name"]
                if (
                    not name
                    or name.strip() != name
                    or not name.isprintable()
                    or name.startswith(".")
                    or any(c in name for c in "/\\:")
                    or len(name.encode()) > 255
                ):
                    raise RunError("请使用不含路径的有效文件名")
                if not file.get("origin") and Path(name).suffix.casefold() not in (
                    ".md",
                    ".tex",
                    ".lean",
                    ".txt",
                ):
                    raise RunError("请选择 PDF、TeX 或文本文件")
            target = data.get("id") if op == "upload" else None
            if target:
                _card(db, target)
            key = _add(
                db,
                home,
                file,
                "pilot" if op == "attach" else "user",
                fields=data.get("fields"),
                key=target or None,
                auto=data.get("auto") is not False,
            )
            return _detail(db, key)
        if op == "original":
            # Multiple originals (e.g. scans) can have the same extracted text.
            # Bind every segment to a specific original and skip fetching the text.
            raw = _plain(data["raw"], 64) if "raw" in data else None
            if byte_range is not None and not raw:
                raise RunError("请指定 PDF 原件版本")
            f = db.execute(
                """SELECT name,fmt,digest,raw,CASE WHEN raw=digest THEN content END AS content
                            FROM files WHERE doc=? AND digest=? AND (? IS NULL OR raw=?)""",
                (data["id"], data["digest"], raw, raw),
            ).fetchone()
            if not f:
                raise RunError("未找到原文")
            if byte_range is not None and (f["fmt"] != "pdf" or f["raw"] == f["digest"]):
                raise RunError("请选择 PDF 原件")
            if f["raw"] != f["digest"]:
                return papers.read(home, f["raw"], f["name"], byte_range=byte_range)
            return f["content"].encode(), "text/plain", "source." + ("tex" if f["fmt"] == "tex" else "txt")
        return _lookup(db, data, "user")


def pilot_catalog(folder):
    """Small, local-only index. A cited title in a paper is not a document in the library."""
    if not (folder / "references.sqlite3").is_file():
        return []
    with _store(folder) as db:
        _upgrade(db)
        return [
            {k: r[k] for k in ("id", "title", "arxiv", "authors", "kind", "parsed", "status", "mathCount")}
            for r in _catalog(db).values()
        ]


def private_material(home, run):
    """Include late uploads and user notes in Pilot's local web-query check."""
    from .pilot import _project

    folder, _, _ = _project(home, run)
    if (folder / "references.sqlite3").is_file():
        with _store(folder) as db:
            for row in db.execute("""SELECT content FROM files
                                     UNION ALL SELECT value FROM notes WHERE field != 'index'
                                     UNION ALL SELECT data FROM docs"""):
                yield row[0]
