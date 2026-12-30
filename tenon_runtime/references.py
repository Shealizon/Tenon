"""Project bibliography. Keep original bytes immutable and index text outside proof inputs."""

from bisect import bisect_right
from collections import Counter
from contextlib import closing, contextmanager
from functools import partial
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3
from uuid import uuid4

from tenon.portable import owned, private, write_private
from . import documents, papers, reference_index, reference_import
from .source import formula_tokens, location_query, pdf_pattern, source_hits, source_lookup, tex_identifier
from .state import RunError, check_database, encode, now


def _hash(text):
    return sha256(text.encode()).hexdigest()


def receipt(home, file, paper=None):
    """An opaque local upload receipt binds the original to its exact text."""
    key = uuid4().hex
    meta = {k: file[k] for k in ("id", "format", "pages", "arxiv") if file.get(k)}
    if "pdf_meta" in file:
        meta["pdf_meta"] = file["pdf_meta"]
    if paper:
        meta.update({k: paper[k] for k in ("title", "authors", "arxiv", "url", "summary") if paper.get(k)})
    meta["digest"] = _hash(file["content"])
    write_private(papers._storage(home) / (key + ".origin"), encode(meta).encode())
    return key


def parse_upload(home, raw, *, partial=False):
    out = documents.parse_pdf(raw, allow_empty=partial)
    item = papers._save(home, raw, "paper.pdf.txt", out["content"], "", format="pdf")
    out["origin"] = receipt(home, {**item, **out})
    out["rawDigest"] = item["id"]
    out.pop("pdf_meta", None)
    return out


def _origin(home, key, content):
    if not key:
        return {}
    if not isinstance(key, str) or not re.fullmatch(r"[a-f0-9]{32}", key):
        raise RunError("原件凭据无效")
    path = papers._storage(home) / (key + ".origin")
    if path.is_symlink() or not path.is_file() or not owned(path) or path.stat().st_nlink != 1:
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
    write_private(papers._storage(home) / (token + ".origin"), encode(meta).encode())
    return dict(tex, origin=token)


_CITES = """CREATE TABLE IF NOT EXISTS cites (
    doc TEXT, digest TEXT, line INTEGER, goal TEXT, actor TEXT, end INTEGER,
    PRIMARY KEY(doc,digest,line,goal,end))"""


@contextmanager
def _store(folder):
    path = folder / "references.sqlite3"
    check_database(path, "资料索引不可用")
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
        db.execute(_CITES)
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


def check_copy(path):
    """Check the fresh backup without opening _store, which creates missing tables."""
    error = "项目资料库校验未通过，无法创建副本"
    if not check_database(path, error, create=False) or not private(path):
        raise RunError(error)
    # Positional inserts require column order. Older shelves may have point
    # citations only and lack derived indexes or the batch queue.
    schema = {
        "docs": ("id data created", "id"),
        "files": ("doc digest raw name fmt pages content", "doc digest raw"),
        "notes": ("doc field value actor stamp", ""),
        "cites": ("doc digest line goal actor end", "doc digest line goal end"),
        "indexed": ("version", "version"),
        "analysis": ("digest fmt version summary body", "digest fmt"),
        "links": ("doc digest line data", "doc digest line"),
        "batches": ("job pos op doc digest payload created state result error pid", "job pos"),
        "batch_launch": ("job token pid", "job"),
        "saved_notes": ("edition field value actor stamp", ""),
    }
    try:
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            db.execute("BEGIN")
            if db.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise RunError(error)
            tables = set()
            for name, kind, page in db.execute("SELECT name,type,rootpage FROM sqlite_master"):
                if kind in ("trigger", "view") or (kind == "table" and not page):
                    raise RunError(error)
                if kind == "table":
                    tables.add(name)
            if not {"docs", "files", "notes", "cites"} <= tables:
                raise RunError(error)
            for table, (fields, key) in schema.items():
                if table not in tables:
                    continue
                info = db.execute(f"PRAGMA table_xinfo({table})").fetchall()
                columns = [item[1] for item in info]
                primary = [item[1] for item in sorted(info, key=lambda c: c[5]) if item[5]]
                if table == "cites" and "end" not in columns:
                    fields, key = fields.removesuffix(" end"), key.removesuffix(" end")
                if columns != fields.split() or primary != key.split() or any(item[6] for item in info):
                    raise RunError(error)
                # quick_check does not decode text or verify the content digest.
                for row in db.execute(f"SELECT rowid, * FROM {table} NOT INDEXED"):
                    if table == "docs":
                        doc = json.loads(row[2])
                        if not all(isinstance(doc.get(k), str) for k in ("title", "kind")):
                            raise RunError(error)
                    if table == "files" and _hash(row[-1]) != row[2]:
                        raise RunError(error)
                    if table == "links" and not isinstance(json.loads(row[-1]), dict):
                        raise RunError(error)
                    if table == "analysis" and row[3] == _PARSER:
                        if any(not isinstance(json.loads(field or "{}"), dict) for field in row[-2:]):
                            raise RunError(error)
            # Match the annotation values actually decoded by _card.
            for (value,) in db.execute(
                "SELECT value FROM notes WHERE field NOT IN ('text','index') AND doc IN (SELECT id FROM docs)"
            ):
                json.loads(value)
    except (sqlite3.Error, TypeError, ValueError, AttributeError, RecursionError):
        raise RunError(error) from None


def _plain(value, limit=320):
    if not isinstance(value, str) or len(value) > limit or "\0" in value:
        raise RunError("资料字段过长或格式无效")
    return value.strip()


# Keep proof inputs immutable. Only derived indexes change on parser upgrades.
_PARSER = ".".join(map(str, reference_index.VERSIONS.values()))
# Shelf listings can retain cached counts across math-index upgrades. A detail
# request still requires the current parser before exposing any line ranges.
_SUMMARY = "{meta}.%.{bibliography}".format(**reference_index.VERSIONS)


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
        write_private(cache, encode(dict(digest=digest, body=body)).encode())
    except OSError:
        pass
    return body


def _analyse(db, key, digest, fmt, text, *, retry=False, public=None):
    old = db.execute(
        "SELECT version,summary FROM analysis WHERE digest=? AND fmt=?", (digest, fmt)
    ).fetchone()
    if old and old[0] == _PARSER and not (retry and json.loads(old[1]).get("error")):
        return
    prev = {}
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
        if external := body.get("external"):
            summary["missing"] = len(external["keys"])
    except (ValueError, OverflowError, IndexError, KeyError, RecursionError, RunError, re.error):
        # One malformed document must not make the rest of the shelf unavailable.
        body = dict(sections=[], refs=[], math=[], bibliography=[])
        meta, summary = {}, dict(math=0, refs=0, error=True)
    if old and prev.get("bibliography") != body["bibliography"]:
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
    sql = """SELECT f.doc,f.digest,f.fmt,f.content,a.version FROM files f
             LEFT JOIN analysis a ON f.digest=a.digest AND f.fmt=a.fmt
             WHERE (? IS NULL OR f.doc=?) AND (a.version IS NULL OR a.version!=? OR ?)"""
    for r in db.execute(sql, (key, key, _PARSER, retry)):
        # Keep deferred originals untouched, but upgrade supplements already indexed.
        if (
            not retry
            and r[4] is None
            and json.loads(db.execute("SELECT data FROM docs WHERE id=?", (r[0],)).fetchone()[0]).get(
                "deferred"
            )
        ):
            continue
        _analyse(db, *r[:4], retry=retry)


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


def _manual_lines(text):
    # Each confirmed match is keyed by its exact trimmed line.
    return "\n".join(dict.fromkeys(line.strip() for line in text.splitlines() if line.strip()))


def _bib_entries(name, sources, external):
    """A key filter can narrow, never extend, the TeX citations."""
    allowed = set()
    for source in sources:
        keys = source.get("keys", [])
        if (
            not isinstance(keys, list)
            or len(keys) > 200
            or any(not isinstance(k, str) or len(k) > 200 for k in keys)
        ):
            raise RunError("请核对书目引用键")
        allowed.update(keys if "keys" in source else external["keys"])
    entries, seen = {}, set()
    for item in reference_import.identify(sources[0].get("text")):
        cite = item.get("key")
        if cite not in external["keys"] or cite not in allowed:
            continue
        if cite in seen:
            raise RunError(f"引用键重复，请核对 {cite}")
        seen.add(cite)
        labels = [", ".join(item["authors"]), item["title"], item["year"], item["doi"] or item["arxiv"]]
        if not any(labels):
            continue
        entries[cite] = dict(
            item,
            text=f"[{cite}] " + ". ".join(filter(None, labels)),
            line=external["keys"][cite],
            actor="user",
            bibfile=name,
        )
    if not entries:
        raise RunError("未找到与本文引用键匹配的条目")
    return entries


def _review_text(entry, other=None):
    # The citation label omits URLs and sometimes arXiv ids. Surface a changed
    # locator in the comparison without changing what the match key addresses.
    if not entry:
        return ""
    text = entry["text"]
    for field in ("arxiv", "url"):
        value = entry.get(field)
        if value and value != (other or {}).get(field) and value not in text:
            text += "\n" + value
    return text


def _review_bibfile(db, doc, digest, name, source, *, preview):
    block = doc["index"][digest]
    external = block["external"]
    entries = _bib_entries(name, [source], external)
    prior = {e.get("key"): e for e in block["bibliography"]}
    counts = Counter(e.get("key") for e in block["bibliography"])
    bindings = {id(e): doc.get("_matches", {}).get(k) for e, k in _citation_keys(doc)}
    # Bind the revision to the file and current records, independent of which keys are selected.
    state = [(e, bindings.get(id(e))) for e in block["bibliography"] if e.get("key") in external["keys"]]
    changes, keys, added, updates = [], [], [], []
    restore = set(source.get("restore_keys", []))
    for cite in external["keys"]:
        if cite not in entries:
            continue
        old, new = prior.get(cite), entries[cite]
        target = bindings.get(id(old))
        reason = ""
        if old:
            if counts[cite] != 1 or id(old) not in bindings:
                reason = "ambiguous"
            elif old.get("bibfile") != name:
                reason = "source"
            elif old.get("edited"):
                reason = "manual"
        if old != new:
            changes.append(
                dict(
                    key=cite,
                    before=_review_text(old, new),
                    after=_review_text(new, old),
                    linked=bool(target),
                    edited=bool(reason),
                    reason=reason,
                    restorable=reason == "manual",
                )
            )
        if reason == "manual" and cite in restore:
            restore.remove(cite)
        elif reason:
            continue
        keys.append(cite)
        if not old:
            added.append(new)
        elif old != new:
            updates.append((digest, old, new))
    revision = _hash(encode([doc["id"], digest, name, _hash(source["text"]), state]))
    result = dict(id=doc["id"], keys=keys, added=len(added), updated=len(updates))
    if preview:
        return dict(result, revision=revision, changes=changes)
    if source["revision"] != revision or restore:
        raise RunError("参考文献已更新，请重新核对")
    if not keys:
        raise RunError("没有可关联的书目条目")
    if added:
        value = encode(dict(digest=digest, bibliography=added))
        db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (doc["id"], "extraction", value, "user", now()))
    _save_review(db, doc, updates)
    return result


def _bibfiles(db, key, digest, sources, *, manual=False, preview=False):
    """Bind cited entries only to this original. Never store user data in the shared parser cache."""
    doc = _card(db, key, detail=True)
    block = doc["index"].get(digest, {})
    external = block.get("external")
    if not external and not manual:
        return []
    originals = [f for f in doc["files"] if f["digest"] == digest]
    if not external or len(originals) != 1 or (not manual and originals[0]["fmt"] != "tex"):
        raise RunError("请选择有外置书目的 TeX 原件")
    if not isinstance(sources, list) or len(sources) > 64:
        raise RunError("每份 TeX 最多附带 64 份书目")
    declared = Counter(Path(f).name for f in external["files"])
    groups, size = {}, 0
    for source in sources:
        if not isinstance(source, dict) or not isinstance(source.get("text"), str):
            raise RunError("书目需要文件名和文本内容")
        try:
            size += len(source["text"].encode())
        except UnicodeError as exc:
            raise RunError("请提供 UTF-8 编码的书目") from exc
        if size > 8 << 20:
            raise RunError("每份 TeX 附带的书目合计不能超过 8 MiB")
        name = _plain(source.get("name"), 255)
        if name in declared or manual:
            groups.setdefault(name, []).append(source)

    # Resolve collisions before writing, so upload order cannot choose between conflicting records.
    results, candidates = {}, {}
    for name, group in groups.items():
        result = results[name] = dict(name=name, digest=digest, added=0, keys=[])
        if declared[name] != 1:
            result["error"] = "请选择与 TeX 声明对应的唯一 .bib 文件"
        elif any(source["text"] != group[0]["text"] for source in group):
            result.update(error="同名书目内容不同，请选择要关联的文件", conflict=True)
        else:
            try:
                if manual and (preview or "revision" in group[0]):
                    return [_review_bibfile(db, doc, digest, name, group[0], preview=preview)]
                candidates[name] = _bib_entries(name, group, external)
            except RunError as exc:
                result["error"] = str(exc)
            except (ValueError, OverflowError, RecursionError, re.error):
                result["error"] = "书目解析失败，请核对内容"

    counts = Counter(cite for entries in candidates.values() for cite in entries)
    prior = {e.get("key"): e for e in block["bibliography"]}
    extra = {}
    for name, entries in candidates.items():
        for cite, entry in entries.items():
            if cite in prior and prior[cite] != entry:
                results[name].update(error=f"引用键 {cite} 已有不同内容，请核对书目", conflict=True)
                break
            if cite not in prior and counts[cite] > 1:
                results[name]["error"] = f"引用键重复，请核对 {cite}"
                break
        else:
            new = entries.keys() - prior.keys()
            extra.update((k, entries[k]) for k in new)
            results[name].update(keys=[k for k in external["keys"] if k in entries], added=len(new))
    if extra:
        value = dict(digest=digest, bibliography=[extra[k] for k in external["keys"] if k in extra])
        db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, "extraction", encode(value), "user", now()))
    for result in results.values():
        if result.get("conflict"):
            result["cited_keys"] = list(external["keys"])
    return list(results.values())


def _bibfile(db, key, data):
    # Restoring a corrected citation requires a reviewed, explicit subset.
    if "restore_keys" in data:
        restore = data["restore_keys"]
        if (
            data["action"] != "bibfile"
            or "revision" not in data
            or "keys" not in data
            or not isinstance(restore, list)
            or len(restore) > 200
            or any(not isinstance(k, str) for k in restore)
        ):
            raise RunError("参考文献已更新，请重新核对")
    (result,) = _bibfiles(
        db, key, _plain(data.get("digest"), 64), [data], manual=True, preview=data["action"] == "bibpreview"
    )
    if "error" in result:
        raise RunError(result["error"])
    if "id" in result:
        return result
    return dict(id=key, added=result["added"], keys=result["keys"])


def _citation_key(digest, raw, entry):
    return "ref:" + _hash(encode([digest, raw, entry.get("key"), entry["text"]]))


def _citation_keys(doc):
    """Bind extracted citations to an exact original and entry, never to a row number."""
    files = {}
    for f in doc["files"]:
        files.setdefault(f["digest"], []).append(f.get("raw"))
    for digest, block in doc["index"].items():
        if len(files.get(digest, [])) != 1:
            continue
        entries = block["bibliography"]
        keys = [_citation_key(digest, files[digest][0], entry) for entry in entries]
        counts = Counter(keys)
        for entry, key in zip(entries, keys):
            if counts[key] == 1:
                yield entry, key


def _manual_links(doc, items, index):
    # Manual references belong to this document, independently of its files.
    # Never send them to background resolvers or follow links into another project.
    chosen = doc.get("_matches", {})
    if doc.get("bibliography"):
        entries = doc["manualReferences"] = []
        for line in doc["bibliography"].splitlines():
            if not (text := line.strip()):
                continue
            entry = reference_index.citation("", 0, text)
            if not entry["title"]:
                entry["title"] = text[:350]
            other = chosen.get(_hash(text))
            if other and other in items and other != doc["id"]:
                entry.update(doc=other, metadataOnly=not items[other]["parsed"])
            elif (candidate := _match(index, entry)) and candidate != doc["id"]:
                entry["candidate"] = candidate
            entries.append(entry)


def _link(doc, items, index, *, detail=False):
    chosen = doc.pop("_matches", {})
    if detail or chosen:
        for entry, key in _citation_keys(doc):
            entry["match_key"] = key
    for block in doc["index"].values():
        for entry in block["bibliography"]:
            # Explicit unlinks also suppress unique automatic matches.
            key = entry.get("match_key")
            other = chosen[key] if key in chosen else _match(index, entry)
            if other and other in items and other != doc["id"]:
                entry["doc"] = other
                if not items[other]["parsed"]:
                    entry["metadataOnly"] = True
                if key not in chosen:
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


def _stored_original(db, raw, digest, number, verified):
    # Two verified arXiv versions can share an unchanged companion file.
    # Prefer an exact edition. A stand-alone upload is still eligible for
    # matching, but may not silently replace another version's identity.
    fallback = None
    for row in db.execute(
        "SELECT doc,data FROM files JOIN docs ON doc=id WHERE raw=? AND digest=?", (raw, digest)
    ):
        edition = json.loads(row["data"]).get("arxiv")
        if not number or edition == number:
            return row
        if verified and edition and re.search(r"v\d+$", edition) and re.search(r"v\d+$", number):
            if re.sub(r"v\d+$", "", edition) == re.sub(r"v\d+$", "", number):
                continue
        if not fallback or not edition:
            fallback = row
    return fallback


def _add(db, home, file, source, *, info=None, fields=None, key=None, auto=True, public=False, outcome=None):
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
    if fmt == "pdf" and "pdf_meta" in info:
        # Distinct originals may have exactly the same transcript, including scans.
        # Never put PDF Info in the text-digest analysis or public index cache.
        meta["pdf_meta"] = info["pdf_meta"]
    number = meta["arxiv"]
    # Only a server-verified edition may merge separate files by arXiv ID.
    identity = "arxiv:" + number if number and info.get("url") else raw
    found = _stored_original(
        db, raw, digest, number, info.get("url") == "https://arxiv.org/abs/" + (number or "")
    )
    if (key or found) and number:
        row = db.execute("SELECT data FROM docs WHERE id=?", (key or found[0],)).fetchone()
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
    created = db.execute("INSERT OR IGNORE INTO docs VALUES (?,?,?)", (key, encode(meta), now()))
    attached = db.execute(
        "INSERT OR IGNORE INTO files VALUES (?,?,?,?,?,?,?)",
        (key, digest, raw, name, fmt, info.get("pages"), text),
    )
    if outcome is not None:
        outcome.update(existing=not created.rowcount, newFile=bool(attached.rowcount))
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


def _save_review(db, doc, changes):
    """Append corrections to the original's existing extraction log, never to parser output."""
    by_file = {}
    matches = doc.get("_matches", {})
    for digest, old, new in changes:
        by_file.setdefault(digest, []).append(dict(before=old["text"], entry=new))
        raw = next(f.get("raw") for f in doc["files"] if f["digest"] == digest)
        previous = _citation_key(digest, raw, old)
        token = _citation_key(digest, raw, new)
        # Keep explicit matches and unlinks, even on a return to a previous spelling.
        if previous != token and (previous in matches or token in matches):
            value = dict(entry="", match_key=token, target=matches.get(previous, ""))
            db.execute(
                "INSERT INTO notes VALUES (?,?,?,?,?)", (doc["id"], "match", encode(value), "user", now())
            )
    for digest, corrections in by_file.items():
        value = dict(digest=digest, corrections=corrections)
        db.execute(
            "INSERT INTO notes VALUES (?,?,?,?,?)", (doc["id"], "extraction", encode(value), "user", now())
        )


def _review_lines(db, doc, edits, request):
    """Only new, explicitly keyed lines can become corrections. Legacy supplements stay independent."""
    lines = edits["bibliography"].splitlines()
    old = doc.get("bibliography", "").splitlines()
    matches = doc.get("_matches", {})
    removed = [s for s in old if s not in lines and matches.get(_hash(s))]
    if request is not None:
        originals = {}
        for digest, block in doc["index"].items():
            for entry in block["bibliography"]:
                if entry.get("key"):
                    originals.setdefault(entry["key"], []).append((digest, entry))
        new = {s: m[1] for s in lines if s not in old and (m := re.match(r"^\[([^\[\]\s]+)\]\s*\S", s))}
        counts = Counter(new.values())
        bindings = {id(e): (k, matches.get(k)) for e, k in _citation_keys(doc)}
        review, options, ignored, state = [], {}, set(), []
        for line, cite in new.items():
            sources = originals.get(cite, [])
            if not sources:
                continue
            if any(e["text"] == line for _, e in sources):
                ignored.add(line)
                continue
            digest, entry = sources[0]
            token, target = bindings.get(id(entry), ("", None))
            editable = len(sources) == counts[cite] == 1 and bool(token)
            if editable:
                options[token] = (digest, entry, line)
            # Restoring the source can change protection without changing the line or match key.
            state.append([token, target, len(sources), entry])
            review.append(
                dict(
                    key=cite,
                    before=_review_text(entry),
                    after=line,
                    linked=bool(target),
                    editable=editable,
                    token=token or _hash(line),
                )
            )
        for line in removed:
            token = _hash(line)
            state.append([token, matches[token]])
            review.append(dict(key="", before=line, after="", linked=True, editable=False, token=token))
        revision = _hash(encode([doc["id"], old, lines, review, state]))
        if review and "revision" not in request:
            return dict(id=doc["id"], updated=False, review=review, revision=revision)
        selected = request.get("corrections", [])
        if (
            request.get("revision", revision) != revision
            or not isinstance(selected, list)
            or any(not isinstance(t, str) or t not in options for t in selected)
        ):
            raise RunError("参考文献已更新，请重新核对")
        changes = []
        for token in dict.fromkeys(selected):
            digest, entry, line = options[token]
            text = line.partition("]")[2].strip()
            corrected = reference_index.citation(entry["key"], entry["line"], text)
            corrected.update(text=line, title=corrected["title"] or text[:350], actor="user", edited=True)
            if entry.get("bibfile"):
                corrected["bibfile"] = entry["bibfile"]
            changes.append((digest, entry, corrected))
            ignored.add(line)
        _save_review(db, doc, changes)
        lines = [s for s in lines if s not in ignored]
        edits["bibliography"] = "\n".join(lines)
        if lines == old:
            del edits["bibliography"]
    for line in removed:
        value = encode(dict(entry=line, target=""))
        db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (doc["id"], "match", value, "user", now()))
    return None


def _annotate(db, key, fields, actor, *, doc=None, expected=None, review=None):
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
    edits = {}
    for field, value in fields.items():
        value = _plain(
            value, documents._TEXT_LIMIT if field == "text" else 350 if field in ("title", "kind") else 10000
        )
        if (not value and not (field == "bibliography" and actor == "user")) or (
            field == "kind" and value not in ("书籍", "笔记", "论文", "其他")
        ):
            raise RunError("资料字段无效")
        if field in ("year", "arxiv", "url", "doi"):
            value = reference_import.clean({"text": "field", field: value})[field]
        if field == "text" and actor != "user":
            raise RunError("智能体补充内容请使用注释")
        if field == "bibliography":
            value = _manual_lines(value)
        if field == "authors":
            value = [n.strip() for n in re.split(r"[,，、;；]", value) if n.strip()]
        edits[field] = value
    if expected is not None:
        # Compare only edited metadata under _lookup's write lock. A conflict must
        # not append a note or a text version that a retry would duplicate.
        if not isinstance(expected, dict) or expected.keys() != edits.keys() - {"note", "text"}:
            raise RunError("资料字段无效")
        conflicts = {}
        for field, before in expected.items():
            current = doc.get(field, "")
            # Equal supplementary text does not imply that another editor
            # applied the same correction to the indexed citation.
            if current == edits[field] and not (field == "bibliography" and review and "revision" in review):
                del edits[field]
            elif current != before:
                conflicts[field] = current
        if conflicts:
            return dict(id=key, updated=False, conflict=True, current=conflicts)
    writes = db.total_changes
    if "bibliography" in edits and actor == "user" and doc is not None:
        if result := _review_lines(db, doc, edits, review):
            return result
    for field, value in edits.items():
        if field == "text":
            _add(db, None, dict(name="补充文本.txt", content=value), "user", info={}, key=key)
        else:
            db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, field, encode(value), actor, now()))
    return dict(id=key, updated=db.total_changes != writes)


def intake_version(config):
    """Only changes to the original project inputs require re-indexing."""
    names = config.get("files") or []
    identity = [names, config.get("revision"), config.get("document"), config.get("origins")]
    if config.get("reference_files"):
        identity.append(config["reference_files"])
    return _hash(encode(identity))


def library_version(folder, config):
    """Refresh open shelves on local edits and batch results without opening the database."""
    from .monitor_library import _stamp

    stamp = _stamp(folder / "references.sqlite3", limit=None)
    if stamp or config.get("files") or config.get("reference_files"):
        return _hash(encode([intake_version(config), stamp]))


def _seed(home, folder, db, config):
    # Original inputs are never rewritten. Historical file_ranges retain their line numbers.
    names = config.get("files") or []
    version = intake_version(config)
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
        if not owned(path, stat) or stat.st_nlink != 1 or stat.st_size > documents._TEXT_LIMIT:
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


def _intake_roles(home, folder, config, docs, *, source=""):
    """Label only the current edition. Historical and global cards keep their provenance."""
    from .commission import paper_name, validate_documents
    from .monitor_library import _document_hash, _stamp

    names = config.get("files") or []
    if not names:
        # Migrated single-file submissions retain the original name separately.
        # Keep the stored name (and therefore attachment identity) immutable.
        if config.get("input") != "paper" or config.get("file_ranges"):
            return
        name = paper_name(source, config)
        if name == "paper.tex":
            return
        try:
            validate_documents([dict(name=name, content="x")])
            path = folder / "input/paper.tex"
            digest = _document_hash(path, _stamp(path, documents._TEXT_LIMIT))
        except (RunError, OSError, ValueError):
            return
        document = config.get("document") or {}
        if not digest or not isinstance(document, dict) or document.get("sha256", digest) != digest:
            return
        matches = [
            f
            for doc in docs
            if doc.get("pinned") or doc["source"] == "intake"
            for f in doc["files"]
            if f["name"] == "paper.tex" and f["digest"] == digest and not f["original"]
        ]
        if len(matches) == 1:
            matches[0].update(role="main", sourceName=name)
        return
    candidates = {}
    for doc in docs:
        for f in doc["files"]:
            if f["name"] in names:
                candidates.setdefault(f["name"], []).append(f)
    for name, files in candidates.items():
        if not name or Path(name).name != name:
            continue
        path = folder / "input" / ".uploads" / name
        try:
            digest = _document_hash(path, _stamp(path, documents._TEXT_LIMIT))
            original = _origin(home, (config.get("origins") or {}).get(name), None).get("id")
        except (RunError, OSError, ValueError):
            continue
        for f in files:
            if f["digest"] == digest and f.get("raw") == original:
                f["role"] = "main" if name == names[0] else "attachment"


def _pdf_properties(home, db, key, *, retry=False):
    """Backfill an older upload on first open, never by scanning the entire shelf."""
    row = db.execute(
        """SELECT d.data,f.raw FROM docs d JOIN files f ON d.id=f.doc
           WHERE d.id=? AND f.fmt='pdf' AND f.raw!=f.digest ORDER BY f.rowid LIMIT 1""",
        (key,),
    ).fetchone()
    if not row:
        return
    doc = json.loads(row["data"])
    if "pdf_meta" in doc and (doc["pdf_meta"] or not retry):
        return
    try:
        with documents._slot():
            raw, _, _ = papers.read(home, row["raw"])
            doc["pdf_meta"] = documents.pdf_metadata(raw)
    except (RunError, OSError):
        return  # Keep existing entries usable even if the original is offline.
    db.execute("UPDATE docs SET data=? WHERE id=? AND data=?", (encode(doc), key, row["data"]))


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
                          CASE WHEN f.name='补充文本.txt' THEN substr(f.content,1,180) END AS head,
                          a.summary{cols} FROM files f LEFT JOIN analysis a ON
                          f.digest=a.digest AND f.fmt=a.fmt AND a.version LIKE ?
                          WHERE doc=? ORDER BY f.digest!=? DESC,f.fmt='tex' DESC,f.rowid""",
        (_PARSER if detail else _SUMMARY, key, _hash("")),
    )
    files, by_digest, indexes = [], {}, {}
    supplements = 0
    for rowfile in rows:
        f = dict(rowfile)
        head = f.pop("head")
        if head is not None:
            supplements += 1
            title = head.partition("\n")[0].strip().lstrip("# ").strip()
            title = re.sub(r"^补记[一二三四五六七八九十0-9]*\s*[·:：]\s*", "", title)
            f["label"] = f"补记 {supplements}"
            if title and len(title) <= 80 and "\n" in head:
                f["caption"] = title
        elif f["fmt"] == "pdf" and f["original"] and f["name"].lower().endswith(".pdf.txt"):
            f["label"] = f["name"][:-4]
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
    # Keep source names immutable. Disambiguate equally named editions in UI and exports.
    names = Counter(f.get("label", f["name"]) for f in files)
    for i, f in enumerate(files, 1):
        name = f.get("label", f["name"])
        if names[name] > 1:
            f["label"] = f"{name} ({i})"
    cites = [dict(x) for x in db.execute("SELECT * FROM cites WHERE doc=?", (key,))]
    doc.update(id=key, created=row["created"], files=files, citations=cites, bibliographyReview=True)
    if detail:
        doc.update(index=indexes, annotations=[])
    # Trust verified source metadata over in-document guesses. Preserve manual edits.
    inferred = {}
    summaries = by_digest.values()
    for summary in reversed(summaries):
        inferred.update({k: v for k, v in summary.get("meta", {}).items() if v})
    inferred.update(doc.pop("pdf_meta", {}))
    default_title = bool(
        files and doc["title"] in {f["name"].removesuffix(".txt").rsplit(".", 1)[0] for f in files}
    )
    fallback = (
        default_title
        or doc["title"].lower().startswith("arxiv-")
        or doc.get("text", "")[:180] == doc["title"]
    )
    for k in ("title", "authors", "year", "doi", "summary", "arxiv"):
        if inferred.get(k) and (not doc.get(k) or (fallback and k == "title")):
            doc[k] = inferred[k]
    if inferred.get("title"):
        fallback = False
    user = set()
    for entry in db.execute(
        "SELECT * FROM notes WHERE doc=? AND field NOT IN ('text','index') ORDER BY rowid", (key,)
    ):
        field, value = entry["field"], json.loads(entry["value"])
        if field == "match":
            if detail:
                identity = value.get("match_key") or _hash(value["entry"])
                doc.setdefault("_matches", {})[identity] = value["target"]
            continue
        if field == "extraction":
            digest = value["digest"]
            if digest in by_digest:
                for part, count in (("math", "math"), ("bibliography", "refs")):
                    extra = value.get(part, [])
                    if by_digest[digest]:
                        by_digest[digest][count] += len(extra)
                    if detail:
                        indexes[digest][part].extend(extra)
                if detail and value.get("corrections"):
                    entries = indexes[digest]["bibliography"]
                    replacements = {
                        (item["entry"]["key"], item["before"]): item["entry"] for item in value["corrections"]
                    }
                    for i, current in enumerate(entries):
                        revised = replacements.get((current.get("key"), current["text"]))
                        if revised:
                            entries[i] = revised
                            action = "restore" if current.get("edited") else "replacement"
                            doc["annotations"].append(
                                dict(
                                    field="correction" if revised.get("edited") else action,
                                    key=revised["key"],
                                    before=_review_text(current, revised),
                                    value=_review_text(revised, current),
                                    actor=entry["actor"],
                                    time=entry["stamp"],
                                )
                            )
                if by_digest[digest].get("missing"):
                    by_digest[digest]["missing"] -= sum(
                        bool(e.get("bibfile")) for e in value.get("bibliography", [])
                    )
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
        for block in indexes.values():
            if external := block.get("external"):
                linked = {e["key"] for e in block["bibliography"] if e.get("bibfile")}
                external["missing"] = [k for k in external["keys"] if k not in linked]
                block["bibliography"].sort(key=lambda e: e["line"])
        for line in db.execute("SELECT digest,line,data FROM links WHERE doc=?", (key,)):
            for entry in indexes.get(line[0], {}).get("bibliography", []):
                if entry["line"] == line[1] and not entry.get("bibfile") and not entry.get("edited"):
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
    # Parallel versions represent one original. Each appended note is a distinct index.
    added = {f["digest"] for f in files if f["name"] == "补充文本.txt"}
    for field, metric in (("mathCount", "math"), ("refCount", "refs")):
        main = next((s[metric] for d, s in by_digest.items() if d not in added and s.get(metric)), 0)
        doc[field] = main + sum(by_digest[d].get(metric, 0) for d in added)
    if doc.get("bibliography"):
        doc["bibliography"] = _manual_lines(doc["bibliography"])
        doc["refCount"] += len(doc["bibliography"].splitlines())
    paper = doc["kind"] in ("论文", "书籍")
    pending = bool(files) and not any(summaries)
    partial = any(not x or x.get("truncated") or x.get("error") for x in summaries)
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
    elif any(s.get("missing") for s in summaries):
        modules["bibliography"] = "partial"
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


def _detail(db, key, items=None, *, labels=False):
    doc = _card(db, key, True)
    items = items if items is not None else _catalog(db)
    index = _identity(items.values())
    _manual_links(doc, items, index)
    _link(doc, items, index, detail=True)
    if labels:
        # Send one small label per linked document, never one detail request per citation.
        linked = {e.get("doc") for block in doc["index"].values() for e in block["bibliography"]}
        linked.update(e.get("doc") for e in doc.get("manualReferences", []))
        doc["matchedSources"] = [
            dict(
                id=target,
                title=items[target]["title"],
                files=[
                    {k: f[k] for k in ("fmt", "name", "sourceName", "pages") if k in f}
                    for f in items[target]["files"]
                ],
            )
            for target in sorted(k for k in linked if k in items)
        ]
    return doc


def _citation_body(entry):
    """Ignore only the leading citation key and typesetting spaces. Keep all locators."""
    text = entry["text"].strip()
    label = reference_index._BIB.match(text) or reference_index._NUM.match(text)
    if label and entry.get("key") and entry["key"] in label.groups():
        text = text[label.end() :]
    # Do not join separate words or numbers such as edition and page.
    return re.sub(r"(?<![a-zA-Z0-9]) | (?![a-zA-Z0-9])", "", " ".join(text.split()))


def _peer_suggestion(db, items, source, token):
    """A reader hint only. Never use a sibling's match to create a link or raise linkedCount."""
    if source not in items:
        return
    doc = _card(db, source, True)
    if token in doc.get("_matches", {}):  # Includes an explicit unlink.
        return
    row = next((e for e, k in _citation_keys(doc) if k == token), None)
    if not row or (any(_keys(row)) and _match(_identity(items.values()), row)):
        return
    digest = next(d for d, b in doc["index"].items() if any(e is row for e in b["bibliography"]))
    fmt = next(f["fmt"] for f in doc["files"] if f["digest"] == digest)
    other = {"tex": "pdf", "pdf": "tex"}.get(fmt)
    body = _citation_body(row)
    if not other or len(body) < 15:
        return
    if sum(_citation_body(e) == body for e in doc["index"][digest]["bibliography"]) != 1:
        return

    # First narrow the existing project catalog. At most one companion needs a full index.
    def same_paper(card):
        if card["id"] == source:
            return True
        return (
            doc["authors"]
            and doc["title"]
            and doc["title"] == card["title"]
            and doc["authors"] == card["authors"]
            and all(doc.get(k) == card.get(k) for k in ("year", "doi", "arxiv"))
        )

    peers = [
        (key, f["digest"])
        for key, card in items.items()
        if same_paper(card)
        for f in card["files"]
        if f["fmt"] == other
    ]
    if len(peers) != 1:
        return
    key, version = peers[0]
    peer = doc if key == source else _card(db, key, True)
    if not same_paper(peer) or version not in peer["index"]:
        return
    matches = [e for e in peer["index"][version]["bibliography"] if _citation_body(e) == body]
    if len(matches) != 1 or any(row.get(k, "") != matches[0].get(k, "") for k in ("doi", "arxiv", "url")):
        return
    target = next((peer.get("_matches", {}).get(k) for e, k in _citation_keys(peer) if e is matches[0]), "")
    if target in items and target not in (source, key):
        return dict(id=target, fmt=other)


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
            number = paper.get("arxiv") or ""
            row = _stored_original(
                db,
                item["id"],
                _hash(item["content"]),
                number,
                paper.get("url") == "https://arxiv.org/abs/" + number,
            )
            if row:
                key = row["doc"]
                if placeholder and key != placeholder:
                    # Keep the existing original and its line citations. Only
                    # an empty record can be consolidated into that card.
                    db.execute("UPDATE notes SET doc=? WHERE doc=?", (key, placeholder))
                    db.execute("DELETE FROM docs WHERE id=?", (placeholder,))
                meta = json.loads(row["data"])
                if paper.get("arxiv") and meta.get("arxiv") and paper["arxiv"] != meta["arxiv"]:
                    base = re.sub(r"v\d+$", "", paper["arxiv"])
                    if base != meta["arxiv"] and re.sub(r"v\d+$", "", meta["arxiv"]) != paper["arxiv"]:
                        raise RunError("arXiv 编号或版本不同，请单独添加")
                if number and (not meta.get("url") or meta.get("arxiv") == re.sub(r"v\d+$", "", number)):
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
        if msg["id"] <= row["handoff"]:
            raise RunError("附件不在当前对话范围内")
        files = json.loads(msg["files"] or "[]")
        card = json.loads(msg["card"] or "{}") or {}
    return _message_attachment(msg["role"], files, card, data)


def _message_attachment(role, files, card, data):
    from .pilot_drafts import matches, reference

    by_name = {f["name"]: f for f in files}
    selected = by_name.get(data["name"])
    if not selected or (("key" in data or "edition" in data) and not matches(data, reference(selected))):
        raise RunError("请选择对话中已有的资料")
    # A single Pilot answer can contain several papers. Use the saved card's
    # content keys, including for older answers predating upload receipts.
    if role == "pilot":
        for paper in card.get("papers", []):
            if not any(ref["name"] == selected["name"] for ref in paper["files"]):
                continue
            group = []
            for ref in paper["files"]:
                file = by_name.get(ref["name"])
                if not file or not matches(ref, reference(file)):
                    raise RunError("对话中的论文附件与原件不匹配")
                group.append(dict(ref, content=file["content"]))
            return dict(paper, files=group), None
    return None, selected


def _attached(home, run, data):
    """Look up only files belonging to visible messages of this conversation."""
    from . import pilot

    items = data.get("items")
    if not isinstance(items, list) or len(items) > 32:
        raise RunError("请选择当前对话中的资料")
    groups = {}
    for i, item in enumerate(items):
        if (
            not isinstance(item, dict)
            or type(item.get("at")) is not int
            or not isinstance(item.get("name"), str)
        ):
            raise RunError("请选择有效的附件")
        groups.setdefault(item["at"], []).append((i, item))
    result = [[] for _ in items]
    with pilot._store(home) as db:
        row = pilot._thread(db, run, data["thread"])
        for at, group in groups.items():
            msg = pilot._at(db, row, at, ("user", "pilot"))
            if msg["id"] <= row["handoff"]:
                continue
            files = json.loads(msg["files"] or "[]")
            card = json.loads(msg["card"] or "{}") or {}
            for i, item in group:
                try:
                    paper, file = _message_attachment(msg["role"], files, card, item)
                    for doc in paper["files"] if paper else [file]:
                        meta = doc if paper else _origin(home, doc.get("origin"), doc["content"])
                        digest = _hash(doc["content"])
                        result[i].append(
                            (
                                meta.get("id") or digest,
                                digest,
                                meta.get("arxiv") or (paper or {}).get("arxiv"),
                            )
                        )
                        if pdf := meta.get("pdf"):
                            result[i].append((pdf["id"], pdf["digest"], pdf.get("arxiv")))
                except RunError:
                    result[i] = []
    return result


def _in_shelf(db, files):
    # Both originals of a TeX/PDF pair must be present in the same entry.
    common = None
    for raw, digest, edition in files:
        rows = db.execute(
            "SELECT doc,data FROM files JOIN docs ON docs.id=files.doc WHERE raw=? AND digest=?",
            (raw, digest),
        )
        matching = {doc for doc, data in rows if not edition or json.loads(data).get("arxiv") == edition}
        common = matching if common is None else common & matching
        if not common:
            return False
    return bool(common)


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
    text = re.sub(r"^例(?=\s*\d)", "example", query.casefold().strip())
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
    prop = re.fullmatch(r"(?:p|prop\.?|proposition)([0-9]+(?:\.[0-9]+)*)", target)
    for digest, block in doc["index"].items():
        matches = []
        if prop:
            number = prop[1]
            numbers = {m["number"] for m in block["math"] if m["kind"] == "proposition"}
            if "." not in number and number not in numbers:
                compact = [n for n in numbers if n.replace(".", "") == number]
                if len(compact) == 1:
                    number = compact[0]
        for item in block["math"]:
            name = item["kind"] + " " + item["number"]
            closing = False
            if prop:
                if item["kind"] != "proposition" or item["number"] != number:
                    continue
            elif (
                target
                and target not in (_target(name), _target(item["label"]), item["number"].lower())
                and not (len(target) >= 3 and target in _target(item["title"]))
            ):
                # Never steal an ordinary statement or number lookup for a
                # later passage, even if the heading repeats the same number.
                heading = _target(item.get("completionTitle", ""))
                if (
                    len(target) < 3
                    or not heading.startswith(target)
                    or (target[-1].isdigit() and target != heading)
                ):
                    continue
                closing = True
            matches.append(
                dict(
                    item,
                    digest=digest,
                    line=item["completion"] if closing else item["line"],
                    end=item["completionEnd"] if closing else item["end"],
                    snippet=item["completionTitle"]
                    if closing
                    else " ".join(filter(None, (name, item["title"], item["label"])))[:220],
                )
            )
        if matches:
            return matches
    return []


def _find(db, query, ref="", *, decorate=None, reader=False):
    docs = _library(db) if query.strip() else _catalog(db)
    if decorate:
        decorate(docs.values())
    if not query.strip():
        return [doc for key, doc in docs.items() if not ref or ref == key]
    # A bibliography key is only a shorthand when it has a unique target in this library.
    exact = bool(formula_tokens(query) or location_query(query))
    prefix, _, rest = query.strip().partition(" ")
    aliases = {
        e["doc"]
        for d in docs.values()
        for b in d["index"].values()
        for e in b["bibliography"]
        if e.get("doc") and e["key"].casefold() == prefix.strip("[]").casefold() and prefix
    }
    if not exact and not ref and len(aliases) == 1 and re.search(r"[a-zA-Z]", prefix):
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
                *(name for f in doc["files"] for name in (f["name"], f.get("sourceName", ""))),
            ]
        ).casefold()
        if exact or (words and not all(w in title for w in words)):
            hits = [] if exact else _math_hits(doc, query)
            hit = hits[0] if hits else None
            if len(hits) > 1:
                doc["matches"] = hits[:8]
            if not hit:
                terms = [w for w in words if w not in title]
                for f in db.execute("SELECT digest,content,fmt,pages FROM files WHERE doc=?", (key,)):
                    lines = f["content"].splitlines()
                    pdf = f["fmt"] == "pdf"
                    skip = set(_page_lines(lines, f["pages"]) or ()) if pdf else set()
                    if exact:
                        # Never borrow a digit or operator from a filename or another field.
                        match = next(source_hits(query, lambda n: lines[n - 1], 1, len(lines), skip), None)
                        if not match:
                            continue
                        n, text, span = match
                        start = max(0, span.start() - 36)
                        hit = dict(line=n, digest=f["digest"], snippet=text[start : span.end() + 36])
                        if "\n" in text:
                            hit["end"] = n + 1
                        break
                    patterns = [pdf_pattern(w) for w in terms] if pdf else []
                    if (
                        reader
                        and f["fmt"] == "tex"
                        and (r"\allowbreak{}" in f["content"] or r"\_" in f["content"])
                    ):
                        patterns = [tex_identifier(w) or re.compile(re.escape(w)) for w in terms]
                    for n, text in enumerate(lines, 1):
                        if n in skip:
                            continue
                        folded = text.casefold()
                        if patterns:
                            offsets = [m.start() for p in patterns if (m := p.search(folded))]
                        else:
                            offsets = [folded.index(w) for w in terms if w in folded]
                        if len(offsets) == len(terms):
                            start = max(0, max(offsets) - 52)
                            hit = dict(line=n, digest=f["digest"], snippet=text[start : start + 170])
                            break
                    if hit:
                        break
            if not hit:
                continue
            doc["hit"] = hit
        for k in ("index", "linkedCount", "annotations", "_matches"):
            doc.pop(k, None)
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


def _page_lines(lines, pages):
    # Include blank pages, and decline ambiguous or incomplete page maps.
    markers = [
        (i, int(m[1]))
        for i, s in enumerate(lines, 1)
        if (m := re.fullmatch(r"【PDF 第 ([0-9]{1,4}) 页】", s))
    ]
    if len(markers) == pages and all(page == n for n, (_, page) in enumerate(markers, 1)):
        return [i for i, _ in markers]


def _statement_preview(lines, start, end):
    """Skip only the TeX header, retaining the original source preview for search."""
    from .source import _COMMENT

    parts = (_COMMENT.split(s[:1024], 1)[0].strip() for s in lines[start - 1 : min(end, start + 11)])
    text = "\n".join(parts)
    header = re.match(r"\\begin\s*\{([^{}]+)\}", text)
    if not header:
        return None
    body = text[header.end() :].partition(r"\end{" + header[1] + "}")[0]
    prefix = re.match(r"(?:\s*\\label\s*\{[^{}]*\})*\s*", body)
    first = start + text.count("\n", 0, header.end() + prefix.end())
    body = body[prefix.end() :].rstrip()
    return body[:320] + ("…" if len(body) > 320 else ""), first


def _previews(db, doc):
    """Attach bounded source excerpts to interactive views only. Never change the stored index."""
    for file in doc["files"]:
        index = doc.get("index", {}).get(file["digest"], {})
        cited = [c for c in doc["citations"] if c["digest"] == file["digest"]]
        if not index and (not cited or file["fmt"] != "pdf"):
            continue
        if (
            not (index.get("math") or cited or (file["fmt"] == "pdf" and index.get("sections")))
            or not file["size"]
        ):
            continue
        record = db.execute(
            "SELECT content FROM files WHERE doc=? AND digest=? AND (? IS NULL OR raw=?)",
            (doc["id"], file["digest"], file.get("raw"), file.get("raw")),
        ).fetchone()
        if not record or not isinstance(record[0], str) or _hash(record[0]) != file["digest"]:
            if "index" not in doc:
                # Leave the line link visible even if its page range cannot be verified.
                continue
            raise RunError("原文版本已变化，请重新打开")
        lines = record[0].splitlines()
        markers = _page_lines(lines, file["pages"]) if file["fmt"] == "pdf" else None
        if markers and index:
            index["sectionPages"] = {line: bisect_right(markers, line) for line, _ in index["sections"]}
        for item in (*index.get("math", ()), *cited):
            start = item["line"]
            if 1 <= start <= len(lines):
                end = min(item.get("end") or start, start + 2)
                if markers and (page := bisect_right(markers, start)):
                    item["page"] = page
                    if start < item.get("end", start) <= len(lines):
                        item["endPage"] = bisect_right(markers, item["end"])
                    if item.get("proof") and item["proof"] <= len(lines):
                        item["proofPage"] = bisect_right(markers, item["proof"])
                    if 0 < item.get("completion", 0) <= len(lines):
                        item["completionPage"] = bisect_right(markers, item["completion"])
                    if page < len(markers):
                        end = min(end, markers[page] - 1)
                if not index:
                    continue
                excerpt = [part.strip() for part in lines[start - 1 : end]]
                if item.get("proofOffset") and item["proof"] == end:
                    excerpt[-1] = excerpt[-1][: item["proofOffset"]]
                # Interactive index hits use the original line boundaries for source jumps.
                snippet = ("\n" if item.get("kind") else " ").join(excerpt)
                item["preview"] = snippet[:140] + ("…" if len(snippet) > 140 else "")
                if file["fmt"] == "tex" and item.get("kind") and not item.get("title"):
                    body = _statement_preview(lines, start, item["end"])
                    if body is not None:
                        item["bodyPreview"], item["bodyLine"] = body


def _lookup(db, data, actor, *, task=None, decorate=None):
    op = data["action"]
    key = data.get("id", "")
    if op in ("remove", "annotate", "match", "cite", "unlink", "bibfile") and not db.in_transaction:
        db.execute("BEGIN IMMEDIATE")
    _upgrade(db, key or None)
    if op in ("bibfile", "bibpreview") and actor == "user":
        return _bibfile(db, key, data)
    if op in ("search", "list"):
        results = _find(
            db, _plain(data.get("query", ""), 200), key, decorate=decorate, reader=actor == "user"
        )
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
        if op == "list" and actor == "user" and data.get("previews") is True:
            for doc in results:
                if doc["citations"]:
                    _previews(db, doc)
        if data.get("editions") is True:
            from .reference_library import _edition

            for doc in results:
                doc["edition"] = _edition(db, doc["id"])
        if op == "list" and data.get("match_source") and data.get("match_key") and not data.get("query"):
            hint = _peer_suggestion(
                db, {d["id"]: d for d in results}, _plain(data["match_source"]), _plain(data["match_key"])
            )
            if hint:
                return {"items": results, "suggestion": hint}
        return {"items": results}
    if op in ("detail", "index"):
        doc = _detail(db, key, labels=actor == "user" and op == "detail")
        if op == "detail":
            if decorate:
                decorate([doc])
            if actor == "user" and data.get("previews") is True:
                _previews(db, doc)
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
    if op == "match" and actor == "user":
        target = _plain(data["target"])
        # Compare the same effective link the reader saw, including automatic
        # matches. The write transaction covers both the check and the append.
        items = _catalog(db)
        doc = _detail(db, key, items)
        if "match_key" in data:
            token = _plain(data["match_key"])
            row = next((x for x, k in _citation_keys(doc) if k == token), None)
            if "entry" in data or row is None:
                raise RunError("参考文献已更新，请重新选择")
            match = dict(entry="", match_key=token, target=target)
        else:
            entry = _plain(data.get("entry", ""), 10000)
            row = next((x for x in doc.get("manualReferences", []) if x["text"] == entry), None)
            if row is None:
                raise RunError("参考文献已更新，请重新选择")
            match = dict(entry=entry, target=target)
        if target == key:
            raise RunError("请选择其他资料")
        if target and target not in items:
            raise RunError("未找到项目资料")
        current = row.get("doc", "")
        if "expected_target" in data:
            expected = _plain(data["expected_target"])
            if target == current:
                return {"id": key, "updated": False}
            if current != expected:
                return {"id": key, "updated": False, "conflict": True, "current": current}
        db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, "match", encode(match), actor, now()))
        return {"id": key, "updated": True}
    if op == "annotate":
        fields = data.get("fields") if "fields" in data else {data.get("field"): data.get("value")}
        user = actor == "user"
        doc = _card(db, key, detail=user and isinstance(fields, dict) and "bibliography" in fields)
        return _annotate(
            db,
            key,
            fields,
            actor,
            doc=doc,
            expected=data.get("expected_fields") if user else None,
            review=data if user and data.get("review") is True else None,
        )
    doc = _card(db, key)
    if op == "remove" and actor == "user":
        return _remove(db, doc)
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
        pdf = file["fmt"] == "pdf"
        reader = pdf and actor == "user" and data.get("pdf")
        if pdf and actor == "user" and raw and args.get("query"):
            # Bind search cursors and PDF.js word hints to the exact original.
            args["raw"] = raw
        markers = None
        if pdf and (reader or args.get("query")):
            markers = _page_lines(file["content"].splitlines(), file["pages"]) or []
        elif not pdf and args.get("query") and formula_tokens(args["query"]):
            # The bounded matcher also handles plain-text formulas, without page breaks.
            markers = []
        tex = None
        if (
            actor == "user"
            and file["fmt"] == "tex"
            and args.get("query")
            and (r"\allowbreak{}" in file["content"] or r"\_" in file["content"])
        ):
            tex = tex_identifier(args["query"]) or re.compile(re.escape(args["query"]))
        search = "pdf.search" if reader else "source.search"
        result = source_lookup(
            None,
            search if args.get("query") else "reference.read",
            args,
            text=file["content"],
            source=file["name"],
            pdf_lines=markers,
            tex=tex,
        )
        if (
            markers is None
            and actor == "user"
            and args.get("query")
            and not (args.get("section") or args.get("label"))
        ):
            result["matchCount"] = sum(
                bool(tex.search(line)) if tex else args["query"] in line
                for line in file["content"].splitlines()
            )
        if pdf:
            result["sourceType"] = "pdf_extracted_text"
        if reader:
            if result["version"] != version:
                raise RunError("PDF 文本版本已变化")
            if markers:
                result["pageLines"] = markers
        if actor != "user":
            # Notes are suggestions with provenance. Do not splice them into
            # the source excerpt or change its line numbering and hash.
            notes = db.execute(
                """SELECT actor,field,value FROM notes
                WHERE doc=? AND (field IN ('note','summary') OR
                  (field='bibliography' AND value!=? AND rowid=(
                    SELECT max(rowid) FROM notes WHERE doc=? AND field='bibliography')))
                ORDER BY rowid DESC LIMIT 4""",
                (key, encode(""), key),
            )
            result["notes"] = [
                dict(actor=n["actor"], field=n["field"], value=json.loads(n["value"])[:500]) for n in notes
            ]
            result["versions"] = [dict(format=f["fmt"], digest=f["digest"]) for f in doc["files"]]
        return dict(result, id=key, digest=version)
    if op in ("cite", "unlink"):
        line = data.get("line", 1)
        end = data.get("end", line)
        goal = task or data.get("goal")
        if (
            not goal
            or type(line) is not int
            or type(end) is not int
            or not 1 <= line <= end <= len(file["content"].splitlines())
        ):
            raise RunError("请选择有效的命题和资料位置")
        # Upgrade legacy point citations atomically on first edit, never on read.
        if not any(r["name"] == "end" for r in db.execute("PRAGMA table_info(cites)")):
            db.execute("ALTER TABLE cites RENAME TO old_cites")
            db.execute(_CITES)
            db.execute("INSERT INTO cites SELECT doc,digest,line,goal,actor,line FROM old_cites")
            db.execute("DROP TABLE old_cites")
        if op == "cite":
            db.execute(
                "INSERT OR IGNORE INTO cites VALUES(?,?,?,?,?,?)", (key, version, line, goal, actor, end)
            )
        elif actor == "user":
            db.execute(
                "DELETE FROM cites WHERE doc=? AND digest=? AND line=? AND goal=? AND end=?",
                (key, version, line, goal, end),
            )
        return dict(id=key, line=line, end=end, digest=version, goal=goal)
    raise RunError("资料操作无效")


def lookup(journal, op, actor, *, task=None):
    # Registered program names can coincide with local annotation provenance.
    if actor in ("user", "script", "Pilot"):
        actor = "agent:" + actor
    config = journal.info()["config"]
    with _store(journal.path) as db:
        _seed(journal.home, journal.path, db, config)
        return _lookup(db, op, actor, task=task)


def dispatch(home, data, *, byte_range=None, language=None, copied=None):
    from .pilot import _project
    from .state import home_path

    home = home_path(home)
    run = data.get("run")
    if data.get("action") == "original" and "origin" in data:
        # A draft has no project yet. The receipt must belong to this home and
        # cover the exact attached text. Never accept a path or raw identifier.
        if set(data) != {"action", "origin", "digest"}:
            raise RunError("原件凭据无效")
        meta = _origin(home, data["origin"], None)
        if meta.get("format") != "pdf" or meta.get("digest") != data["digest"]:
            raise RunError("附件内容与原件不匹配")
        return papers.read(home, meta.get("id"), byte_range=byte_range)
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

            return copy_to(home, data, folder, row, config, copied=copied)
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
                _pdf_properties(home, db, data["id"], retry=True)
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
    if op == "attached":
        checks = _attached(home, run, data)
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
        if op == "attached":
            return {"added": [_in_shelf(db, files) for files in checks]}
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
            outcome = {}
            key = _add(
                db,
                home,
                file,
                "pilot" if op == "attach" else "user",
                fields=data.get("fields"),
                key=target or None,
                auto=data.get("auto") is not False,
                outcome=outcome if op == "upload" else None,
            )
            if (
                op == "upload"
                and data.get("auto") is not False
                and name.lower().endswith(".tex")
                and file.get("bibfiles")
            ):
                digest = _hash(file["content"])
                try:
                    results = _bibfiles(db, key, digest, file["bibfiles"])
                except RunError as exc:
                    results = [dict(name="", digest=digest, keys=[], added=0, error=str(exc))]
                outcome["bibfiles"] = results
            return dict(_detail(db, key), **outcome)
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
        if op == "detail":
            _pdf_properties(home, db, data["id"])
        decorate = partial(_intake_roles, home, folder, config, source=row["source"]) if run else None
        return _lookup(db, data, "user", decorate=decorate)


def pilot_catalog(folder):
    """Small, local-only index. A cited title in a paper is not a document in the library."""
    if not (folder / "references.sqlite3").is_file():
        return []
    with _store(folder) as db:
        _upgrade(db)
        return [
            dict(
                {
                    k: r[k]
                    for k in ("id", "title", "arxiv", "authors", "kind", "parsed", "status", "mathCount")
                },
                summary=(r.get("summary") or "")[:1200],
            )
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
