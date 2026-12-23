"""Owner's shelf. Project memberships are the actual local editions, never a second grant list."""

import sqlite3

from tenon.portable import owned
from . import references as refs
from .pilot import _project
from .state import RunError, encode, now, run_ids, run_path


def _area(home):
    path = home / "library"
    path.mkdir(mode=0o700, parents=True, exist_ok=True)
    if path.is_symlink() or not owned(path):
        raise RunError("文献库目录不可用")
    return path


def _edition(db, key):
    # An arXiv label, title, or extracted text alone cannot identify a PDF.
    files = db.execute("SELECT raw,digest FROM files WHERE doc=? ORDER BY raw,digest", (key,))
    return refs._hash(encode([tuple(f) for f in files] or ["record", key]))


def _catalog(home, folder):
    # Called only on explicit shelf open or refresh. No proof snapshots, full
    # text, parsing, or eager copies of existing project libraries.
    grouped, skipped = {}, 0
    for run in ("", *run_ids(home)):
        try:
            path = run_path(home, run) if run else folder
            if not (path / "references.sqlite3").is_file():
                continue
            if run:
                path, _, _ = _project(home, run)
            with refs._store(path) as db:
                db.execute("BEGIN")
                rows = [(_edition(db, key), item) for key, item in refs._catalog(db).items()]
        except (RunError, OSError, sqlite3.Error, ValueError, TypeError, KeyError):
            if not run:
                raise
            skipped += 1
            continue
        for version, item in rows:
            key = item["id"]
            if version not in grouped:
                # Virtual ids address existing editions. The owner is checked
                # again on every read and every change, even on a saved link.
                grouped[version] = dict(
                    item, id=run + "~" + key if run else key, edition=version, projects=[], citations=[]
                )
            if run:
                grouped[version]["projects"].append(dict(run=run, id=key, locked=refs._protected(item)))
    return dict(items=sorted(grouped.values(), key=lambda d: d["created"], reverse=True), skipped=skipped)


def _locate(home, folder, key):
    if not isinstance(key, str):
        raise RunError("无效的文献链接")
    owner, sep, local = key.partition("~")
    if not sep:
        return folder, {}, {}, "", key
    if not owner or not local:
        raise RunError("无效的文献链接")
    return (*_project(home, owner), owner, local)


def _snapshot(home, source, key, target, expected=None):
    """Copy a frozen set of originals and script indexes, never another project's notes or citations."""
    with refs._store(source) as src:
        src.execute("BEGIN")
        doc = refs._card(src, key)
        version = _edition(src, key)
        if expected is not None and version != expected:
            raise RunError("文献版本已变化，请刷新后重试")
        files = list(src.execute("SELECT * FROM files WHERE doc=? ORDER BY rowid", (key,)))
        analysis = list(
            src.execute(
                """SELECT a.* FROM analysis a JOIN files f
            ON f.digest=a.digest AND f.fmt=a.fmt WHERE f.doc=? AND a.version=?""",
                (key, refs._PARSER),
            )
        )
        links = list(src.execute("SELECT digest,line,data FROM links WHERE doc=?", (key,)))
    for file in files:
        if refs._hash(file["content"]) != file["digest"]:
            raise RunError("资料内容与版本不符")
        if file["raw"] != file["digest"]:
            refs.papers.read(home, file["raw"])
    if source == target:
        return doc
    with refs._store(target) as db:
        db.execute("BEGIN IMMEDIATE")
        # Reuse an exact copy even when the stored id was assigned before a
        # metadata-only entry was completed. Never append to a different edition.
        candidates = {r[0] for r in db.execute("SELECT id FROM docs WHERE id=?", (key,))}
        for f in files:
            candidates.update(
                r[0]
                for r in db.execute("SELECT doc FROM files WHERE raw=? AND digest=?", (f["raw"], f["digest"]))
            )
        for other in candidates:
            if _edition(db, other) == version:
                return refs._card(db, other)
        if candidates:
            if target != home / "library":
                raise RunError("已有不同版本，原件未更改")
            # A newer global edition may include supplements. Keep the exact
            # older set when detaching, without changing the newer one.
            key = refs._hash("snapshot:" + version)[:20]
        meta = {
            k: doc[k]
            for k in (
                "title",
                "authors",
                "kind",
                "summary",
                "year",
                "arxiv",
                "doi",
                "url",
                "text",
                "publicFiles",
                "deferred",
            )
            if k in doc
        }
        db.execute("INSERT INTO docs VALUES (?,?,?)", (key, encode(dict(meta, source="copy")), now()))
        db.executemany("INSERT OR IGNORE INTO analysis VALUES (?,?,?,?,?)", analysis)
        for file in files:
            db.execute("INSERT INTO files VALUES (?,?,?,?,?,?,?)", (key, *tuple(file)[1:]))
        refs._upgrade(db, key)
        db.executemany(
            "INSERT INTO links VALUES (?,?,?,?)",
            [(key, *link) for link in links if link["digest"] in doc.get("publicFiles", [])],
        )
        # A re-binding can restore the destination's own private annotations.
        if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='saved_notes'").fetchone():
            db.execute(
                """INSERT INTO notes SELECT ?,field,value,actor,stamp
                          FROM saved_notes WHERE edition=? ORDER BY rowid""",
                (key, version),
            )
            db.execute("DELETE FROM saved_notes WHERE edition=?", (version,))
        return refs._card(db, key)


def copy_to(home, data, folder, row, config):
    source = data["from"]
    if source == "@library":
        other, _, _, _, key = _locate(home, _area(home), data["id"])
    elif source:
        other, state, cfg = _project(home, source)
        key = data["id"]
        with refs._store(other) as src:
            if state["state"] not in ("preparing", "setup_failed"):
                refs._seed(home, other, src, cfg)
    else:
        raise RunError("请选择文献来源")
    if row["state"] not in ("preparing", "setup_failed"):
        with refs._store(folder) as db:
            refs._seed(home, folder, db, config)
    return _snapshot(home, other, key, folder, data.get("edition"))


def _detach(home, data, source, key, target):
    # The shelf snapshot must already be durable before a project can let go.
    folder, _, _ = _project(home, data["project"])
    if not folder:
        raise RunError("请选择项目")
    local, version = data["local"], data["edition"]
    with refs._store(folder) as db:
        if refs._protected(refs._card(db, local)):
            raise RunError("委托原稿或已关联命题的资料不能移除")
        if not version or _edition(db, local) != version:
            raise RunError("项目资料已更新，请重新确认")
        saved = _snapshot(home, source, key, target, version)
        # Recheck under the write lock in case a citation was added or the
        # project edition changed while the originals were being verified.
        db.execute("BEGIN IMMEDIATE")
        doc = refs._card(db, local)
        if _edition(db, local) != version:
            raise RunError("项目资料已更新，请重新确认")
        if db.execute("SELECT 1 FROM notes WHERE doc=?", (local,)).fetchone():
            db.execute("CREATE TABLE IF NOT EXISTS saved_notes (edition,field,value,actor,stamp)")
            db.execute(
                "INSERT INTO saved_notes SELECT ?,field,value,actor,stamp FROM notes WHERE doc=? ORDER BY rowid",
                (version, local),
            )
        refs._remove(db, doc)
        return {"id": saved["id"]}


def dispatch(home, data, *, byte_range=None, language=None):
    folder = _area(home)
    op = data["action"]
    if op in ("search", "list"):
        result = _catalog(home, folder)
        terms = refs._plain(data.get("query", ""), 200).casefold().split()
        if terms:

            def matches(d):
                text = " ".join(
                    [
                        d["title"],
                        d["year"],
                        d["arxiv"],
                        d["doi"],
                        *d["authors"],
                        *(f["name"] for f in d["files"]),
                    ]
                ).casefold()
                return all(t in text for t in terms)

            result["items"] = [d for d in result["items"] if matches(d)]
        return result
    if op in ("cite", "unlink", "copy"):
        raise RunError("请在项目中操作")
    source, row, config, run, key = _locate(home, folder, data.get("id") or "")
    if op == "remove":
        catalog = _catalog(home, folder)
        if run or catalog["skipped"] or any(d["id"] == key and d["projects"] for d in catalog["items"]):
            raise RunError("请先确认并解除项目归属")
    if op == "detach":
        return _detach(home, data, source, key, folder)
    if run and op in ("detail", "read", "original"):
        out = refs._dispatch(home, dict(data, id=key), source, row, config, run, byte_range=byte_range)
        if op == "original":
            return out
        out["id"] = data["id"]
        if op == "detail":
            out["citations"] = []
            for block in out["index"].values():
                for entry in block["bibliography"]:
                    if entry.get("doc"):
                        entry["doc"] = run + "~" + entry["doc"]
        return out
    if run:
        if op not in ("annotate", "parse", "deep", "upload"):
            raise RunError("无效的文献操作")
        data = dict(data, id=_snapshot(home, source, key, folder)["id"])
    return refs._dispatch(home, data, folder, {}, {"language": language}, "", byte_range=byte_range)
