"""Owner's shelf. Project memberships are the actual local editions, never a second grant list."""

import json
import sqlite3

from tenon.portable import owned, private_dir
from . import references as refs
from .pilot import _project
from .state import RunError, encode, now, run_ids, run_path


def _area(home):
    path = home / "library"
    try:
        private_dir(path, parents=True)
        valid = not path.is_symlink() and owned(path)
    except OSError:
        # Windows rejects a junction in private_dir before the owner check.
        valid = False
    if not valid:
        raise RunError("文献库目录不可用")
    return path


def _edition(db, key):
    # An arXiv label, title, or extracted text alone cannot identify a PDF.
    files = db.execute("SELECT raw,digest FROM files WHERE doc=? ORDER BY raw,digest", (key,))
    return refs._hash(encode([tuple(f) for f in files] or ["record", key]))


def _catalog(home, folder, project=None, *, intake=False):
    # Called only on explicit shelf open or refresh. No proof snapshots, full
    # text, parsing, or eager copies of existing project libraries.
    grouped, skipped = {}, 0
    for run in ("", *run_ids(home)):
        try:
            path = run_path(home, run) if run else folder
            if not (path / "references.sqlite3").is_file():
                continue
            if run:
                path, row, config = _project(home, run)
            with refs._store(path) as db:
                db.execute("BEGIN")
                rows = [(_edition(db, key), item) for key, item in refs._catalog(db).items()]
            if run and (run == project or (intake and not config.get("files"))):
                refs._intake_roles(home, path, config, (item for _, item in rows), source=row["source"])
        except (RunError, OSError, sqlite3.Error, ValueError, TypeError, KeyError):
            if not run:
                raise
            skipped += 1
            continue
        for version, item in rows:
            key = item["id"]
            # Identical originals can have different corrections in each project.
            group = (run, version) if intake else version
            if group not in grouped or (run and run == project):
                # Virtual ids address existing editions. The owner is checked
                # again on every read and every change, even on a saved link.
                grouped[group] = dict(
                    item,
                    id=run + "~" + key if run else key,
                    edition=version,
                    projects=grouped.get(group, {}).get("projects", []),
                    citations=[],
                )
            if run:
                grouped[group]["projects"].append(dict(run=run, id=key, locked=refs._protected(item)))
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


def _review(db, source, key, doc):
    """Whitelist reviewed fields. Match keys address only this source within this batch."""

    def identity(local):
        return refs._hash(encode([source.name, local]))

    fields = ("title", "authors", "year", "doi", "arxiv", "url", "kind", "summary", "bibliography")
    # A previously copied edition has its reviewed bibliography in its base record.
    base = (
        json.loads(db.execute("SELECT data FROM docs WHERE id=?", (key,)).fetchone()[0])
        if doc["source"] == "copy"
        else {}
    )
    values = {k: base[k] for k in fields if base.get(k)}
    entries = set(doc.get("bibliography", "").splitlines())
    matches, supplements = {}, []
    for field, raw in db.execute(
        "SELECT field,value FROM notes WHERE doc=? AND actor='user' AND field NOT IN ('note','text') ORDER BY rowid",
        (key,),
    ):
        if field in fields:
            values[field] = json.loads(raw)
        elif field == "extraction":
            supplements.append(json.loads(raw))
        elif field == "match":
            item = json.loads(raw)
            if item.get("match_key") or item.get("entry") in entries:
                token = item.get("match_key") or refs._hash(item["entry"])
                matches[token] = identity(item["target"]) if item["target"] else None
    review = dict(origin=identity(key), edition=_edition(db, key), fields=values, matches=matches)
    if supplements:
        review["supplements"] = supplements
    return review


def _supplements(db, key, review):
    # Only the user's cited BibTeX rows follow an exact copy, never an automatic extraction.
    if (
        not review.get("supplements")
        or db.execute(
            "SELECT 1 FROM notes WHERE doc=? AND field='extraction' AND actor='user'", (key,)
        ).fetchone()
    ):
        return
    db.executemany(
        "INSERT INTO notes VALUES (?,?,?,?,?)",
        [(key, "extraction", encode(v), "user", now()) for v in review["supplements"]],
    )


def seed_intake(stage, data):
    """Resolve selected sources as owner, before publishing a fresh project."""
    sources = data["reference_sources"]
    if not isinstance(sources, dict) or not sources or sources.keys() - {f["name"] for f in data["files"]}:
        raise RunError("请重新选择文献来源")
    home = stage.home
    rows = {}
    with refs._store(stage.path) as db:
        db.execute("BEGIN IMMEDIATE")
        for file in data["files"]:
            if file["name"] not in sources:
                continue
            choice = sources[file["name"]]
            if not isinstance(choice, dict) or set(choice) != {"id", "review"}:
                raise RunError("请重新选择文献来源")
            source, _, _, _, key = _locate(home, _area(home), choice["id"])
            if not (source / "references.sqlite3").is_file():
                raise RunError("未找到资料原文")
            info = refs._origin(home, file.get("origin"), file["content"])
            digest = refs._hash(file["content"])
            raw = info.get("id") or digest
            if raw != digest:
                refs.papers.read(home, raw)
            with refs._store(source) as src:
                src.execute("BEGIN")
                review = _review(src, source, key, refs._card(src, key))
                original = src.execute(
                    "SELECT fmt FROM files WHERE doc=? AND raw=? AND digest=? AND content=?",
                    (key, raw, digest, file["content"]),
                ).fetchone()
                if (
                    choice["review"] != refs._hash(encode(review))
                    or not original
                    or original[0] != (info.get("format") or file["name"].rsplit(".", 1)[-1].lower())
                ):
                    raise RunError("文献或标注已变化，请重新选择或取消保留标注")
            prev = rows.get(review["origin"])
            local = refs._add(db, home, file, "intake", info=info, key=prev["id"] if prev else None)
            if prev and prev["_copy"] != review:
                raise RunError("文献标注已变化，请重新选择")
            rows[review["origin"]] = dict(id=local, _copy=review)
        if len({row["id"] for row in rows.values()}) != len(rows):
            raise RunError("同一文件有多个来源，请仅选择一个或取消保留标注")
        for row in rows.values():
            key, review = row["id"], row["_copy"]
            if _edition(db, key) != review["edition"]:
                raise RunError("请选齐同一文献的全部文件，或取消保留标注")
            db.executemany(
                "INSERT INTO notes VALUES (?,?,?,?,?)",
                [(key, k, encode(v), "user", now()) for k, v in review["fields"].items()],
            )
            _supplements(db, key, review)
        _bind_matches(db, rows.values(), intake=True)


def _snapshot(home, source, key, target, expected=None, *, copied=None, edit=None):
    """Copy a frozen set of originals and script indexes, never another project's notes or citations."""
    with refs._store(source) as src:
        src.execute("BEGIN")
        doc = refs._card(src, key)
        review = _review(src, source, key, doc)
        if "bibliography" not in review["fields"]:
            doc.pop("bibliography", None)
        version = review["edition"]
        if copied is not None and source != target:
            copied.update(origin=review["origin"], edition=version)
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
        return dict(doc, existing=True)
    with refs._store(target) as db:
        db.execute("BEGIN IMMEDIATE")

        def finish(local, *, existing=False):
            if edit is None:
                card = refs._card(db, local)
                return dict(card, existing=True) if existing else card
            # Review the actual destination, including its own saved edits and bindings.
            # Only a confirmed change publishes a global copy of a project-only edition.
            result = refs._lookup(db, dict(edit, id=local), "user")
            if edit["action"] == "bibpreview" or not (result.get("updated") or result.get("added")):
                db.rollback()
                result["id"] = edit["id"]
            return result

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
                return finish(other, existing=True)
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
                "bibliography",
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
        if copied is not None and review["matches"]:
            copied["matches"] = review["matches"]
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
        _supplements(db, key, review)
        return finish(key)


def restore_matches(db, job):
    """Rebind confirmed pairs only after their exact local copies both succeeded."""
    rows = [
        json.loads(r[0])
        for r in db.execute("SELECT result FROM batches WHERE job=? AND op='copy' AND state='done'", (job,))
    ]
    if not db.execute("SELECT 1 FROM batches WHERE job=? AND op='copy' AND state!='done'", (job,)).fetchone():
        # The join is internal to this batch and is only needed again on a partial retry.
        db.execute(
            "UPDATE batches SET result=json_remove(result,'$._copy') WHERE job=? AND op='copy'", (job,)
        )
    _bind_matches(db, rows)


def _bind_matches(db, rows, *, intake=False):
    if not any(row.get("_copy", {}).get("matches") for row in rows):
        return
    targets = {}
    for row in rows:
        if meta := row.get("_copy"):
            if (
                db.execute("SELECT 1 FROM docs WHERE id=?", (row["id"],)).fetchone()
                and _edition(db, row["id"]) == meta["edition"]
            ):
                targets.setdefault(meta["origin"], set()).add(row["id"])
    for row in rows:
        meta = row.get("_copy") or {}
        key = row["id"]
        if not meta.get("matches") or targets.get(meta["origin"]) != {key}:
            continue
        # Do not override local edits, including explicit unlinks and restored notes.
        current = refs._card(db, key, detail=True)
        entries = {token: dict(entry="", match_key=token) for _, token in refs._citation_keys(current)}
        if (
            intake
            or not db.execute("SELECT 1 FROM notes WHERE doc=? AND field='bibliography'", (key,)).fetchone()
        ):
            entries.update(
                {refs._hash(line): dict(entry=line) for line in current.get("bibliography", "").splitlines()}
            )
        for token, match in entries.items():
            if token in current.get("_matches", {}):
                continue
            local = targets.get(meta["matches"].get(token))
            if local and len(local) == 1 and key not in local:
                target = next(iter(local))
            elif intake and token in meta["matches"]:
                # An omitted or unlinked target must not auto-bind to a namesake.
                target = ""
            else:
                continue
            value = encode(dict(match, target=target))
            db.execute("INSERT INTO notes VALUES (?,?,?,?,?)", (key, "match", value, "user", now()))


def copy_to(home, data, folder, row, config, *, copied=None):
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
    return _snapshot(home, other, key, folder, data.get("edition"), copied=copied)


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


def _attachment(home, folder, key, data):
    """Return only the explicitly selected file, in the same shape as a local upload."""
    from .commission import validate_documents

    if not key or not (folder / "references.sqlite3").is_file():
        raise RunError("未找到资料原文")
    with refs._store(folder) as db:
        db.execute("BEGIN")
        if not data.get("edition") or data["edition"] != _edition(db, key):
            raise RunError("文献版本已变化，请刷新后重试")
        row = db.execute(
            """SELECT name, fmt, pages, raw, digest, content FROM files
               WHERE doc=? AND digest=? AND name=? AND (? IS NULL OR raw=?)""",
            (key, data["digest"], data["name"], data.get("raw"), data.get("raw")),
        ).fetchone()
        if not row or (row["fmt"] == "pdf" and row["raw"] != data.get("raw")):
            raise RunError("请选择有效的资料版本")
        if refs._hash(row["content"]) != row["digest"]:
            raise RunError("资料内容与版本不符")
        if data.get("intake") is True:
            review = _review(db, folder, key, refs._card(db, key))
    name = row["name"]
    pdf = row["fmt"] == "pdf"
    if pdf and name.lower().endswith(".pdf"):
        name += ".txt"
    file = dict(name=name, content=row["content"])
    validate_documents([file])
    # The reader verifies bytes independently through the original-file endpoint.
    # Opening a preview must not mint another upload receipt on every click.
    original = row["raw"] != row["digest"] and data.get("preview") is not True
    if original:
        refs.papers.read(home, row["raw"])
    # A draft needs only validated metadata. Never issue another upload
    # receipt or return the paper text on each page refresh.
    if data.get("draft") is True:
        file = dict(name=name, size=len(row["content"].encode()))
    elif original:
        file["origin"] = refs.receipt(home, dict(file, id=row["raw"], format=row["fmt"], pages=row["pages"]))
    if data.get("intake") is True:
        file["review"] = refs._hash(encode(review))
    if pdf:
        file.update(pages=row["pages"], original=name.removesuffix(".txt"))
    return file


def dispatch(home, data, *, byte_range=None, language=None):
    folder = _area(home)
    op = data["action"]
    if op in ("search", "list"):
        result = _catalog(home, folder, data.get("project"), intake=data.get("intake") is True)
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
                        *(name for f in d["files"] for name in (f["name"], f.get("sourceName", ""))),
                    ]
                ).casefold()
                return all(t in text for t in terms)

            result["items"] = [d for d in result["items"] if matches(d)]
        return result
    if op in ("cite", "unlink", "copy"):
        raise RunError("请在项目中操作")
    source, row, config, run, key = _locate(home, folder, data.get("id") or "")
    if op == "attachment":
        return _attachment(home, source, key, data)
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
            for entry in out.get("manualReferences", []):
                if entry.get("doc"):
                    entry["doc"] = run + "~" + entry["doc"]
            for block in out["index"].values():
                for entry in block["bibliography"]:
                    if entry.get("doc"):
                        entry["doc"] = run + "~" + entry["doc"]
        return out
    if run:
        if op in ("bibpreview", "bibfile") or (op == "annotate" and data.get("review") is True):
            return _snapshot(home, source, key, folder, edit=data)
        if op not in ("annotate", "parse", "deep", "upload"):
            raise RunError("无效的文献操作")
        data = dict(data, id=_snapshot(home, source, key, folder)["id"])
    return refs._dispatch(home, data, folder, {}, {"language": language}, "", byte_range=byte_range)
