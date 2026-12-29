"""Append full multi-file sources without changing legacy slot selection."""

import hashlib
import json

from .state import RunError, encode


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def _retain(db, raw, key, task, *, migrating=False):
    # Reject even correctly checksummed sources we could not read back.
    # The caller still holds the same transaction as the head replacement.
    item = _archived((raw, key), {"task": task})
    identity = (item["run_id"], item["commission"], task, item["revision"])
    db.execute("""CREATE TABLE IF NOT EXISTS draft_bundle_archive(
        run_id TEXT NOT NULL, commission INTEGER NOT NULL, task TEXT NOT NULL,
        revision INTEGER NOT NULL, source TEXT NOT NULL, source_hash TEXT NOT NULL,
        PRIMARY KEY(run_id,commission,task,revision))""")
    query = """SELECT source,source_hash FROM draft_bundle_archive
               WHERE run_id=? AND commission=? AND task=? AND revision=?"""
    existing = db.execute(query, identity).fetchone()
    if existing is not None:
        if migrating and tuple(existing) == (raw, key):
            return
        raise RunError("历史稿号冲突，本次写入取消")
    saved = db.execute(
        "INSERT INTO draft_bundle_archive(run_id,commission,task,revision,source,source_hash) VALUES(?,?,?,?,?,?)",
        (*identity, raw, key),
    )
    row = db.execute(query, identity).fetchone()
    if saved.rowcount != 1 or not row or tuple(row) != (raw, key):
        raise RunError("旧稿保全失败，本次写入取消")


def bundled(target, old, parts, blocks):
    return bool(
        target.get("modules") or parts or any(blocks.values())
        or json.loads(old["parts"] or "[]") or any(json.loads(old["blocks"] or "{}").values())
    )


def preserve(db, run_id, commission, task, target, old, proof, parts, blocks, *, legacy=True):
    """Called after the version check inside the writer transaction.

    Read the old row here. Editing a claim mutates the working module list in place.
    Never backfill missing fields from the incoming edit, or from the old body slot.
    """
    old_parts = json.loads(old["parts"] or "[]")
    previous = json.loads(old["blocks"] or "{}")
    if not isinstance(previous, dict) or previous.keys() - {"modules", "reuse"}:
        raise RunError("辅助稿含无法归档的字段，未覆盖当前稿")
    preset = target.get("modules", [])
    if not bundled(target, old, parts, blocks):
        if not legacy or proof == old["proof"]:
            return
        # One slot per task in the same transaction as the revision check and replacement.
        db.execute("""CREATE TABLE IF NOT EXISTS draft_previous(
            task TEXT PRIMARY KEY, run_id TEXT NOT NULL, commission INTEGER NOT NULL,
            workspace TEXT NOT NULL, decl TEXT NOT NULL, revision INTEGER NOT NULL,
            base TEXT, proof TEXT NOT NULL)""")
        saved = db.execute(
            """INSERT OR REPLACE INTO draft_previous
               (task,run_id,commission,workspace,decl,revision,base,proof)
               SELECT task,?,?,?,?,revision,base,proof FROM drafts WHERE task=?""",
            (run_id, commission, target["workspace"], target["decl"], task),
        )
        if saved.rowcount != 1:
            raise RunError("未能保留上一份长稿，已取消本次写入")
        return
    if (
        proof == old["proof"]
        and parts == old_parts
        and all(previous.get(k, []) == blocks[k] for k in ("modules", "reuse"))
    ):
        return  # A no-op or diagnostic refresh must not rotate a usable slot.
    source = encode(
        dict(
            run_id=run_id,
            commission=commission,
            task=task,
            workspace=target["workspace"],
            decl=target["decl"],
            revision=old["revision"],
            base=old["base"],
            author=old["author"],
            updated=old["updated"],
            proof=old["proof"],
            parts=old_parts,
            modules=previous.get("modules", []),
            reuse=previous.get("reuse", []),
            preset=preset,
        )
    )
    key = digest(source)
    _retain(db, source, key, task)
    db.execute("""CREATE TABLE IF NOT EXISTS draft_previous_bundle(
        task TEXT PRIMARY KEY, source TEXT NOT NULL, source_hash TEXT NOT NULL)""")
    prior = db.execute(
        "SELECT source,source_hash FROM draft_previous_bundle WHERE task=?", (task,)
    ).fetchone()
    if prior is not None:
        _retain(db, *prior, task, migrating=True)
    if not legacy:
        return  # Preserve short sources without displacing the long-draft slot.
    values = (task, source, key)
    saved = db.execute(
        "INSERT OR REPLACE INTO draft_previous_bundle(task,source,source_hash) VALUES(?,?,?)", values
    )
    row = db.execute(
        "SELECT task,source,source_hash FROM draft_previous_bundle WHERE task=?", (task,)
    ).fetchone()
    if saved.rowcount != 1 or not row or tuple(row) != values:
        raise RunError("未能保留完整的上一版长稿，已取消本次写入")


def _archived(row, identity=None):
    """Only the known source schema may cross this read boundary."""
    raw, key = row
    try:
        if not isinstance(raw, str) or digest(raw) != key:
            raise ValueError
        source = json.loads(raw)
        fields = {"run_id", "commission", "task", "revision", "workspace", "decl", "author",
                  "updated", "base", "proof", "parts", "modules", "reuse", "preset"}
        if not isinstance(source, dict) or source.keys() != fields:
            raise ValueError
        if any(type(source[k]) is not int for k in ("revision", "commission")):
            raise ValueError
        if not isinstance(source["proof"], str) or any(
            not isinstance(source[k], list) for k in ("parts", "modules", "reuse", "preset")
        ):
            raise ValueError
        if any(not isinstance(source[k], str) for k in ("run_id", "task", "workspace", "decl", "updated")):
            raise ValueError
        if any(source[k] is not None and not isinstance(source[k], str) for k in ("base", "author")):
            raise ValueError
        if any(not isinstance(p, dict) or set(p) != {"decl", "body"}
               or not isinstance(p["decl"], str) or not isinstance(p["body"], str) for p in source["parts"]):
            raise ValueError
        if any(not isinstance(m, dict) for m in source["modules"] + source["preset"]):
            raise ValueError
        if any(not isinstance(name, str) for name in source["reuse"]):
            raise ValueError
        if identity and any(source[k] != value for k, value in identity.items()):
            raise ValueError
        return source
    except (ValueError, TypeError, RecursionError):
        raise RunError("历史稿记录不完整，或格式、范围、摘要不符，不能读取") from None


def previous(db, run_id, commission, task, workspace, decl, *, revision=None):
    """Select the newest applicable slot in one snapshot, including after downgrade."""
    result = dict(run_id=run_id, task=task, workspace=workspace, previous=None,
                  history="unavailable", immediate=False)
    if revision is not None:
        result["requested_revision"] = revision
    tables = {
        r[0]
        for r in db.execute(
            "SELECT name FROM sqlite_master WHERE type='table' "
            "AND name IN ('draft_previous','draft_previous_bundle','draft_bundle_archive','drafts')"
        )
    }
    if "drafts" not in tables:
        return result
    current = db.execute(
        """SELECT d.revision, r.config FROM drafts d, run r WHERE r.id=? AND d.task=?""", (run_id, task)
    ).fetchone()
    if not current or json.loads(current["config"]).get("revision", 1) != commission:
        return result
    result["current_revision"] = current["revision"]
    result["history"] = "not_archived" if revision is not None else "no_long_draft"
    if revision is not None:
        if type(revision) is not int or not 0 < revision < current["revision"]:
            raise RunError("请指定早于现稿的正整数稿号")
        if "draft_bundle_archive" in tables:
            row = db.execute(
                "SELECT source,source_hash FROM draft_bundle_archive "
                "WHERE run_id=? AND commission=? AND task=? AND revision=?",
                (run_id, commission, task, revision),
            ).fetchone()
            if row:
                identity = dict(
                    run_id=run_id, commission=commission, task=task, revision=revision, workspace=workspace, decl=decl
                )
                result.update(
                    previous=_archived(row, identity), source_hash=row[1],
                    history="bundle", immediate=revision + 1 == current["revision"],
                )
                return result
    # Never substitute a body-only source for an explicit bundle request.
    if revision is None and "draft_previous" in tables:
        row = db.execute(
            """SELECT revision,base,proof FROM draft_previous
               WHERE run_id=? AND task=? AND workspace=? AND decl=? AND commission=? AND revision<?""",
            (run_id, task, workspace, decl, commission, current["revision"]),
        ).fetchone()
        if row:
            result.update(history="body_only", previous=dict(row))
    if "draft_previous_bundle" in tables:
        row = db.execute(
            "SELECT source,source_hash FROM draft_previous_bundle WHERE task=?", (task,)
        ).fetchone()
        if row:
            source = _archived(row)
            key = row[1]
            if revision is not None and source["revision"] != revision:
                return result
            if (
                source["run_id"],
                source["commission"],
                source["task"],
                source["workspace"],
                source["decl"],
            ) == (run_id, commission, task, workspace, decl) and (result["previous"] or {}).get(
                "revision", 0
            ) < source["revision"] < current["revision"]:
                result.update(history="bundle", previous=source, source_hash=key)
    if result["previous"]:
        result["immediate"] = result["previous"]["revision"] + 1 == result["current_revision"]
    return result
