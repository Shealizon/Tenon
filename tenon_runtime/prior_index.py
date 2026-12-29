"""Read-only lookup within the current commission. No history grants proof authority."""

import re

from tenon.store import digest
from .proof import ProofError, inside, read
from .state import RunError, encode


def _words(value):
    return {
        x.casefold() for x in re.findall(r"[^\W_]+", re.sub(r"([a-z])([A-Z])", r"\1 \2", value)) if len(x) > 1
    }


def ranked(prior, cfg, item, key):
    # Stable ties retain the old preference for recent entries.
    terms = _words(" ".join([key, *(item.get(k) or "" for k in ("source", "statement", "via"))]))
    names = cfg.get("prior_goals", {})
    return dict(
        sorted(
            prior.items(),
            key=lambda pair: len(
                terms & _words(" ".join([pair[0].partition("#")[2], pair[1], names.get(pair[0], "")]))
            ),
        )
    )


def _routes(db, cfg, allowed):
    from .revisions import _archive, _same_archive

    versions = cfg.get("prior_versions", {})
    for entry in cfg.get("revisions", ()):
        version = entry["version"]
        if version not in allowed:
            continue
        try:
            folder = _archive(db, version, entry.get("archive", ""))
            stored = read(inside(folder, "history.json"))
            if not _same_archive(entry, stored):
                continue
            sealed = entry.get("history_digest")
            if sealed and digest(encode(stored).encode()) != sealed:
                continue
            nodes = {n["goal"]: n for n in stored["nodes"]}
            if len(nodes) != len(stored["nodes"]):
                continue
            for ref, info in allowed[version].items():
                n = nodes.get(info["goal"], {})
                if (
                    n.get("state") != "done"
                    or n.get("proof") != ref
                    or n.get("decl") != info["decl"]
                    or versions.get(ref) != version
                ):
                    continue
                if isinstance(n.get("source"), str):
                    info["source"] = n["source"][:200]
                # Older archives have no content digest. No unbound route text.
                if (
                    sealed
                    and isinstance(n.get("via"), str)
                    and not any(
                        s["mode"] == "exclude"
                        for s in (cfg.get("revision_contract") or {}).get("sources", ())
                    )
                ):
                    info["via"] = n["via"][:320]
        except (OSError, ProofError, ValueError, RunError, KeyError, TypeError, AttributeError):
            continue


def page(db, project, plan, key, query, offset):
    cfg = db.info()["config"]
    if (
        cfg.get("management") != "layered"
        or key in cfg.get("fixed", ())
        or key in plan.retired
        or key in plan.detached
        or not plan.contains(project.goal, key)
        or project.targets.get(key, {}).get("refutes")
    ):
        raise RunError("本项不可查询历史接口")
    if type(offset) is not int or offset < 0 or len(query) > 160:
        raise RunError("历史查询范围无效")
    target = project.targets.get(key, {})
    workspaces = [target["workspace"]] if target else project.workspaces
    excluded = {
        s["proof"] for s in (cfg.get("revision_contract") or {}).get("sources", ()) if s["mode"] == "exclude"
    }
    rows, by_version = [], {}
    for ref, decl in cfg.get("prior_proofs", {}).items():
        workspace, _, node = ref.partition("#")
        if ref in excluded or workspace not in workspaces or not node:
            continue
        version = cfg.get("prior_versions", {}).get(ref)
        row = dict(ref=ref, decl=decl, version=version, goal=cfg.get("prior_goals", {}).get(ref, node))
        rows.append(row)
        by_version.setdefault(version, {})[ref] = row
    _routes(db, cfg, by_version)
    term = query.strip().casefold()
    matches = [row for row in rows if any(term in str(v).casefold() for v in row.values())]
    if offset > len(matches):
        raise RunError("历史查询位置越界")
    batch = matches[offset : offset + 8]
    end = offset + len(batch)
    return dict(
        candidates=batch,
        total=len(matches),
        next_offset=end if end < len(matches) else None,
        notice="历史线索，仅供查找。使用前须核对当期声明与实际依赖。",
    )
