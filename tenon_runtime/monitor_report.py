"""Read-only project summaries and portable, source-only delivery archives.

Use the monitor's evidence and byte readers. Never start a proof session, recover
a transaction, copy the working directory wholesale or execute a Lake file here.
"""

from collections import Counter
from contextlib import closing
from datetime import datetime
from io import BytesIO
import json
import math
import os
from pathlib import Path
import re
import sqlite3
from zipfile import ZIP_DEFLATED, ZipFile

from .graph import paper_id, recorded_verdict as verdict
from .monitor_data import (
    _commission,
    _conditional_results,
    _json,
    _matches_commission,
    _origin,
    _read,
    _route,
    _signature,
    _same_delivery_stop,
    _statement,
    _stop_kind,
    _summary,
    _visible,
    claim_index,
)
from .monitor_library import (
    _HEX,
    _bytes,
    _checked_file,
    _digest,
    _files,
    _ledger,
    _safe_name,
    _stamp,
    _visible as _public,
    delivery_current,
)
from .proof import LAKE_FILES, META, ProofError, _dependencies
from .report import cumulative_usage, delivery_status, fork_usage, model_stats, usage_segments
from .scheduling import effective_mode
from .state import LIVE, RunError, check_database, encode, home_path


class _UnsupportedDependency(RunError):
    """A historical result can be viewed, but cannot be reproduced portably."""


def _number(value):
    return value if type(value) in (int, float) and 0 <= value < math.inf else None


def _metrics(db, state, slots):
    stats = model_stats(db, state, slots)
    perf = stats["performance"]
    usage = perf.get("usage", {})
    active, elapsed = perf.get("active_s"), perf.get("elapsed_s")
    # Only count tool receipts once. Integrated and checkpoint_verified mirror
    # their proof.submit / verify.run, but batch_checked has its own Lean slot.
    timings, changes = Counter(), Counter()
    previous_state = None
    for row in db.execute("""SELECT kind,data FROM events WHERE kind IN
                          ('tool_call','batch_checked','issue_opened','replanned','state') ORDER BY id"""):
        if row["kind"] == "state":
            data = _json(row["data"])
            if previous_state != "blocked" and (stop := _stop_kind(data)):
                changes[stop] += 1
            previous_state = data.get("state")
            continue
        if row["kind"] not in ("tool_call", "batch_checked"):
            changes[row["kind"]] += 1
            continue
        data = _json(row["data"])
        if data.get("tool") in ("verify.run", "proof.submit"):
            pairs = [("verify_s", "duration_ms")]
        else:
            pairs = [("lean_s", "lean_hold_ms"), ("lean_wait_s", "lean_wait_ms")]
        for key, field in pairs:
            ms = _number(data.get(field))
            if ms is not None:
                timings[key] += ms
    return dict(
        calls=stats["calls"],
        blocked_calls=stats["blocked_calls"],
        missing_usage_calls=stats["missing_usage_calls"],
        by_role=perf.get("by_role", {}),
        peak_agents=stats["peak_agents"],
        issues=changes["issue_opened"],
        project_blocks=changes["project_blocks"],
        budget_stops=changes["budget_stops"],
        quota_stops=changes["quota_stops"],
        replans=changes["replanned"],
        model_s=stats["model_ms"] / 1000,
        elapsed_s=elapsed,
        active_s=active,
        setup_s=perf.get("setup_s"),
        paused_s=max(0, round(elapsed - active - perf.get("setup_s", 0), 3))
        if active is not None and elapsed >= active
        else None,
        occupancy_pct=perf.get("occupancy_pct"),
        **{
            key: timings[key] / 1000 if key in timings else None
            for key in ("lean_s", "lean_wait_s", "verify_s")
        },
        **{
            key: usage.get(key)
            for key in (
                "tokens",
                "cached_input",
                "uncached_input",
                "output",
                "cache_hit_pct",
                "standard_credits",
            )
        },
        partial=usage.get("partial", bool(stats["calls"])),
    )


def _usage_scope(db, result, meter):
    """Revisions reset events. The budget and the copy ledger span revisions."""
    charged, calls = result["charged_calls"], result["calls"]
    total = _number(meter.get("tokens"))
    result["cumulative_tokens"] = total
    if meter.get("incomplete"):
        result["meter_incomplete"] = True
    revision = result.get("revision")
    if not revision:
        if (charged is not None and charged > calls - result["blocked_calls"]) or (
            total and result["tokens"] is None
        ):
            result["usage_scope"] = "recorded"
        return
    result["usage_scope"] = "recorded"
    if charged is not None:
        start = db.execute("SELECT data FROM events WHERE kind='prepared' ORDER BY id LIMIT 1").fetchone()
        data = _json(start[0]) if start else {}
        previous = data.get("previous_usage")
        if data.get("revision") == revision and isinstance(previous, dict):
            prior = _number(previous.get("requests"))
            if prior is not None and 0 <= charged - prior <= calls - result["blocked_calls"]:
                result["usage_scope"] = "revision"
                if not calls and total is not None and total == previous.get("tokens"):
                    result["tokens"] = 0


def _size(folder):
    # A Mathlib build cache can have hundreds of thousands of files. It is
    # disposable and isn't part of a project's stored work or export.
    size = 0
    for root, dirs, files in os.walk(folder):
        dirs[:] = [name for name in dirs if name not in (".git", ".lake")]
        for name in files:
            path = Path(root) / name
            try:
                if not path.is_symlink():
                    size += path.stat().st_size
            except OSError:
                return None
    return size


def _layout(folder, config):
    project = folder / "project"
    meta = _json(_bytes(project / META))
    plan = config.get("plan")
    if not (_safe_name(plan) and plan.endswith(".json") and meta.get("plan") == plan):
        return {}, {}, {}
    base = (project / plan).parent
    roots = {
        w: base / w
        for w in meta.get("workspaces", [])
        if _safe_name(w) and (base / w).is_dir() and (base / w).resolve() == base / w
    }
    return meta, _json(_bytes(project / plan)).get("goals", {}), roots


def _primary(meta, roots):
    name = meta.get("environment") or meta.get("targets", {}).get(meta.get("goal"), {}).get("workspace")
    return roots.get(name) or next(iter(roots.values()), None)


def workspace(home, run_id):
    with _read(home_path(home), run_id) as (folder, _, row):
        meta, _, roots = _layout(folder, _json(row.get("config")))
    path = _primary(meta, roots)
    if path is None:
        raise RunError("没有可打开的 Lean 工作区")
    return path


def _manifest(root, first=False, *, end=None):
    log = root / ".tenon/operations.jsonl"
    if first:
        stamp = _stamp(log, limit=None)
        if not stamp:
            return {}
        with _checked_file(log, stamp) as stream:
            key = _json(stream.readline(1024 * 1024)).get("snapshot")
    else:
        _, key = _ledger(log, end=end)
    if isinstance(key, str) and _HEX.fullmatch(key):
        data = _bytes(root / ".tenon/snapshots" / key)
        if _digest(data) == key:
            return _json(data)
    return {}


def _environment_key(roots):
    # Never fingerprint generated solutions or re-read a mutable original
    # environment. The first snapshot pins the copied sources before editing.
    inputs = {}
    for name, root in sorted(roots.items()):
        manifest = _manifest(root, first=True)
        if not manifest:
            return None
        for path, digest in manifest.items():
            if path in LAKE_FILES or path.endswith(".lean"):
                inputs[name + "/" + path] = digest
    return _digest(json.dumps(inputs, sort_keys=True).encode()) if inputs else None


def _counts(root, goals, targets, items, held, integrity):
    # Same scope as proofIndex: shared children once, no retired branches,
    # directory nodes, definitions or synthetic counterproofs in the tally.
    results = {item["goal"]: item["status"] for item in items}
    todo, seen, counts = list(results) or [root], set(), Counter()
    while todo:
        key = todo.pop()
        if key in seen or key not in goals or targets.get(key, {}).get("refutes"):
            continue
        seen.add(key)
        goal = goals[key]
        todo.extend(goal.get("children", []))
        if goal.get("kind") == "group":
            continue
        if goal.get("kind") == "definition":
            counts["definitions"] += 1
        else:
            counts[verdict(key, goals, targets, results.get(key), held, integrity)] += 1
    return {key: counts[key] for key in ("proved", "conditional", "refuted", "pending", "definitions")}


def _sources(home, folder, plan, roots, goals, checkpoint):
    """Pin each exported file to the verification snapshot. A dependency-only
    workspace may instead have been recorded in the final run checkpoint."""
    entries = {}
    if isinstance(checkpoint, str) and _HEX.fullmatch(checkpoint):
        data = _bytes(home / "checkpoints" / folder.name / checkpoint / "manifest.json")
        manifest = _json(data)
        if (
            _digest(data) == checkpoint
            and manifest.get("id") == folder.name
            and manifest.get("state") == "completed"
        ):
            entries = manifest.get("entries", {})
            for header in ("project/" + META, "project/" + plan):
                if header in entries and _digest(_bytes(folder / header)) != entries[header]:
                    raise RunError("项目计划与检查点不符")
    bound = {g["proof"].split("#")[0] for g in goals.values() if g.get("proof")}
    todo, seen, result = list(bound), set(), {}
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        root = roots[name]
        if name in bound:
            files = _manifest(root)
        else:
            prefix = root.relative_to(folder).as_posix() + "/"
            files = {key[len(prefix) :]: val for key, val in entries.items() if key.startswith(prefix)}
            if not files:
                raise _UnsupportedDependency("缺少本地依赖的核验快照，仅可导出报告")
        if not ("lakefile.toml" in files or "lakefile.lean" in files):
            raise RunError("缺少 Lake 工程核验快照")
        if any((root / f).exists() and f not in files for f in LAKE_FILES):
            raise RunError("Lake 配置有变更")
        if any(p.relative_to(root).as_posix() not in files for p in _files(root)):
            raise RunError("Lean 文件有变更")
        config = {}
        for file, digest in files.items():
            if file not in LAKE_FILES and not file.endswith(".lean"):
                continue
            if not _safe_name(file) or not _HEX.fullmatch(digest):
                raise RunError("无效的交付文件")
            path = root / file
            if entries.get(path.relative_to(folder).as_posix(), digest) != digest:
                raise RunError("交付文件与检查点不符")
            if file in LAKE_FILES or name not in bound:
                data = _bytes(path)
                if not data or _digest(data) != digest:
                    raise RunError("工程依赖有变更")
                if file in LAKE_FILES:
                    config[file] = data
            result[name + "/" + file] = (path, digest)
        for relative in _dependencies(config):
            other = Path(os.path.normpath(Path(name) / relative)).as_posix()
            if other not in roots or (root / relative).resolve() != roots[other]:
                raise RunError("缺少已核验的本地依赖")
            todo.append(other)
    return result


def _negative_signatures(report, goals, meta, roots, run):
    """Bind the negated declaration to the actual verified source, not to an Owner note."""
    from .delivery_tools import proof_calls
    from .scope import recorded_negation

    records = proof_calls(roots, run)
    targets = meta.get("targets", {})
    signatures = {}
    for item in report["items"]:
        if item["status"] != "refuted":
            continue
        key = item["goal"]
        proof = item.get("evidence") or {}
        target = targets.get(key + "-refutation", {})
        ref = goals.get(key + "-refutation", {}).get("proof")
        record = records.get(ref)
        if (
            not record
            or not isinstance(proof, dict)
            or not recorded_negation(goals, key, targets)
            or item.get("statement") != goals[key]["statement"]
            or proof.get("proof") != ref
            or proof.get("refutes") != key
            or proof.get("decl") != target["decl"]
            or record["decl"] != target["decl"]
            or record["file"] != target["file"]
            or record.get("passed") is not True
            or not _safe_name(record["file"])
        ):
            raise RunError("否定命题与核验记录不符")
        root = roots[target["workspace"]]
        source = _bytes(root / record["file"])
        if not source or _digest(source) != _manifest(root).get(record["file"]):
            raise RunError("交付文件已变化，请先检查工程")
        signatures[key] = _signature(source.decode("utf8"), record["decl"])
    return signatures


def _citation_index(home, folder, goals, roots, selected):
    """Rebuild from the project's manual links. Only opaque choices cross the trust boundary."""
    from .references import _card, _hash

    path = folder / "references.sqlite3"
    options = {}
    if path.is_file():
        check_database(path, "资料索引不可用", create=False)
        reachable = set()
        for goal in roots:
            if goal in goals and goal not in reachable:
                reachable.add(goal)
                roots.extend(goals[goal].get("children", []))
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
            db.row_factory = sqlite3.Row
            db.execute("PRAGMA trusted_schema=OFF")
            db.execute("BEGIN")
            for (key,) in db.execute("SELECT DISTINCT doc FROM cites WHERE actor='user' ORDER BY doc"):
                doc = _card(db, key)
                title = _visible(doc["title"], 240)
                versions = {}
                for file in doc["files"]:
                    versions.setdefault(file["digest"], []).append(file)
                lengths = {}
                for cite in doc["citations"]:
                    goal, digest = cite["goal"], cite["digest"]
                    if cite["actor"] != "user" or goal not in reachable or digest not in versions:
                        continue
                    start = cite["line"]
                    end = cite.get("end") or start
                    if type(start) is not int or type(end) is not int or not 1 <= start <= end:
                        continue
                    files = versions[digest]
                    source = _visible(doc.get("arxiv") or doc.get("doi") or files[0]["fmt"].upper())
                    if len(doc["files"]) > 1:
                        # A text-only citation cannot pick between two scans with identical text.
                        name = files[0].get("label", files[0]["name"]) if len(files) == 1 else "共享文本"
                        source += " · " + _visible(name, 300)
                    row = dict(goal=goal, title=title, source=source, start=start, end=end)
                    token = _hash(encode([folder.name, key, digest, goals[goal].get("statement"), row]))
                    if not selected:
                        options[token] = dict(row, token=token)
                    elif token in selected:
                        if digest not in lengths:
                            text = db.execute(
                                "SELECT content FROM files WHERE doc=? AND digest=?", (key, digest)
                            ).fetchone()[0]
                            lengths[digest] = len(text.splitlines()) if _hash(text) == digest else 0
                        if end <= lengths[digest]:
                            options[token] = row
    if selected and selected != options.keys():
        raise RunError("关联资料已变化，请重新选择")
    return list(options.values())


def _visible_note(value, limit):
    if not isinstance(value, str):
        return ""
    # _visible replaces the last character with an ellipsis when clipping.
    if len(value) > limit:
        start = value.rfind("[[", 0, limit)
        if start >= 0 and value.startswith(("[[claim:", "[[project:"), start):
            if value.find("]]", start, limit - 1) < 0:
                limit = start + 1
    return _visible(value, limit)


def _claim_labels(home, folder, goals, included, note, citations):
    # Resolve only the selected targets, using the same split order as the panel.
    from .tex_report import note_claims

    links = set(note_claims(note, folder.name)) if note else set()
    cited = {r["goal"] for r in citations}
    if not links and not cited:
        return {}
    view = claim_index(home, folder.name, include_dependencies=False)
    titles = {i["goal"]: i.get("short_name") for i in (view.get("scope") or {}).get("items", [])}
    labels, linked = {}, {}
    for key, node in view["goals"].items():
        number = node.get("display_id")
        referenced = key in included and (key in links or number in links)
        if not number or not (key in cited or referenced):
            continue
        title = titles.get(key) or goals[key].get("short_name")
        if not title:
            words = re.sub(r"([a-z])([A-Z])", r"\1 \2", re.sub(r"[_.-]+", " ", key)).strip()
            title = words[:1].upper() + words[1:]
        labels[key] = f"{number} {_visible(title, 160)}".strip()
        if referenced:
            linked[key] = labels[key]
    for row in citations:
        if row["goal"] in labels:
            row["claim_label"] = labels[row["goal"]]
    return linked


def _inspect(home, run_id, *, evidence_only=False, document=False, citations=None, exporting=False):
    home = home_path(home)
    with _read(home, run_id) as (folder, db, row):
        config, state = _json(row.get("config")), row["state"]
        slots = config.get("max_agents", 4)
        result = dict(
            _summary(row),
            max_agents=slots,
            strategy=config.get("strategy", "hierarchical"),
            mode=effective_mode(config.get("mode"), state),
        )
        result.pop("statement", None)
        revision = config.get("revision")
        if type(revision) is int and revision > 1:
            result["revision"] = revision
        try:
            created = datetime.fromisoformat(result.get("created") or "")
            if created.tzinfo:
                local = created.astimezone().isoformat(" ", timespec="seconds")
                result["created_local"] = local[:19] + " UTC" + local[19:]
        except (TypeError, ValueError, OverflowError, OSError):
            pass
        if not evidence_only:
            held = _conditional_results(db)
            result.update(_metrics(db, state, slots))
            charged = config.get("charged_turns")
            result["charged_calls"] = charged if type(charged) is int and charged >= 0 else None
            if config.get("duplicated_from") or config.get("restored_from"):
                totals, parts = usage_segments(db, run_id, config)
                if len(parts) > 1:
                    own = parts[-1]
                    result["fork"] = dict(
                        source=parts[-2]["id"],
                        inherited_turns=totals["turns"] - own["turns"],
                        inherited_tokens=totals["tokens"] - own["tokens"],
                        turns=own["turns"],
                        tokens=own["tokens"],
                    )
                    if totals["partial"]:
                        result["fork"]["partial"] = True
                else:
                    result["fork"] = dict(uncertain=True)
            meter = config.get("meter") or {}
            if "api_cents" in meter:
                result.update(
                    api_cents=_number(meter["api_cents"]), api_incomplete=bool(meter.get("api_incomplete"))
                )
            _usage_scope(db, result, meter)
        latest = db.execute(
            "SELECT data FROM events WHERE kind='checkpoint' ORDER BY id DESC LIMIT 1"
        ).fetchone()
        scope = _commission(db)
        public_note, drafts = {}, {}
        if not evidence_only and state == "completed":
            recent = db.execute(
                "SELECT kind,data FROM events WHERE kind IN ('delivery_note','start') ORDER BY id DESC LIMIT 1"
            ).fetchone()
            if recent and recent[0] == "delivery_note":
                public_note = _json(recent[1])
        elif not evidence_only and state in ("blocked", "paused", "failed"):
            from .revisions import draft_status

            drafts = draft_status(db)
    meta, goals, roots = _layout(folder, config)
    path = _primary(meta, roots)
    delivery = _bytes(folder / "delivery.json")
    report = _json(delivery)
    # Bind the export dialog to this project's exact delivery, including
    # partial reports without a final acceptance fingerprint.
    if not evidence_only:
        stamp = _json(latest[0]).get("checkpoint") if latest else None
        result["delivery_fingerprint"] = _digest(
            encode([run_id, state, revision or 1, stamp, _digest(delivery or b"")]).encode()
        )
    if (
        state in LIVE
        or report.get("id") != run_id
        or report.get("state") != state
        or not _same_delivery_stop(row, report)
        or not isinstance(report.get("items"), list)
        or not isinstance(report.get("counts"), dict)
        or not all(
            isinstance(item, dict)
            and isinstance(item.get("goal"), str)
            and isinstance(item.get("status"), str)
            for item in report["items"]
        )
    ):
        report = {}
    items = report.get("items", [])
    files, integrity, export_error = {}, None, None
    if state == "completed":
        if report.get("accepted") is not True or not items:
            integrity = "missing"
            export_error = "缺少完整的验收记录，仅可导出报告"
        elif (
            not delivery_current(folder, config, meta, scope)
            or not _matches_commission(report, scope)
            or any(
                item["status"] != "proved"
                or item["goal"] not in goals
                or item.get("statement") != goals[item["goal"]].get("statement")
                or not goals[item["goal"]].get("proof")
                or (item.get("evidence") or {}).get("proof") != goals[item["goal"]]["proof"]
                for item in items
            )
        ):
            integrity = "changed"
            export_error = "工程与验收记录不符，仅可导出报告"
        else:
            try:
                files = _sources(
                    home,
                    folder,
                    config["plan"],
                    roots,
                    goals,
                    _json(latest[0]).get("checkpoint") if latest else None,
                )
            except _UnsupportedDependency as exc:
                export_error = str(exc)
            except (KeyError, ValueError, OSError, TypeError, RunError, ProofError):
                integrity = "changed"
                export_error = "工程依赖与验收记录不符，仅可导出报告"
    else:
        export_error = "尚未通过整体验收，仅可导出阶段报告"
    if evidence_only:
        return (path if files else None), files
    negative = {}
    if state in ("blocked", "paused") and any(item["status"] == "refuted" for item in items):
        try:
            if not _matches_commission(report, scope):
                raise RunError("交付范围不符")
            negative = _negative_signatures(report, goals, meta, roots, run_id)
        except (KeyError, ValueError, TypeError, OSError, RunError, ProofError):
            integrity = "changed"
            export_error = "否定命题与核验记录不符，请复核"
        if (
            negative
            and report.get("all_answered")
            and all(i["status"] in ("proved", "refuted") for i in items)
        ):
            result["verdict"] = "refuted"
            export_error = "原目标未通过整体验收，否定命题已核验，可导出数学报告"
            if document and report.get("note"):
                result["counterexample_note"] = _visible_note(report["note"], 800)
    if not evidence_only and not integrity and state == "completed" and files:
        if (
            report.get("note")
            and report.get("fingerprint")
            and public_note.get("fingerprint") == report["fingerprint"]
            and public_note.get("counts") == report.get("counts")
            and public_note.get("text") == report.get("note")
        ):
            result["proof_note"] = _visible_note(report["note"], 16000 if document or exporting else 1600)
        if (document or exporting) and config.get("preset"):
            from .monitor_library import preset_sources
            from .delivery_tools import proof_calls

            pins = {
                (ws, decl): pin for (ws, _, decl), pin in preset_sources(home, config, meta, roots).items()
            }
            records = proof_calls(roots, run_id) if pins else {}
            for item in items:
                ev = item.get("evidence") or {}
                ref = ev.get("proof", "")
                record = records.get(ref, {})
                if record.get("decl") != ev.get("decl"):
                    continue
                for decl, signature in (record.get("external_refs") or {}).items():
                    pin = pins.get((ref.partition("#")[0], decl))
                    if pin and signature:
                        item.setdefault("preset_calls", []).append(
                            f"{_visible(decl)} · {_visible(pin['name'])} v{pin['version']}"
                        )
    elif not integrity and state in ("paused", "blocked", "failed") and not result.get("verdict"):
        cap = config.get("max_turns")
        used = (config.get("meter") or {}).get("turns")
        reason = {"paused": "项目已暂停", "blocked": "仍有未完成的证明或委托要求", "failed": "运行中断"}[
            state
        ]
        # Meter totals alone cannot explain a manual pause or an unrelated failure.
        # Old blocked reports may lack a stop detail. Preserve their original fallback.
        detail = str(row.get("detail") or "")
        turn_stop = detail.startswith("本轮已用完 ") or (state == "blocked" and not detail)
        if turn_stop and type(cap) is int and cap > 0 and type(used) is int and used >= cap:
            reason = f"已用完请求预算 {used}/{cap}"
        elif result.get("budget_paused"):
            reason = "预算或订阅额度限制"
        elif state == "blocked" and any(
            x in (row.get("detail") or "") for x in ("核验未通过", "核验失败", "验收未通过")
        ):
            reason = "核验未通过，保留已完成的步骤"
        result["stop_reason"] = reason
    if not integrity and report.get("reuse") and isinstance(report["reuse"], list):
        result["reuse"] = [
            {key: _visible(check.get(key)) for key in ("goal", "decl", "mode", "usage")}
            for check in report["reuse"]
            if isinstance(check, dict)
        ]
    if not integrity and report.get("reuse_error"):
        result["reuse_error"] = _visible(report["reuse_error"])
    profile = _json(_bytes(folder / "profile.json"))
    resources = (
        profile.get("resources")
        if isinstance(profile.get("run"), dict) and profile["run"].get("id") == run_id
        else {}
    )
    if not isinstance(resources, dict):
        resources = {}
    rss = _number(resources.get("peak_rss_kib"))
    request = config.get("request") or goals.get(row["goal"], {}).get("statement")
    question = [request, (config.get("document") or {}).get("sha256")]
    if scope and (not items or integrity and not _matches_commission(report, scope)):
        items = [
            dict(
                item,
                status="proved" if not integrity and goals.get(item["goal"], {}).get("proof") else "pending",
            )
            for item in _json(scope[0]).get("scope", {}).get("items", [])
            if isinstance(item, dict) and isinstance(item.get("goal"), str)
        ]
    if drafts and result.get("stop_reason"):
        for item in items:
            key = item["goal"]
            if key in drafts and item.get("status") not in ("proved", "refuted") and key in goals:
                version, status = drafts[key]
                if status != "accepted":
                    item["draft_note"] = f"草稿 v{version} · " + (
                        "核验未通过" if status == "rejected" else "尚未通过正式核验"
                    )
    from .source import paper_claims

    pinned = _json(scope[0]).get("scope", {}) if scope else {}
    paper = paper_claims(folder, pinned.get("document"), pinned.get("items", []))
    for item in items:
        item.pop("paper", None)
        if item["goal"] in paper:
            item["paper"] = paper[item["goal"]]
        route = _route(goals.get(item["goal"], {}))
        item["via"] = route.get("via")
        item["steps"] = route.get("steps", [])
    if citations is not None:
        try:
            result["citations"] = _citation_index(home, folder, goals, [i["goal"] for i in items], citations)
        except (sqlite3.Error, OSError, KeyError, ValueError, RunError) as exc:
            if citations:
                raise RunError("关联资料已变化，请重新选择") from exc
            # Broken optional metadata must not block a normal report or project download.
            result["citations_unavailable"] = True
    result.update(
        workspace=str(path) if path else None,
        entry=next((w for w in roots if roots[w] == path), None),
        size_bytes=_size(folder),
        accepted=state == "completed" and not integrity,
        integrity=integrity,
        targets=len(items),
        can_export=bool(files),
        export_error=export_error,
        peak_rss_bytes=rss * 1024 if rss is not None else None,
        cpu_s=_number(resources.get("observed_cpu_s")),
        question_key=_digest(json.dumps(question).encode()) if request else None,
        environment_key=_environment_key(roots),
        **_counts(row["goal"], goals, meta.get("targets", {}), items, held, integrity),
    )
    if document:
        # Only include public mathematical content from the selected scope.
        # No Owner handoff, original attachments, model logs or local paths.
        selected = _json(scope[0]).get("scope", {}) if scope else report.get("scope") or {}
        result["assumptions"] = _statement(selected.get("assumptions"))
        result["toolchain"] = None
        if path:
            toolchain = _bytes(path / "lean-toolchain")
            if toolchain:
                result["toolchain"] = _visible(toolchain.decode("utf8", "replace").strip(), 100)
        branches = {}
        todo = [item["goal"] for item in items]
        root_ids = {i["goal"]: i.get("status") for i in items}
        for key in todo:
            if key in branches or key not in goals:
                continue
            goal = goals[key]
            target = meta.get("targets", {}).get(key, {})
            children = [child for child in goal.get("children", []) if child in goals]
            todo.extend(children)
            status = (
                "review"
                if integrity
                else verdict(key, goals, meta.get("targets", {}), root_ids.get(key), held, integrity)
            )
            # Extract formal statements only from the checked source bytes,
            # never from a draft or a declaration supplied by the model.
            signature = negative.get(key)
            if key in root_ids and files:
                record = files.get(str(target.get("workspace")) + "/" + str(target.get("file")))
                if record:
                    raw = _bytes(record[0])
                    if _digest(raw) != record[1]:
                        raise RunError("交付文件已变化，请先检查工程")
                    signature = _signature(raw.decode("utf8"), target.get("decl"))
            branches[key] = dict(
                statement=_statement(goal.get("statement")),
                status=status,
                signature=signature,
                kind=goal.get("kind"),
                declaration=_visible(target.get("decl")),
                via=_visible(goal.get("via")),
                steps=_route(goal).get("steps", []),
                children=children,
            )
        result["branches"] = branches
    cites = result.get("citations", [])
    note = (result.get("proof_note") or result.get("counterexample_note")) if document or exporting else None
    if cites or note:
        included = branches.keys() if document else {i["goal"] for i in items}
        try:
            labels = _claim_labels(home, folder, goals, included, note, cites)
        except (sqlite3.Error, OSError, KeyError, ValueError, RunError) as exc:
            if citations:
                raise RunError("关联资料已变化，请重新选择") from exc
        else:
            if labels:
                result["note_labels"] = labels
    return result, items, files


def summary(home, run_id, *, with_citations=False):
    return _inspect(home, run_id, citations=set() if with_citations else None)[0]


def verified_sources(home, run_id):
    """Reusable only if the caller rechecks the digest when copying each file."""
    return _inspect(home, run_id, evidence_only=True)


def _reports(result, items, *, document=False):
    # Re-render a small allowlist. The CLI report also contains absolute
    # paths, an Owner handoff and unredacted request text.
    summary = {
        k: v
        for k, v in result.items()
        if k not in ("workspace", "question_key", "environment_key", "archived", "favorite", "branches")
    }
    _, label = delivery_status(result)
    rows = []
    lines = [
        f"# {summary.get('title') or 'Tenon'} 交付报告",
        "",
        f"**{label}**　`{result['id']}`",
        *([f"创建于 {result['created_local']}"] if result.get("created_local") else []),
        "",
        "核验范围为 Lean 代码与证明依赖，原文对应关系需另行确认。",
    ]
    if result.get("integrity") and result.get("export_error"):
        lines += ["", result["export_error"]]
    if result.get("stop_reason"):
        lines += ["", result["stop_reason"]]
    anchors = {}
    if result.get("proof_note") and not document:
        from .tex_report import render_note

        labels = result.get("note_labels", {})
        anchors = {row["goal"]: str(i) for i, row in enumerate(items, 1) if row["goal"] in labels}
        note = render_note(result["proof_note"], result["id"], anchors, labels, markdown=True)
        lines += ["", "## 交付说明", "", note]
    if result.get("reuse"):
        lines += ["", "## 旧证明复用", ""]
        modes = {
            "prefer": "优先复用",
            "required": "必须复用",
            "direct": "必须直接调用",
            "exclude": "禁止复用",
        }
        used = {"direct": "直接调用", "indirect": "间接调用", "unused": "未调用"}
        for check in result["reuse"]:
            lines.append(
                f"- `{check['decl']}`　{modes.get(check['mode'], '')} · {used.get(check['usage'], '待核对')}"
            )
    if result.get("reuse_error"):
        lines += ["", result["reuse_error"]]
    lines += ["", "## 目标与依赖", ""]
    names = {"proved": "已证明", "refuted": "已证伪", "blocked": "受阻", "pending": "未完成"}
    for item in items:
        status = item["status"] if not result["integrity"] else "review"
        evidence = item.get("evidence") or {}
        file, root = evidence.get("file"), str(evidence.get("proof")).partition("#")[0]
        if _safe_name(root) and _safe_name(file):
            file = root + "/" + file
        entry = dict(
            goal=_visible(item["goal"]),
            statement=_statement(item.get("statement")),
            via=item["via"],
            steps=item["steps"],
            source=_origin(item.get("source")),
            status=status,
            reason=_visible(item.get("reason")),
            draft_note=item.get("draft_note"),
            preset_calls=item.get("preset_calls", []),
            declaration=_visible(evidence.get("decl")),
            file=file if _safe_name(file) else None,
            calls=[_visible(d) for d in evidence.get("calls", []) if isinstance(d, str)],
            dependencies=[
                _visible(d["decl"])
                for d in evidence.get("dependencies", [])
                if isinstance(d, dict) and isinstance(d.get("decl"), str)
            ],
        )
        signature = (result.get("branches") or {}).get(item["goal"], {}).get("signature")
        if signature:
            match = re.search(r"(?:对应\s*Lean\s*定理为\s*)?\x60([^\x60]+)\x60[。.]?\s*$", entry["statement"])
            if match and match[1].split() == signature.split():
                entry["statement"] = entry["statement"][: match.start()].strip() or "见下文形式化声明"
        tag = paper_id(item)
        if tag:
            entry["display_id"] = tag
        rows.append(entry)
        target = anchors.get(item["goal"])
        anchor = f'<a id="node{target}"></a>' if target else ""
        lines.append(
            f"- {anchor}**{tag + ' · ' if tag else ''}{names.get(status, '待复核')}**　{entry['statement']}"
        )
        for key, title in (
            ("source", "原文"),
            ("via", "原证明路线"),
            ("steps", "路线步骤"),
            ("declaration", "声明"),
            ("file", "文件"),
            ("calls", "直接调用"),
            ("preset_calls", "实际调用的预设声明"),
            ("draft_note", "已有草稿"),
            ("dependencies", "依赖声明"),
            ("reason", "原因"),
        ):
            value = entry[key]
            if key == "steps":
                for index, step in enumerate(value, 1):
                    lines.append(f"    {index}. {step}")
            elif value:
                lines.append(f"  - {title}　{'、'.join(value) if isinstance(value, list) else value}")
    if not rows:
        lines.append("尚无可读取的目标清单。")
    if result.get("citations"):
        lines += ["", "## 关联资料索引", ""]
        for cite in result["citations"]:
            end = "" if cite["start"] == cite["end"] else "–" + str(cite["end"])
            label = " · ".join([cite.get("claim_label") or cite["goal"], cite["title"], cite["source"]])
            label = re.sub(r"([\\\x60*_{}\[\]()<>!|#])", r"\\\1", " ".join(label.split()))
            lines.append(f"- {label} · 第 {cite['start']}{end} 行")
    lines += ["", "## 运行记录", "", "| 指标 | 数值 |", "| --- | ---: |"]
    for key, title in (
        ("targets", "委托目标"),
        ("proved", "已证明命题"),
        ("conditional", "条件证明"),
        ("refuted", "已证伪"),
        ("pending", "未证明"),
        ("definitions", "定义"),
        ("project_blocks", "项目受阻"),
        ("issues", "目标问题记录"),
        ("budget_stops", "预算暂停"),
        ("quota_stops", "额度读取失败"),
        ("replans", "重规划次数"),
        ("active_s", "运行时长（秒）"),
        ("elapsed_s", "总跨度（秒）"),
        ("setup_s", "工程准备（秒）"),
        ("paused_s", "中断间隔（秒）"),
        ("calls", "请求尝试（已记录）"),
        ("peak_agents", "峰值并发"),
        ("occupancy_pct", "模型占用率（%）"),
        ("tokens", "已记录 Token 明细"),
        ("cache_hit_pct", "输入缓存命中率（%）"),
        ("standard_credits", "标准点数估算"),
        ("lean_s", "Lean 检查槽占用（秒）"),
        ("lean_wait_s", "Lean 检查等待（秒）"),
        ("verify_s", "提交与正式核验（秒）"),
        ("peak_rss_bytes", "峰值内存（字节）"),
        ("cpu_s", "CPU 时间（秒）"),
    ):
        lines.append(f"| {title} | {summary[key] if summary[key] is not None else '未记录'} |")
    if summary.get("api_cents") is not None:
        amount = "记录不完整" if summary.get("api_incomplete") else f"{summary['api_cents'] / 100:.5f}"
        lines.append(f"| 累计 API 预估费用（元） | {amount} |")
    if note := cumulative_usage(summary):
        lines += ["", note]
    if note := fork_usage(summary.get("fork")):
        lines += ["", note]
    lines += ["", "检查、等待和核验分别按任务累计，并行时会有重叠。标准点数仅供比较。"]
    if summary["partial"]:
        lines.append("本项目的模型用量明细不完整。")
    if summary["can_export"]:
        lines += [
            "",
            "## 本地复验",
            "",
            f"在解压的工程中，进入 `{summary['entry']}` 目录，"
            "使用 `lean-toolchain` 指定的工具链运行 `lake build`。首次构建可能需要下载锁定版本的依赖。"
            "构建只检查 Lean 工程，Tenon 的验收记录保留在原项目中。",
        ]
    data = dict(summary, items=rows)
    if document:
        return data
    return {
        "delivery.md": "\n".join(lines) + "\n",
        "delivery.json": json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False),
    }


def export(home, run_id, kind, *, citations=None, expected_revision=None, expected_fingerprint=None):
    output = kind.removesuffix("-stats")
    document = output in ("pdf", "tex", "full")
    if not document and kind not in ("project", "readable", "report", "bundle"):
        raise RunError("请选择导出内容")
    if citations is not None and (
        not isinstance(citations, list)
        or not citations
        or output in ("project", "readable")
        or not all(isinstance(k, str) and _HEX.fullmatch(k) for k in citations)
    ):
        raise RunError("请选择有效的关联资料")
    result, items, files = _inspect(
        home,
        run_id,
        document=document,
        citations=set(citations) if citations else None,
        exporting=output in ("report", "bundle"),
    )
    if (expected_revision is not None or expected_fingerprint is not None) and (
        type(expected_revision) is not int
        or expected_revision != result.get("revision", 1)
        or expected_fingerprint != result["delivery_fingerprint"]
    ):
        raise RunError("交付内容已变化，请重新打开导出")
    if output in ("project", "readable", "bundle", "full") and not result["can_export"]:
        raise RunError(result["export_error"])
    if kind == "readable":
        from .readable_export import project

        try:
            return project(home_path(home), run_id, result["entry"], files)
        except (ValueError, KeyError, OSError, TypeError, ProofError) as exc:
            raise RunError("工程整理核验失败，请检查依赖或导出原始工程") from exc
    reports = {}
    if kind != "project":
        branches = result.get("branches", {})
        if document:
            from .tex_report import render

            data = _reports(result, items, document=True)
            content = render(data, branches, stats=kind.endswith("-stats"), source=output == "tex")
            if output != "full":
                stage, _ = delivery_status(result)
                version = f"-v{result['revision']}" if "revision" in result else ""
                return f"tenon-{run_id}{version}-{stage}.{output}", content["delivery." + output]
            reports["delivery.json"] = json.dumps(data, ensure_ascii=False, indent=2, allow_nan=False)
            reports.update(content)
        else:
            reports = _reports(result, items)
    archive = BytesIO()
    with ZipFile(archive, "w", ZIP_DEFLATED) as out:
        for name, text in reports.items():
            out.writestr(name, text)
        if kind != "report":
            for name, (path, expected) in sorted(files.items()):
                data = _bytes(path)
                if not data or _digest(data) != expected:
                    raise RunError("交付文件已变化，请先检查工程")
                text = data.decode("utf-8")
                if not _public(text) or re.search(r"https?://[^\s/]+@", text):
                    raise RunError("源码或配置中含敏感信息或本机路径，请先检查工程")
                out.writestr(name, data)
    return f"tenon-{run_id}-{kind}.zip", archive.getvalue()
