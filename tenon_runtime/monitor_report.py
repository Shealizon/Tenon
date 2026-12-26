"""Read-only project summaries and portable, source-only delivery archives.

Use the monitor's evidence and byte readers. Never start a proof session, recover
a transaction, copy the working directory wholesale or execute a Lake file here.
"""

from collections import Counter
from io import BytesIO
import json
import math
import os
from pathlib import Path
import re
from zipfile import ZIP_DEFLATED, ZipFile

from .graph import verdict
from .monitor_data import (
    _commission,
    _conditional_results,
    _json,
    _matches_commission,
    _origin,
    _read,
    _signature,
    _statement,
    _summary,
    _visible,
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
from .report import model_stats
from .scheduling import effective_mode
from .state import LIVE, RunError, home_path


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
    for row in db.execute("""SELECT kind,data FROM events WHERE kind IN
                          ('tool_call','batch_checked','issue_opened','issue_resolved','replanned')"""):
        if row["kind"] not in ("tool_call", "batch_checked"):
            if row["kind"] != "issue_resolved" or _json(row["data"]).get("action") == "verified":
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
        by_role=perf.get("by_role", {}),
        peak_agents=stats["peak_agents"],
        issues=changes["issue_opened"],
        resolved=changes["issue_resolved"],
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
        partial=usage.get("partial", True),
    )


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


def _manifest(root, first=False):
    log = root / ".tenon/operations.jsonl"
    if first:
        stamp = _stamp(log, limit=None)
        if not stamp:
            return {}
        with _checked_file(log, stamp) as stream:
            key = _json(stream.readline(1024 * 1024)).get("snapshot")
    else:
        _, key = _ledger(log)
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


def _inspect(home, run_id, *, evidence_only=False, document=False):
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
        if not evidence_only:
            held = _conditional_results(db)
            result.update(_metrics(db, state, slots))
            meter = config.get("meter") or {}
            if "api_cents" in meter:
                result.update(
                    api_cents=_number(meter["api_cents"]), api_incomplete=bool(meter.get("api_incomplete"))
                )
            if result["tokens"] is None and _number(meter.get("tokens")):
                result["tokens"] = meter["tokens"]
        latest = db.execute(
            "SELECT data FROM events WHERE kind='checkpoint' ORDER BY id DESC LIMIT 1"
        ).fetchone()
        scope = _commission(db)
    meta, goals, roots = _layout(folder, config)
    path = _primary(meta, roots)
    report = _json(_bytes(folder / "delivery.json"))
    if (
        state in LIVE
        or report.get("id") != run_id
        or report.get("state") != state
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
    for item in items:
        item["via"] = _visible(goals.get(item["goal"], {}).get("via"))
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
            signature = None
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
                children=children,
            )
        result["branches"] = branches
    return result, items, files


def summary(home, run_id):
    return _inspect(home, run_id)[0]


def verified_sources(home, run_id):
    """Reusable only if the caller rechecks the digest when copying each file."""
    return _inspect(home, run_id, evidence_only=True)


def _reports(result, items, *, document=False):
    # Re-render a small allowlist. The CLI report also contains absolute
    # paths, an Owner handoff and unredacted request text.
    summary = {
        k: v
        for k, v in result.items()
        if k not in ("workspace", "question_key", "environment_key", "archived", "favorite")
    }
    label = (
        "当前工程待复核"
        if result["integrity"]
        else "已通过 Lean 核验"
        if result["accepted"]
        else "阶段记录 · 整体验收未通过"
    )
    rows = []
    lines = [
        f"# {summary.get('title') or 'Tenon'} 交付报告",
        "",
        f"**{label}**　`{result['id']}`",
        "",
        "核验范围为 Lean 代码与证明依赖，原文对应关系需另行确认。",
    ]
    if result["export_error"]:
        lines += ["", result["export_error"]]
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
            source=_origin(item.get("source")),
            status=status,
            reason=_visible(item.get("reason")),
            declaration=_visible(evidence.get("decl")),
            file=file if _safe_name(file) else None,
            calls=[_visible(d) for d in evidence.get("calls", []) if isinstance(d, str)],
            dependencies=[
                _visible(d["decl"])
                for d in evidence.get("dependencies", [])
                if isinstance(d, dict) and isinstance(d.get("decl"), str)
            ],
        )
        rows.append(entry)
        lines.append(f"- **{names.get(status, '待复核')}**　{entry['statement']}")
        for key, title in (
            ("source", "原文"),
            ("via", "证明路线"),
            ("declaration", "声明"),
            ("file", "文件"),
            ("calls", "直接调用"),
            ("dependencies", "依赖声明"),
            ("reason", "原因"),
        ):
            value = entry[key]
            if value:
                lines.append(f"  - {title}　{'、'.join(value) if isinstance(value, list) else value}")
    if not rows:
        lines.append("尚无可读取的目标清单。")
    lines += ["", "## 运行记录", "", "| 指标 | 数值 |", "| --- | ---: |"]
    for key, title in (
        ("targets", "委托目标"),
        ("proved", "已证明命题"),
        ("conditional", "条件证明"),
        ("refuted", "已证伪"),
        ("pending", "未证明"),
        ("definitions", "定义"),
        ("issues", "记录受阻"),
        ("resolved", "已处理受阻"),
        ("replans", "重新规划"),
        ("active_s", "运行时长（秒）"),
        ("elapsed_s", "总跨度（秒）"),
        ("setup_s", "工程准备（秒）"),
        ("paused_s", "中断间隔（秒）"),
        ("calls", "模型请求"),
        ("peak_agents", "峰值并发"),
        ("occupancy_pct", "模型占用率（%）"),
        ("tokens", "Token 总量"),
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
        lines.append(f"| API 预估费用（元） | {amount} |")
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


def export(home, run_id, kind):
    output = kind.removesuffix("-stats")
    document = output in ("pdf", "tex", "full")
    if not document and kind not in ("project", "readable", "report", "bundle"):
        raise RunError("请选择导出内容")
    result, items, files = _inspect(home, run_id, document=document)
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
        branches = result.pop("branches", {})
        if document:
            from .tex_report import render

            data = _reports(result, items, document=True)
            content = render(data, branches, stats=kind.endswith("-stats"), source=output == "tex")
            if output != "full":
                return f"tenon-{run_id}.{output}", content["delivery." + output]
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
