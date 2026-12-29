"""Bounded, model-facing proof views. The ledger and Lean always use originals."""

import hashlib
from os.path import commonprefix
import re

from .declarations import module_name
from .state import RunError, encode


def bundled(draft):
    return any(draft.get(k) for k in ("parts", "modules", "reuse"))


def patchable(draft):
    if not (
        draft and draft.get("revision") and draft.get("base")
        and not any(draft.get(k) for k in ("stale", "deferred", "unavailable_reuse"))
        and len(draft.get("proof", "")) >= 2000
    ):
        return False
    if not bundled(draft):
        return True
    # Only native full views, never a page, projection or incomplete helper.
    if not draft.get("task") or not draft.get("author") or not draft.get("text"):
        return False
    parts = draft.get("parts", [])
    modules = draft.get("modules", [])
    reuse = draft.get("reuse", [])
    if not all(isinstance(items, list) for items in (parts, modules, reuse)):
        return False
    if not all(
        isinstance(p, dict) and isinstance(p.get("decl"), str) and p["decl"]
        and isinstance(p.get("body"), str) and p["body"].strip()
        for p in parts
    ):
        return False
    names = {part["decl"] for part in parts}
    return (
        len(names) == len(parts)
        and all(isinstance(m, dict) and isinstance(m.get("decl"), str) and m["decl"] in names for m in modules)
        and all(isinstance(name, str) and name for name in reuse)
    )


def foreign_bundle(draft, agent):
    return bool(
        draft
        and draft.get("revision")
        and draft.get("base")
        and draft.get("author")
        and draft["author"] != agent
        and (draft.get("parts") or draft.get("reuse"))
        and not draft.get("stale")
        and not draft.get("deferred")
        and not draft.get("unavailable_reuse")
        and draft.get("proof", "").strip()
    )


def can_keep_body(draft):
    """Only a stale, complete single-body view can be re-saved verbatim."""
    return bool(
        draft
        and draft.get("stale")
        and draft.get("task")
        and draft.get("base")
        and draft.get("revision")
        and not any(draft.get(k) for k in ("parts", "modules", "reuse", "deferred", "unavailable_reuse"))
        and len(draft.get("proof", "")) >= 2000
        and draft["proof"].strip()
    )


def _match_view(draft, revision, base):
    if (
        type(revision) is not int or revision != draft.get("revision")
        or not base or base != draft.get("base")
    ):
        raise RunError("草稿版本或输入已变化，请重新 proof.read 核对。")


def keep_body(draft, revision, base, keep):
    _match_view(draft, revision, base)
    if keep != "body" or not can_keep_body(draft):
        raise RunError("当前草稿不支持原文重存，请重新 proof.read。")
    return dict(proof=draft["proof"], base=base, check=False)


def body_page(draft, revision, base, offset):
    _match_view(draft, revision, base)
    body = draft.get("proof", "")
    if type(offset) is not int or not 0 <= offset < len(body):
        raise RunError("草稿正文读取位置越界。")
    return dict(
        revision=revision, base=base, stale=bool(draft.get("stale")), **_page(body, offset, 12000)
    )


def _page(body, offset, size):
    # Fit below the wire cap even for control characters and escaped strings.
    end = min(offset + size, len(body))
    while len(encode(body[offset:end])) > 22000:
        end = offset + (end - offset) // 2
    return dict(offset=offset, body=body[offset:end], next_offset=end if end < len(body) else None)


def _probe_text(check, *, summarize=False):
    probe = check.get("heartbeat_probe") or {}
    if not probe.get("diagnostic_only") or not probe.get("diagnostics"):
        raise RunError("当前没有可分页的复诊记录，请重新读取 lean.diagnostics。")
    chunks, preview, offset = [], [], 0
    for i, row in enumerate(probe["diagnostics"], 1):
        mark = f"{i}. {row['line']}:{row['column']}–{row['end_line']}:{row['end_column']}"
        text = row["message"]
        if summarize:
            preview.append(dict(location=mark, offset=offset, preview=text[:120]))
        chunk = f"{mark}\n{text}\n\n"
        chunks.append(chunk)
        offset += len(chunk)
    body = "".join(chunks)
    # A second diagnosis can change even without a new edit. Pin its contents too.
    identity = [check[k] for k in ("task", "revision", "base", "input_hash")]
    cursor = hashlib.sha256(encode([identity, probe["limit"], body]).encode()).hexdigest()
    return cursor, body, preview


def probe_view(check):
    """Keep the error index ahead of the generic wire-size cut, even without check_view."""
    if not isinstance(check, dict):
        return check
    probe = check.get("heartbeat_probe") or {}
    if not probe.get("diagnostic_only") or not probe.get("diagnostics") or len(encode(check)) <= 20000:
        return check
    cursor, body, preview = _probe_text(check, summarize=True)
    count = len(preview)
    # Shorten excerpts before omitting locations. Reserve space for the original
    # failure, identifiers and page controls even with JSON escape expansion.
    for width in (120, 60, 30, 15, 8):
        used = 2
        for i, entry in enumerate(preview):
            entry["preview"] = entry["preview"][:width]
            used += len(encode(entry)) + 1
            if used > 9000:
                break
        else:
            break
    summary = {k: v for k, v in probe.items() if k != "diagnostics"}
    if used > 9000:
        summary["first_omitted_offset"] = preview[i]["offset"]
        preview = preview[:i]
    if check.get("diagnostics_saved") is False:
        # A manager preview during publication is deliberately not persisted.
        # A cursor here would look up the previous check, not this one.
        summary.pop("first_omitted_offset", None)
        summary.update(
            count=count, omitted=count - len(preview),
            preview=[{"location": row["location"], "preview": row["preview"]} for row in preview],
            notice="本次复诊未保存，仅展示定位和摘要，无法翻页。历史记录仍指向先前保存的诊断。",
        )
        return dict(check, heartbeat_probe=summary)
    summary.update(
        cursor=cursor, offset=0, length=len(body), count=count, preview=preview,
        read="用 lean.diagnostics 传 cursor 和字符 offset 取完整复诊，按 next_offset 续读。无需重检。",
    )
    return dict(check, heartbeat_probe=summary)


def probe_page(check, cursor, offset):
    expected, body, _ = _probe_text(check)
    if cursor != expected or type(offset) is not int or not 0 <= offset < len(body):
        raise RunError("复诊记录已变更或位置越界，请重新读取 lean.diagnostics。")
    return dict(
        diagnostic_only=True, cursor=cursor, input_hash=check["input_hash"], **_page(body, offset, 21000)
    )


def apply_changes(draft, revision, changes):
    """Materialize just the tactic body against one known revision.

    The normal proof.edit writer still checks revision and base under lock.
    All anchors refer to the original text; never search in inserted text.
    """
    if not patchable(draft) or type(revision) is not int or revision != draft["revision"]:
        raise RunError("当前版本不支持局部修改，请用 proof.read 核对草稿。")
    if not isinstance(changes, list) or not 1 <= len(changes) <= 8:
        raise RunError("局部修改限 1–8 处，改动较多请用 proof.edit 提交全文。")
    source = draft["proof"]
    edits = []
    for index, change in enumerate(changes, 1):
        if (
            not isinstance(change, dict)
            or set(change) != {"old", "new"}
            or not all(isinstance(x, str) for x in change.values())
        ):
            raise RunError("局部修改必须包含 old 和 new 文本。")
        old = change["old"]
        start = source.find(old)
        if not old.strip() or start < 0:
            raise RunError(f"第 {index} 处 old 为空或未匹配。请用 proof.read 核对原稿和缩进。")
        if source.find(old, start + 1) >= 0:
            raise RunError(f"第 {index} 处 old 命中多处，请附上相邻文字。")
        edits.append((start, start + len(old), change["new"]))
    parts, pos = [], 0
    for start, end, replacement in sorted(edits):
        if start < pos:
            raise RunError("修改范围重叠，请合并相邻改动。")
        parts.extend((source[pos:start], replacement))
        pos = end
    parts.append(source[pos:])
    # Even disjoint edits can cover the whole original, leaving only whitespace.
    if bundled(draft) and not any(fragment.strip() for fragment in parts[::2]):
        raise RunError("局部修改覆盖了整份主文。请通过整稿编辑核对并确认。")
    body = "".join(parts)
    if not body.strip() or body == source:
        raise RunError("局部修改不能清空草稿或保持全文不变。")
    return body


def with_errors(draft, check, task):
    """Keep a matching failure visible across proof.read and context refresh.

    This is a hint for the next edit only. Never reuse a successful result
    to submit a draft, or diagnostics from an unsaved preview.
    """
    if (
        not draft.get("stale")
        and draft.get("revision")
        and draft.get("base")
        and isinstance(check, dict)
        and check.get("ok") is False
        and check.get("task") == task
        and check.get("diagnostics")
        and all(check.get(k) == draft[k] for k in ("revision", "base"))
    ):
        return dict(draft, check=check)
    return draft


def check_view(check, *, lazy=False):
    """Share identical lines of local hypotheses within one tool reply.

    A reference always points backwards to unmodified text. Keep every
    error, its location, differing hypotheses and the goal itself.
    """
    if not isinstance(check, dict):
        return check
    check = probe_view(check)
    rows = check.get("diagnostics")
    if not isinstance(rows, list):
        return check
    anchors, changes = {}, {}
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or row.get("severity") != "error":
            continue
        first = check.get("first_goal")
        if lazy and isinstance(first, str) and len(first) >= 1200:
            # Still available via lean.goals.
            check = {k: v for k, v in check.items() if k != "first_goal"}
        text = row.get("message")
        if not isinstance(text, str) or len(text) < 240 or "⊢" not in text:
            continue
        lines = text.splitlines(keepends=True)
        end = next((j for j, s in enumerate(lines) if s.lstrip().startswith("⊢")), 0)
        start = next((j for j, s in enumerate(lines[:end]) if re.match(r" *[\w✝][^:\n]{0,60} :", s)), end)
        local = lines[start:end]
        if len(local) < 5:
            continue
        prior, offset, original = anchors.setdefault(tuple(local[:4]), (i, start, local))
        if prior == i:
            continue
        same = commonprefix([original, local])
        if sum(map(len, same)) > 200:
            ref = f"〔局部上下文同诊断 {prior + 1} 第 {offset + 1}–{offset + len(same)} 行〕\n"
            changes[i] = dict(row, message="".join(lines[:start] + [ref] + lines[start + len(same) :]))
    return dict(check, diagnostics=[changes.get(i, r) for i, r in enumerate(rows)]) if changes else check


def draft_view(draft, *, lazy=False):
    check = check_view(draft.get("check"), lazy=lazy)
    return dict(draft, check=check) if check is not draft.get("check") else draft


def proof_snapshot(context, previous, result, *, lazy=False):
    """A refresh may otherwise send a whole draft/check twice.

    Compare contents, not just revision numbers. Keep different (including
    truncated) tool replies and all distinct diagnostics. Never mutate the
    live draft used by the writer.
    """
    draft = context.get("draft")
    if not draft:
        return context, previous
    if previous and previous == draft.get("proof"):
        previous = ""
    reply = (result or {}).get("result")
    view = draft_view(draft, lazy=lazy)
    if isinstance(reply, dict) and any(
        check and (reply == check or reply.get("check") == check)
        for check in (draft.get("check"), view.get("check"))
    ):
        view = {k: v for k, v in view.items() if k != "check"}
    return dict(context, draft=view), previous


def search_view(result, hits=None):
    """Keep paths, locations and signatures. Avoid transmitting each
    declaration's first line and module path twice."""

    def reduce_row(row):
        matches = []
        for item in row.get("matches", ()):
            if item.get("signature") and item.get("file"):
                item = dict(item)
                if item.get("module") == module_name(item["file"]):
                    item.pop("module")
                if item.get("text") and item["signature"].startswith(item["text"]):
                    item.pop("text")
            matches.append(item)
        names = list(dict.fromkeys(m["name"] for m in matches if m.get("name")))[:3]
        query = row.get("query")
        if hits is not None and query and len(query) <= 100 and names and all(len(n) <= 120 for n in names):
            hits.pop(query, None)
            hits[query] = names
            while len(hits) > 12:
                hits.pop(next(iter(hits)))
        return dict(row, matches=matches)

    if "results" in result:
        return dict(result, results=[reduce_row(row) for row in result["results"]])
    return reduce_row(result)


def draft_review(draft, check):
    """A bounded progress excerpt for the owning Manager, never proof evidence."""
    proof = draft["proof"]
    errors = [d for d in check.get("diagnostics", ()) if d.get("severity") == "error"]
    return dict(
        revision=draft["revision"],
        verified=False,
        excerpt=proof if len(proof) <= 2400 else proof[:1100] + "\n…\n" + proof[-1200:],
        errors=[dict(line=d["line"], message=d["message"][-350:]) for d in errors[:3]],
    )


def lookup_handoff(job, visible, detail):
    """Highlight only named, already visible claims. A match never creates a proof edge."""
    names = set(re.findall(r"[\w']+(?:\.[\w']+)*", job["instruction"] + "\n" + detail))
    candidates = [
        {k: item[k] for k in ("id", "state", "statement")}
        for item in visible
        if item["kind"] in ("claim", "leaf") and (item["decl"] in names or item["id"] in names)
    ]
    return dict(reads=job["reads"], candidates=candidates[:4])


def manager_inputs_view(report, contexts, mandate):
    """Drop exact copies of the original request; never remove a qualifier."""
    request = (mandate or {}).get("request")
    repeated = request and (request, "用户委托范围 · " + request)
    if repeated and report and report.get("statement") in repeated:
        report = {k: v for k, v in report.items() if k != "statement"}
    views = {}
    for key, context in contexts.items():
        view = views[key] = dict(context)
        task = context["task"]
        parent = task.get("return_to")
        if repeated and isinstance(parent, dict) and parent.get("statement") in repeated:
            view["task"] = dict(task, return_to={k: v for k, v in parent.items() if k != "statement"})
    return report, views


def manager_payload(payload):
    """Keep the common data first and the current job and feedback last."""
    contexts = payload["contexts"]
    mandate = payload.get("mandate")
    if mandate and "plan" in payload:
        plan, contexts = manager_inputs_view(payload["plan"], contexts, mandate)
        if mandate.get("items"):
            items = []
            for row in mandate["items"]:
                key = row["goal"]
                task = contexts.get(key, {}).get("task", {})
                if row.get("statement") and row["statement"] == task.get("statement"):
                    row = {k: v for k, v in row.items() if k != "statement"}
                    row["statement_ref"] = f"contexts.{key}.task.statement"
                items.append(row)
            mandate = dict(mandate, items=items)
        payload = dict(payload, mandate=mandate, plan=plan, contexts=contexts)
    keys = (
        "mandate",
        "manuscript",
        "owner_guidance",
        "contexts",
        "plan",
        "recent",
        "proposals",
        "decisions",
        "messages",
        "feedback",
    )
    return {k: payload[k] for k in dict.fromkeys((*keys, *payload)) if k in payload}


def defer_parent(context):
    """Only a fully specified, bound claim may defer a long parent statement."""
    task = context.get("task", {})
    parent = task.get("return_to") or {}
    statement = task.get("statement") or ""
    return bool(
        (context.get("target") or {}).get("header")
        and task.get("kind") != "definition"
        and not context.get("target", {}).get("refutes")
        and len(statement) >= 80
        and not re.search(r"同上|如上|沿用|同前|上述|前述|上文|as (?:above|before)|same as", statement, re.I)
        and len(parent.get("statement") or "") >= 2000
        and parent.get("id")
    )


def prover_payload(payload, *, continuation, defer=False):
    """Preserve the entire goal, interfaces, local assumptions and current revision."""
    context = payload["context"]
    if continuation:
        # Only same-task continuations. All admissions after thread loss,
        # native compaction or a reassignment go through a full refresh.
        return {k: v for k, v in payload.items() if k != "assignment"}
    task = context["task"]
    if defer:
        parent = {k: v for k, v in task["return_to"].items() if k != "statement"}
        task = dict(task, return_to=dict(parent, statement_ref="task.context(parent)"))
    # Environment and shared signatures do not depend on which draft failed.
    head = ("environment", "validation", "interfaces", "available_blocks")
    tail = ("task", "target", "draft")
    context = dict(context, task=task)
    middle = [k for k in context if k not in (*head, *tail)]
    context = {k: context[k] for k in (*head, *middle, *tail) if k in context}
    return {
        **{k: v for k, v in dict(payload, context=context).items() if k != "tool_result"},
        "tool_result": payload["tool_result"],
    }


def parent_page(task, offset):
    parent = task.get("return_to") or {}
    text = parent.get("statement") or ""
    if not text or not parent.get("id") or type(offset) is not int or not 0 <= offset <= len(text):
        raise RunError("本任务没有可读取的上级陈述或位置已越界。")
    # Even escaped control characters fit within the tool response cap.
    end = min(offset + 3500, len(text))
    return dict(
        id=parent["id"],
        offset=offset,
        statement=text[offset:end],
        next_offset=end if end < len(text) else None,
    )
