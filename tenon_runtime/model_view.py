"""Bounded, model-facing proof views. The ledger and Lean always use originals."""

from os.path import commonprefix
import re

from .declarations import module_name
from .state import RunError


def patchable(draft):
    return (
        draft
        and draft.get("revision")
        and draft.get("base")
        and not any(draft.get(k) for k in ("stale", "parts", "modules", "reuse"))
        and len(draft.get("proof", "")) >= 2000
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
    body = "".join([*parts, source[pos:]])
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
