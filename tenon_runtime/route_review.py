"""Report-only audit of current source, route and local verification boundaries."""

import json
import re


def trace(db, plan, root, targets, jobs, document):
    from .scope import _counterevidence

    if not document:
        return
    reads = {}
    for row in db.rows("""SELECT id,agent,data FROM events WHERE kind='tool_call'
            AND instr(data,'"source_ranges"') > 0 ORDER BY id"""):
        event = json.loads(row["data"])
        info = event.get("source_ranges") or {}
        if (
            event.get("tool") != "source.read"
            or event.get("outcome") != "success"
            or info.get("version") != document["sha256"]
            or not info.get("lines")
        ):
            continue
        key = event.get("task")
        role, _, own = (row["agent"] or "").partition(":")
        if not key and role in ("manager", "prover"):
            key = own
        reads.setdefault(key, []).append(dict(event=row["id"], **info))

    def status(key):
        if plan.states.get(key) == "done":
            return "已核验"
        if targets.get(key + "-refutation", {}).get("refutes") == key:
            return "否定已核验" if _counterevidence(plan, key, targets) else "否定待核"
        if jobs.get(key, {}).get("state") == "conditional":
            return "仅条件通过"
        return "待核验"

    for key, _, reused in plan.walk(root):
        if reused or key not in plan.goals or key in plan.retired or key in plan.detached:
            continue
        item = plan.goals[key]
        if item.get("kind") == "group":
            continue
        deps = list(plan.premises(key))
        steps = []
        for text in item.get("steps", ()):
            names = set(re.findall(r"[\w]+(?:[.-][\w]+)*", text))
            # A textual mention is not a kernel-checked application.
            steps.append(dict(text=text, mentions=[d for d in deps if d in names]))
        yield dict(
            goal=key,
            decl=targets.get(key, {}).get("decl"),
            source=item.get("source"),
            via=item.get("via"),
            status=status(key),
            reads=reads.get(key, []),
            steps=steps,
            premises={d: status(d) for d in deps},
            replaced=[dict(version=r["version"], reason=r["reason"]) for r in item.get("routes", ())],
        )


def render(rows):
    yield ""
    yield "## 原文与当前路线核对"
    yield ""
    yield "行号表示工具返回的原文范围。下列核验状态仅属于对应声明，文字步骤与原文是否等价仍需单独核对。"
    for row in rows:
        yield f"- `{row['goal']}`　{row['decl'] or '未绑定'}（{row['status']}）"
        yield f"  - 原文出处　{row['source'] or '未标来源'}"
        if row["via"]:
            yield "  - 当前推导　" + row["via"]
        if not row["reads"]:
            yield "  - 未记录该项的当前版本原文片段"
        for read in row["reads"]:
            spans = "、".join(f"{a}–{b}" for a, b in read["lines"])
            yield f"  - 原文第 {spans} 行（事件 {read['event']}）"
        for i, step in enumerate(row["steps"], 1):
            links = "、".join(k + " " + row["premises"][k] for k in step["mentions"])
            yield f"  - 步骤 {i}　{step['text']}"
            yield f"    - {links or '未标明独立核验项'}"
        for old in row["replaced"]:
            yield f"  - 旧路线 v{old['version']} 已替换，原因是{old['reason']}"
