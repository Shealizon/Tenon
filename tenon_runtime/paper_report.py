"""Read-only projections of the verified call graph for portable reports."""

from collections import Counter
import re
from graphlib import CycleError, TopologicalSorter

from .graph import _claim_calls


def bind_calls(branches, items, goals, targets, records, negative):
    """Join checks by exact proof identity. An edge in the plan is never evidence."""
    roots = {i["goal"]: i for i in items}
    checked = {ref: rec for ref, rec in records.items() if rec.get("passed") is True}
    bindings = {}
    for key, node in branches.items():
        # A re-render must not carry forward stale links if a check disappears.
        for field in ("checked", "uses", "verified_source"):
            node.pop(field, None)
        item = roots.get(key)
        if item and item["status"] not in ("proved", "refuted"):
            continue
        if item and (
            item.get("statement") != goals[key].get("statement")
            or (item["status"] == "refuted" and key not in negative)
        ):
            continue
        proof_key = key + "-refutation" if key in negative else key
        ref = goals.get(proof_key, {}).get("proof")
        if not isinstance(ref, str) or "#" not in ref:
            continue
        record = checked.get(ref)
        target = targets.get(proof_key, {})
        if (
            not record
            or target.get("workspace") != ref.partition("#")[0]
            or target.get("decl") != record["decl"]
            or target.get("file") != record["file"]
        ):
            continue
        literal = record.get("binding", {}).get("literal_statement")
        if literal is not None and literal != goals[proof_key].get("statement"):
            continue
        if item:
            ev = item.get("evidence") or {}
            if (
                not isinstance(ev, dict)
                or ev.get("proof") != ref
                or ev.get("decl") != record["decl"]
                or ev.get("file") != record["file"]
            ):
                continue
        elif (
            target.get("refutes")
            or node["status"] != "proved"
            or record.get("binding", {}).get("literal_statement") != goals[key].get("statement")
        ):
            continue
        bindings[key] = ref
    counts = Counter(bindings.values())
    owners = {ref: key for key, ref in bindings.items() if counts[ref] == 1}
    edges = {}
    for ref, key in owners.items():
        calls = list(dict.fromkeys(_claim_calls(checked, ref, {})))
        edges[key] = [owners[c] for c in calls if c in owners]
    try:
        tuple(TopologicalSorter(edges).static_order())
    except CycleError:
        return
    for key, deps in edges.items():
        node = branches[key]
        node.update(checked=True, uses=deps)
        record = checked[bindings[key]]
        digest = record.get("source_hash")
        if isinstance(digest, str) and re.fullmatch("[0-9a-f]{64}", digest):
            node["verified_source"] = digest


_KINDS = {
    "defs": ("符号与定义", "定义"),
    "lemmas": ("预备引理", "引理"),
    "main": ("主定理与证明", "定理"),
    "corollaries": ("推论", "推论"),
    "negative": ("否定结论", "否定结论"),
    "open": ("尚待解决的问题", "待核命题"),
}


def _kind(entry, branch):
    if not entry:
        return "defs" if branch.get("kind") == "definition" else "lemmas"
    if entry["status"] == "refuted":
        return "negative"
    if entry["status"] != "proved":
        return "open"
    return (
        "corollaries"
        if (entry.get("display_id") or "").startswith("C") or branch.get("kind") == "corollary"
        else "main"
    )


def article_order(entries, branches):
    """Order reachable calls before their users, then prefer the commission order."""
    from heapq import heappush, heappop

    roots = {e["goal"]: e for e in entries}
    keys = dict.fromkeys([*roots, *branches])
    position = {k: i for i, k in enumerate(keys)}
    edges = {}
    stack = list(roots)
    while stack:
        key = stack.pop()
        if key in edges:
            continue
        g = branches.get(key, {})
        edges[key] = (
            [k for k in g.get("uses", []) if branches.get(k, {}).get("checked")] if g.get("checked") else []
        )
        stack.extend(edges[key])
    graph = TopologicalSorter(edges)
    graph.prepare()
    order = []
    ready = []
    while graph.is_active():
        for key in graph.get_ready():
            kind = _kind(roots.get(key), branches.get(key, {}))
            heappush(ready, (list(_KINDS).index(kind), position[key], key))
        key = heappop(ready)[2]
        order.append(key)
        graph.done(key)
    return order


def public_nodes(data, branches, order):
    """Report-local links are stable across formats and contain no raw IDs."""
    roots = [e["goal"] for e in data["items"]]
    keys = dict.fromkeys([*branches, *roots])
    include = set(order) | set(data.get("note_labels", {})) | {c["goal"] for c in data.get("citations", [])}
    return {k: str(i) for i, k in enumerate(keys, 1) if k in include}


def compose(data, branches):
    """Construct an article without a model, hidden task notes or speculative derivations."""
    from .report_markup import Reader
    from .report import delivery_status

    entries = data["items"]
    roots = {e["goal"]: e for e in entries}
    order = article_order(entries, branches)
    chapters = []
    counts, names = Counter(), {}
    for key in order:
        kind = _kind(roots.get(key), branches.get(key, {}))
        if not chapters or chapters[-1][0] != kind:
            chapters.append((kind, []))
        chapters[-1][1].append(key)
        counts[kind] += 1
        names[key] = f"{_KINDS[kind][1]} {counts[kind]}"

    ids = public_nodes(data, branches, order)
    labels = {**names, **data.get("note_labels", {})}
    reader = Reader(data["id"], ids, labels)
    sections = []
    appendix = []

    def section(title, slug):
        blocks = []
        sections.append(dict(title=title, slug=slug, blocks=blocks))
        return blocks

    def paragraph(text):
        return dict(type="paragraph", text=text)

    def ref(key):
        return ["ref", names[key], "node" + ids[key]]

    def reference_list(keys):
        text = []
        for i, key in enumerate(keys):
            if i:
                text.append(["text", "和" if i == len(keys) - 1 else "、"])
            text.append(ref(key))
        return text

    def plain(text):
        return paragraph([["text", text]])

    def valid(key):
        return not data.get("integrity") and branches.get(key, {}).get("checked")

    aliases = {row["goal"]: row["claim_label"] for row in data.get("citations", []) if row.get("claim_label")}
    aliases.update(data.get("note_labels", {}))
    callers = {k: [] for k in order}
    for k in order:
        for dep in branches.get(k, {}).get("uses", []):
            if dep in callers and valid(k) and valid(dep):
                callers[dep].append(k)
    intro = section("问题与结论", "overview")
    summary = data.get("proof_note") if not data.get("integrity") else ""
    if summary:
        intro.extend(reader.blocks(summary))
    elif entries:
        # Describe the dependency structure without guessing a mathematical argument.
        shared = [
            k
            for k in order
            if k not in roots and len(callers[k]) > 1 and branches[k].get("kind") != "definition"
        ]
        if shared:
            intro.append(
                paragraph(
                    [
                        ["text", "以下论证先建立"],
                        *reference_list(shared),
                        ["text", "，再分别将这些结果用于各项结论。"],
                    ]
                )
            )
    if not entries:
        intro.append(plain("尚无可读取的委托目标。"))
    else:
        parts = []
        for status, verb in (
            ("proved", "给出所求结论"),
            ("refuted", "说明原断言不成立"),
            ("open", "列出仍需补足的条件或论证"),
        ):
            keys = [
                k
                for k in order
                if k in roots
                and (roots[k]["status"] if roots[k]["status"] in ("proved", "refuted") else "open") == status
            ]
            if keys:
                if parts:
                    parts.append(["text", "。"])
                if len(keys) > 4:
                    parts.extend([ref(keys[0]), ["text", "至"], ref(keys[-1])])
                else:
                    parts.extend(reference_list(keys))
                parts.append(["text", verb])
        if parts and (not summary or len(entries) > 1):
            intro.append(paragraph([*parts, ["text", "。"]]))
    if data.get("stop_reason"):
        intro.append(plain(data["stop_reason"]))
    if data.get("integrity") and data.get("export_error"):
        intro.append(plain(data["export_error"]))
    if data.get("assumptions"):
        section("允许的假设", "assumptions").extend(reader.blocks(data["assumptions"]))
    seen = {}
    for index, (kind, keys) in enumerate(chapters):
        body = section(_KINDS[kind][0], kind + str(index + 1))
        for key in keys:
            branch = branches.get(key, {})
            entry = roots.get(key, branch)
            status = entry["status"]
            name = names[key]
            text = entry.get("statement") or branch.get("statement")
            short = branch.get("short_name")
            if not isinstance(short, str) or short.strip() in (text, name):
                short = None
            body.append(
                dict(
                    type="claim",
                    anchor="node" + ids[key],
                    title=name,
                    subtitle=short,
                    state={"blocked": "受阻中", "pending": "待证明", "review": "待复核"}.get(status),
                )
            )
            if kind == "negative":
                body.append(dict(type="caption", title="原断言"))
            body.extend(reader.blocks(text or "该条目的文字陈述不可用，需对照形式化声明。"))
            if kind == "open":
                body.append(dict(type="caption", title="缺口"))
                body.extend(reader.blocks(entry.get("reason") or "尚无可以据此作出判定的当前证据。"))
                if entry.get("draft_note"):
                    body.append(plain(entry["draft_note"]))
                continue
            if kind == "negative":
                body.append(plain("在所列条件下，原断言的否定成立。"))
            deps = [k for k in branch.get("uses", []) if valid(k) and valid(key)]
            if deps:
                proof = [k for k in deps if branches[k].get("kind") != "definition"]
                defs = [k for k in deps if k not in proof]
                phrase = []
                if defs:
                    phrase.extend([["text", "这里沿用"], *reference_list(defs), ["text", "中的记号。"]])
                if proof:
                    role = {"negative": "否定原断言的证明用到", "corollaries": "这一推论用到"}.get(
                        kind, "证明用到"
                    )
                    phrase.extend([["text", role], *reference_list(proof), ["text", "。"]])
                body.append(paragraph(phrase))
            if kind == "lemmas" and len(callers[key]) > 1:
                body.append(
                    paragraph([["text", "下文的"], *reference_list(callers[key]), ["text", "共用这一引理。"]])
                )
            # Planning prose cannot certify a derivation, especially for a negated target.
            outline = []
            for piece in [entry.get("via"), *(entry.get("steps") or [])] if kind != "negative" else ():
                if not isinstance(piece, str) or not piece.strip():
                    continue
                clean = piece.strip()
                if clean in (text, short, summary, data.get("assumptions")):
                    continue
                if clean in seen:
                    other = seen[clean]
                    if other != key and other not in outline:
                        outline.append(other)
                else:
                    seen[clean] = key
                    outline.append((clean,))
            if kind != "defs" and not valid(key):
                body.append(plain("交付记录未提供可逐项核对的调用明细，无法据此还原完整推导。"))
            elif not outline and kind not in ("defs", "negative"):
                body.append(plain("尚无逐步的文字推导，形式化依据见附录。"))
            if outline:
                body.append(dict(type="caption", title="证明思路（据本版规划）"))
                for piece in outline:
                    if isinstance(piece, str):
                        body.append(paragraph([["text", "相关步骤见"], ref(piece), ["text", "的思路。"]]))
                    else:
                        body.extend(reader.blocks(piece[0]))
        if kind == "negative" and data.get("counterexample_note") and not data.get("integrity"):
            body.extend(reader.blocks(data["counterexample_note"]))
    for key in ids:
        entry = roots.get(key, branches.get(key, {}))
        node = branches.get(key, {})
        alias = aliases.get(key) or entry.get("display_id")
        provenance = None
        if valid(key):
            provenance = "本版声明及实际调用"
        elif key in roots and entry.get("status") == "review":
            provenance = "待复核"
        elif key in roots and entry.get("status") == "proved" and data.get("accepted"):
            provenance = "交付验收记录（未还原逐项调用）"
        appendix.append(
            dict(
                anchor="node" + ids[key],
                label=names.get(key),
                alias=alias,
                goal=key,
                checked=bool(valid(key)),
                uses=["node" + ids[k] for k in node.get("uses", []) if k in ids and valid(key) and valid(k)],
                declaration=entry.get("declaration"),
                signature=node.get("signature"),
                verification=provenance,
                source_hash=node.get("verified_source") if valid(key) else None,
                source=entry.get("source"),
                file=entry.get("file"),
                status=entry.get("status") if key in names else "reference",
                **{
                    field: entry.get(field, [])
                    for field in ("calls", "imports", "dependencies", "preset_calls")
                },
            )
        )
    reader.finish()
    return dict(
        title=data.get("title") or "数学证明报告",
        status=delivery_status(data)[1],
        sections=sections,
        appendix=appendix,
    )
