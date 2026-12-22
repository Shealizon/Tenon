"""Read-only claim identities, recorded verdicts and graph traversal. Never runs Lean."""

from collections import Counter, defaultdict
import re

from .state import RunError

_PREFIX = dict(theorem="T", lemma="L", corollary="C", proposition="M", group="G", definition="D")
_NUMBER = re.compile(
    r"^(?:请)?(?:证明|形式化)?\s*(定理|推论|引理|命题|theorem|corollary|lemma|proposition)\s*(?:[一二三四五六七八九十百零〇]|\d)",
    re.I,
)
_KIND = dict(定理="theorem", 推论="corollary", 引理="lemma", 命题="proposition")


def _kind(g, child):
    if g.get("kind") in _PREFIX:
        return g["kind"]
    for field in ("short_name", "statement"):
        match = _NUMBER.match((g.get(field) or "").removeprefix("用户委托范围 · ").strip())
        if match:
            return _KIND.get(match[1], match[1].lower())
    tag = (g.get("source") or "") + " " + (g.get("decl") or "")
    for word, pattern in (
        ("theorem", r"\b(?:thm|theorem)[:._-]|定理"),
        ("corollary", r"\b(?:cor|corollary)[:._-]|推论"),
        ("lemma", r"\b(?:lem|lemma)[:._-]|引理"),
        ("proposition", r"\b(?:prop|proposition)[:._-]|命题"),
    ):
        if (
            re.search(pattern, tag, re.I | re.ASCII)
            or word == "lemma"
            and (g.get("header") or "").startswith("lemma ")
        ):
            return word
    return "lemma" if child else "theorem"


def number(view):
    """Stable keys are the goal IDs. Display aliases use the original split order."""
    goals = dict(view["goals"])
    for item in (view.get("scope") or {}).get("items", []):
        key = item["goal"]
        goals[key] = {**item, **goals.get(key, {})}
    roots = [view["goal"], *(i["goal"] for i in (view.get("scope") or {}).get("items", []))]
    children = {c for g in goals.values() if g.get("kind") != "group" for c in g.get("children", [])}
    added = dict.fromkeys(view.get("claim_prefix", []))
    for event in view.get("events", []):
        data = event["data"]
        if event["kind"] in ("route", "replanned", "split") or data.get("tool") == "plan.split":
            for item in data.get("children_info", []):
                goals.setdefault(item["id"], item)
            for field in ("previous", "children"):
                added.update(dict.fromkeys(data.get(field, [])))
    children.update(added)
    fixed = set(roots)
    order = dict.fromkeys(roots)
    for k in roots:
        for c in goals.get(k, {}).get("children", []):
            if c not in order:
                order[c] = None
                roots.append(c)
    order.update(dict.fromkeys(goals))
    for k in added:
        if k not in fixed:
            order.pop(k, None)
            order[k] = None
    counts = Counter()
    for k in order:
        g = goals.get(k)
        if not g or g.get("refutes"):
            continue
        kind = _kind(g, k in children)
        counts[kind] += 1
        if k in view["goals"]:
            view["goals"][k]["display_id"] = f"{_PREFIX[kind]}{counts[kind]:02}"


def verdict(key, goals, targets, result, held, integrity):
    """A failed proof, a negative task and a verified negation are different things."""
    g = goals[key]
    if integrity or g.get("kind") == "group" or targets.get(key, {}).get("refutes"):
        return "pending"
    if result == "refuted" or targets.get(key + "-refutation", {}).get("refutes") == key:
        from .scope import recorded_negation

        try:
            if recorded_negation(goals, key, targets):
                return "refuted"
        except (KeyError, TypeError, AttributeError, ValueError):
            pass
        return "pending"
    if g.get("proof") and result in (None, "proved"):
        return "proved"
    if key in held:
        from .monitor_data import _current_premises

        if _current_premises(key, held[key]["conditional"], goals, targets):
            return "conditional"
    return "pending"


def project(view, targets, held, *, numbered=True):
    if numbered:
        number(view)
    outcomes = {
        i["goal"]: i.get("status") for i in (view.get("delivery") or {}).get("items", []) if "goal" in i
    }
    goals = view["goals"]
    for k, g in goals.items():
        g["proof_status"] = verdict(k, goals, targets, outcomes.get(k), held, view["integrity"])


def graph(view, *, node=None, dependencies=False, dependents=False, depth=None):
    """Shortest directed distance, counting a shared dependency only once."""
    goals = view["goals"]
    if depth is not None and (type(depth) is not int or depth < 0):
        raise RunError("层数应为非负整数")
    reverse = defaultdict(list)
    for key, g in goals.items():
        for child in g.get("children", []):
            if child in goals:
                reverse[child].append(key)
    selected = set(goals)
    if node is not None:
        if node not in goals:
            node = next((k for k, g in goals.items() if g.get("display_id") == node), None)
        if not node:
            raise RunError("找不到该命题")
        selected = {node}
        for enabled, up in ((dependencies, False), (dependents, True)):
            if not enabled:
                continue
            todo = [(node, 0)]
            seen = {node}
            for k, level in todo:
                if depth is not None and level >= depth:
                    continue
                for c in reverse[k] if up else goals[k].get("children", []):
                    if c in goals and c not in seen:
                        seen.add(c)
                        todo.append((c, level + 1))
            selected.update(seen)
    elif dependencies or dependents or depth is not None:
        raise RunError("请指定命题")
    jobs = {j["goal"]: j["state"] for j in sorted(view["jobs"], key=lambda j: j["id"])}
    return dict(
        run=view["id"],
        root=view["goal"],
        node=node,
        state=view["state"],
        integrity=view["integrity"],
        nodes=[
            dict(
                id=k,
                label=g.get("display_id"),
                kind=g["kind"],
                statement=g["statement"],
                proof_status=g["proof_status"],
                activity=jobs.get(k),
                dependencies=g["children"],
                dependents=reverse[k],
            )
            for k, g in goals.items()
            if k in selected
        ],
    )
