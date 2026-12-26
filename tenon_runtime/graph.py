"""Read-only claim identities, recorded verdicts and graph traversal. Never runs Lean."""

from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from pathlib import Path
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
    for g in view.get("proof_dependencies", {}).get("nodes", {}).values():
        kind = g["kind"]
        counts[kind] += 1
        g["display_id"] = f"{_PREFIX[kind]}{counts[kind]:02}"


def _earlier(folder, config, view, sources):
    """Archives supply labels and navigation only. They cannot establish a call."""
    from .monitor_data import _file

    versions = dict(config.get("prior_versions") or {})
    for item in ((view.get("scope") or {}).get("revision_contract") or {}).get("sources", []):
        if item.get("version"):
            versions.setdefault(item["proof"], item["version"])
    history = {}
    for row in reversed(config.get("revisions", [])):
        version, suffix = row["version"], row.get("archive", "")
        if type(version) is not int or not re.fullmatch(r"(?:-[0-9a-f]{64})?", suffix):
            continue
        if all(versions.get(ref, version) != version for ref in sources):
            continue
        archive = _file(folder, f"revisions/v{version}{suffix}/history.json")
        if archive.get("version") != version or row.get("checkpoint") != archive.get("checkpoint"):
            continue
        names = {i["goal"]: i.get("short_name") for i in archive.get("items", [])}
        for node in archive.get("nodes", []):
            ref = node.get("proof")
            if ref in sources and versions.setdefault(ref, version) == version:
                history[ref] = (node["goal"], names.get(node["goal"]))
    return versions, history


def _trace(goals, root, prior, retained, aliases, valid):
    from tenon.plan import ID

    # Only active routes can introduce dependencies. Rolled-back branches
    # may still be in both the plan and the previous version's inventory.
    active, todo = {}, [root]
    while todo:
        k = todo.pop()
        if k not in active and k in goals:
            active[k] = goals[k]
            todo.extend(reversed(goals[k]["children"]))
    keys = {
        g["proof"]: k
        for k, g in active.items()
        if g.get("proof") in valid
        and valid[g["proof"]]["decl"] == g.get("decl")
        and valid[g["proof"]]["file"] == g.get("file")
        and g["proof"].partition("#")[0] == g.get("workspace")
    }
    todo, edges, extra = list(keys), defaultdict(list), {}
    for ref in todo:
        parent = keys[ref]
        for child in valid[ref]["calls"]:
            if child not in valid:
                continue
            if child not in keys:
                if prior.get(child) != valid[child]["decl"]:
                    continue
                goal = aliases.get(child, valid[child]["node"])
                if not ID.fullmatch(goal):
                    continue
                key = goal
                while key in goals or key in extra:
                    key = "prior-" + key
                keys[child] = key
                extra[key] = (child, goal)
                todo.append(child)
            key = keys[child]
            if key in extra or parent in extra or key in retained:
                if key not in goals.get(parent, {}).get("children", []):
                    edges[parent].append(key)
    if edges:
        # Reject a cycle when a reused proof refers back to a retained target.
        TopologicalSorter(
            {k: [*g["children"], *edges.get(k, ())] for k, g in active.items()}
            | {k: edges.get(k, ()) for k in extra}
        ).prepare()
    return extra, dict(edges)


def _reuse(folder, config, meta, view, checked):
    from .delivery_tools import proof_calls
    from .monitor_data import _declaration, _origin, _statement, _visible
    from .monitor_library import _safe_name

    goals = view["goals"]
    bound = {g["proof"] for g in goals.values() if g.get("proof")}
    prior = {k: v for k, v in (config.get("prior_proofs") or {}).items() if k not in bound}
    retained = {item["goal"] for item in config.get("retained", [])}
    if not bound or not (prior or retained):
        return
    project = folder / "project"
    if (project / ".proof-pending.json").exists() or (folder / "revision.pending").exists():
        return
    if not _safe_name(meta["plan"]) or meta["plan"] != config["plan"]:
        return
    base = project / Path(meta["plan"]).parent
    roots = {w: base / w for w in meta["workspaces"] if _safe_name(w) and (base / w).resolve() == base / w}
    valid = proof_calls(roots, view["id"], checked=checked)
    extra, edges = _trace(goals, view["goal"], prior, retained, config.get("prior_goals") or {}, valid)
    if not edges:
        return
    versions, history = _earlier(folder, config, view, {ref for ref, _ in extra.values()})
    nodes = {}
    for key, (ref, goal) in extra.items():
        record = valid[ref]
        node, workspace = record["binding"], ref.partition("#")[0]
        if node["kind"] not in ("theorem", "lemma", "definition"):
            return
        archive, title = history.get(ref, (None, None))
        nodes[key] = dict(
            goal=goal,
            proof=ref,
            kind=node["kind"],
            statement=_statement(node["literal_statement"]),
            short_name=_visible((title if archive == goal else None) or node.get("title")),
            source=_origin(node.get("source")),
            workspace=workspace,
            modules=[],
            verified=True,
            proof_status="proved",
            version=versions.get(ref),
            **_declaration(project, base, workspace, record, carried=True),
        )
    return dict(nodes=nodes, edges=edges)


def add_reuse(folder, config, meta, view, checked):
    """Project verified reuse into a separate, read-only graph. Never extend the plan."""
    if view["integrity"] or not (config.get("prior_proofs") or config.get("retained")):
        return
    try:
        overlay = _reuse(folder, config, meta, view, checked)
    except (OSError, KeyError, TypeError, ValueError, AttributeError, RunError):
        # A partial snapshot or stale ledger must never turn an import into a proof.
        return
    if overlay:
        view["proof_dependencies"] = overlay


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
    if overlay := view.get("proof_dependencies"):
        goals = {**goals, **overlay["nodes"]}
        for k, g in goals.items():
            goals[k] = dict(g, children=[*g.get("children", []), *overlay["edges"].get(k, [])])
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
                **(dict(reused=True, version=g["version"]) if k not in view["goals"] else {}),
            )
            for k, g in goals.items()
            if k in selected
        ],
    )
