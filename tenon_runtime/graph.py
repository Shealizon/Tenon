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


def paper_id(item):
    paper = item.get("paper")
    if not isinstance(paper, dict):
        return None
    kind, number = paper.get("kind"), paper.get("number")
    if kind in ("theorem", "lemma", "proposition", "corollary") and type(number) is int and number > 0:
        return f"{_PREFIX[kind]}{number:02}"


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
    # Reserve original counters before assigning internal aliases, even when
    # a corollary precedes the theorem it cites or only theorem 3 is selected.
    prior = view.get("proof_dependencies", {}).get("nodes", {})
    assigned, pinned = set(), set()
    for key, node in [*goals.items(), *prior.items()]:
        tag = paper_id(node)
        if not tag or tag in assigned or node.get("refutes"):
            continue
        paper = node["paper"]
        kind = paper["kind"]
        assigned.add(tag)
        pinned.add(key)
        counts[kind] = max(counts[kind], paper["number"])
        node["display_id"] = tag
        if key in view["goals"]:
            view["goals"][key].update(paper=paper, display_id=tag)
    for k in order:
        g = goals.get(k)
        if not g or g.get("refutes") or k in pinned:
            continue
        kind = _kind(g, k in children)
        counts[kind] += 1
        if k in view["goals"]:
            view["goals"][k]["display_id"] = f"{_PREFIX[kind]}{counts[kind]:02}"
    for key, g in prior.items():
        if key in pinned:
            continue
        g.pop("paper", None)
        kind = g["kind"]
        counts[kind] += 1
        g["display_id"] = f"{_PREFIX[kind]}{counts[kind]:02}"
    return counts


def external_blocks(view, counts, blocks):
    """Mirror the source reader's numbering without adding goals or proof edges."""
    prior = {
        (g["workspace"], g["file"], g["decl"])
        for g in view.get("proof_dependencies", {}).get("nodes", {}).values()
    }
    definitions = {
        g["decl"]: g["display_id"]
        for g in view["goals"].values()
        if g.get("kind") == "definition" and g.get("decl") and g.get("display_id")
    }
    for g in view["goals"].values():
        for m in g.get("modules", []):
            name = m.get("decl")
            if (
                name
                and name not in definitions
                and not re.search(r"\b(?:lemma|theorem)\s", m.get("header") or "")
            ):
                counts["definition"] += 1
                definitions[name] = f"D{counts['definition']:02}"
    result = []
    for b in blocks:
        if (b["workspace"], b["file"], b["name"]) in prior:
            continue
        if any(not view["goals"].get(k, {}).get("refutes") for k in b["goals"]):
            continue
        kind = (
            "definition" if b["kind"] == "definition" else "lemma" if b["keyword"] == "lemma" else "theorem"
        )
        number = definitions.pop(b["name"], None) if kind == "definition" else None
        if not number:
            if b["goals"] and kind != "definition":
                kind = "proposition"
            counts[kind] += 1
            number = f"{_PREFIX[kind]}{counts[kind]:02}"
        if b.get("_private"):
            continue
        item = dict(id=b["id"], file=b["file"], decl=b["name"], display_id=number)
        if b["goals"]:
            # A negation has its own block number. Neither a declared alternative nor
            # a stale file establishes a refutation.
            neg = view["goals"][b["goals"][0]]
            if (
                neg.get("decl") != b["name"]
                or neg.get("file") != b["file"]
                or neg.get("workspace") != b["workspace"]
                or b.get("status") not in ("verified", "accepted")
                or b.get("stale")
                or view["goals"].get(neg["refutes"], {}).get("proof_status") != "refuted"
            ):
                continue
            item["refutes"] = neg["refutes"]
        elif b["owners"]:
            continue
        if b.get("preset"):
            item["preset"] = b["preset"]
        result.append(item)
    return result


def _earlier(folder, config, view, sources):
    """Archives supply labels and navigation only. They cannot establish a call."""
    from .monitor_data import _file
    from .source import paper_claims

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
        paper = paper_claims(folder, config.get("document"), archive.get("items", []))
        for node in archive.get("nodes", []):
            ref = node.get("proof")
            if ref in sources and versions.setdefault(ref, version) == version:
                k = node["goal"]
                history[ref] = (k, names.get(k), paper.get(k), k in names)
    return versions, history


def _claim_calls(valid, ref, prior):
    """Contract only the verifier's own private helpers into their enclosing claim."""
    record = valid[ref]
    space, _, source = ref.partition("#")
    seen, todo = {ref}, list(record["calls"])
    for child in todo:
        if child in seen or child not in valid:
            continue
        seen.add(child)
        item = valid[child]
        if (
            child not in prior
            and item.get("binding", {}).get("parent_id") == source
            and child.partition("#")[0] == space
            and (
                item["node"] in ("core:" + source, source + "-core")
                or item["node"].startswith(source + "-support-")
            )
        ):
            todo.extend(item["calls"])
        else:
            yield child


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
        for child in _claim_calls(valid, ref, prior):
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


def _preset_calls(config, meta, roots, checked, prior, valid):
    """Join fresh Lean calls to the immutable preset, never to library search hits."""
    from tenon.kernel_gate import fingerprint
    from .monitor_data import _fields
    from .monitor_library import preset_files_match

    pin, index, workspace = config["preset"], meta["imports"], meta["environment"]
    if workspace not in roots or fingerprint([pin, index]) != config["preset_digest"]:
        return
    if not preset_files_match(index["files"], roots, checked):
        return
    public = index["public"]
    refs = {name: workspace + "#preset-" + fingerprint([pin["id"], name])[:24] for name in public}
    if not refs or set(refs.values()).intersection(valid):
        return
    for ref, item in valid.items():
        if ref.partition("#")[0] != workspace:
            continue
        for name, signature in sorted((item.get("external_refs") or {}).items()):
            if name in public and signature and signature == public[name]["header"]:
                item["calls"].append(refs[name])
    for name, info in public.items():
        ref = refs[name]
        prior[ref] = name
        valid[ref] = dict(
            decl=name,
            file=info["file"],
            node=ref.partition("#")[2],
            binding=dict(kind=info["kind"], title=info["title"], literal_statement=info["statement"]),
            calls=[refs[child] for child in info["calls"] if child in refs],
            preset=_fields(pin, ("id", "name", "version")),
        )


def _before_verify(project, plan, roots):
    """Use the existing transaction boundary for display only, never for acceptance."""
    from .proof import META, ProofError, _pending

    try:
        undo = _pending(project)
    except ProofError as exc:
        raise RunError("项目正在更新") from exc
    if not undo:
        return {}
    name = undo["workspace"]
    if undo["fresh"] or name not in roots:
        return None
    state = (roots[name] / ".tenon").relative_to(project).as_posix()
    nodes = state + "/nodes.json"
    files = undo["files"]
    # A verification-only transaction stages metadata and appends logs. A
    # submission editing any Lean source must wait for its own receipt.
    if set(files) != {plan, META, nodes, state + "/workspace.json"}:
        return None
    if any((project / k).read_bytes() != files[k].encode() for k in (plan, META)):
        return None
    return {
        name: dict(
            sizes=undo["sizes"],
            nodes=files[nodes].encode(),
            workspace=files[state + "/workspace.json"].encode(),
        )
    }


def _live(folder, config, meta, view, checked, originals):
    from .graph_evidence import _receipts, current
    from .monitor_data import _declaration
    from .monitor_library import _identity, _safe_name, _stamp

    goals = view["goals"]
    bound = {g["proof"] for g in goals.values() if g.get("proof")}
    prior = {k: v for k, v in (config.get("prior_proofs") or {}).items() if k not in bound}
    if not bound:
        return set(), {}, prior
    project = folder / "project"
    if (folder / "revision.pending").exists():
        view.update(reference_scope="refresh", reference_reason="revision")
        return set(), {}, prior
    if not _safe_name(meta["plan"]) or meta["plan"] != config["plan"]:
        view.update(reference_scope="limited", reference_reason="plan")
        return set(), {}, prior
    base = project / Path(meta["plan"]).parent
    roots = {w: base / w for w in meta["workspaces"] if _safe_name(w) and (base / w).resolve() == base / w}
    required = {ref.partition("#")[0] for ref in bound}
    # Prior labels can refer to retired workspaces and are not current bindings.
    required.update({ref.partition("#")[0] for ref in prior} & roots.keys())
    if not required <= roots.keys() or len(roots) != len(meta["workspaces"]):
        view.update(
            reference_scope="limited",
            reference_reason="workspace",
            reference_missing=max(len(required - roots.keys()), len(meta["workspaces"]) - len(roots)),
        )
    # A verifier can begin writing while we scan a large ledger. Retry once
    # at its committed boundary, never substitute a previous monitor response.
    pending = project / ".proof-pending.json"

    def boundary():
        # Also notice a transaction which starts and rolls back during the read.
        return _identity(project.lstat()), _stamp(pending, limit=None)

    for attempt in range(2):
        start = boundary()
        before = _before_verify(project, meta["plan"], roots)
        if before is None or pending.is_symlink():
            break
        if bool(before) != bool(start[1]) or pending.exists() != bool(before):
            continue
        try:
            rows, scoped, manifests, gaps = _receipts(
                roots, view["id"], {} if before or attempt else checked, before, required
            )
        except (RunError, OSError, ValueError):
            if attempt:
                raise
            view["reference_retry"] = "read"
            continue
        if gaps:
            reason = next(iter(gaps.values()))
            if not attempt:
                view["reference_retry"] = reason
                continue
            if reason == "ledger_changed":
                view.update(reference_scope="refresh", reference_reason=reason)
                return set(), {}, prior
            # Preserve independently checked workspaces, never claim that
            # the absent part has been deleted or fully checked.
            view.update(reference_scope="limited", reference_reason=reason, reference_missing=len(gaps))
        labels = prior.copy()
        if rows and config.get("preset_digest") and meta.get("imports"):
            _preset_calls(config, meta, roots, manifests, labels, rows)
        # Carried --plan declarations have no target. Their labels otherwise
        # come from the staged nodes.json, even when the receipts are older.
        carried = {}
        if before:
            for key, goal in goals.items():
                row = rows.get(goal.get("proof"))
                if not row or key in meta.get("targets", {}) or goal["workspace"] not in before:
                    continue
                ws = goal["workspace"]
                if (goal["decl"], goal["file"]) != (row["decl"], row["file"]):
                    carried[key] = goal | _declaration(project, base, ws, row, carried=True)
        live, valid = current(rows, scoped, originals, meta.get("targets", {}), view=goals | carried)
        if start == boundary() and not (folder / "revision.pending").exists():
            goals.update(carried)
            if before and live:
                view["evidence_scope"] = "committed_before_verify"
            return live, valid, labels
    view.update(reference_scope="refresh", reference_reason="transaction")
    return set(), {}, prior


def _reuse(folder, config, meta, view, valid, prior):
    from .monitor_data import _declaration, _origin, _statement, _visible

    goals = view["goals"]
    project = folder / "project"
    base = project / Path(meta["plan"]).parent
    retained = {item["goal"] for item in config.get("retained", [])}
    extra, edges = _trace(goals, view["goal"], prior, retained, config.get("prior_goals") or {}, valid)
    if not edges:
        return
    versions, history = _earlier(folder, config, view, {ref for ref, _ in extra.values()})
    nodes = {}
    for key, (ref, goal) in extra.items():
        record = valid[ref]
        node, workspace = record["binding"], ref.partition("#")[0]
        if node["kind"] not in ("theorem", "lemma", "definition"):
            view["reference_scope"] = "limited"
            return
        archive, title, paper, output = history.get(ref, (None, None, None, None))
        nodes[key] = dict(
            goal=goal,
            proof=ref,
            # Lean uses "theorem" for generated auxiliary facts as well.
            kind="lemma" if output is False and node["kind"] == "theorem" else node["kind"],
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
        if paper and archive == goal:
            nodes[key]["paper"] = paper
        if "preset" in record:
            nodes[key]["preset"] = record["preset"]
    return dict(nodes=nodes, edges=edges)


def add_reuse(folder, config, meta, view, checked, originals):
    """Return current goals and project verified reuse from the same read."""
    # A snapshot describes only calls visible at this read boundary, never a replay frame.
    if view["integrity"]:
        view.update(reference_scope="limited", reference_reason="integrity")
        return set()
    try:
        live, valid, prior = _live(folder, config, meta, view, checked, originals)
        if valid and (prior or config.get("retained")):
            overlay = _reuse(folder, config, meta, view, valid, prior)
            if overlay:
                view["proof_dependencies"] = overlay
                if view.get("reference_scope") == "limited":
                    view["reference_partial"] = True
        view.setdefault("reference_scope", "snapshot")
        return live
    except (OSError, KeyError, TypeError, ValueError, AttributeError, RunError, RecursionError):
        view.update(reference_scope="limited", reference_reason="read")
        return set()


def recorded_verdict(key, goals, targets, result, held, integrity):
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


def verdict(key, goals, targets, result, held, integrity, *, current=frozenset()):
    """A binding records history. Only a live evidence check can promote it."""
    status = recorded_verdict(key, goals, targets, result, held, integrity)
    if status == "proved" and key not in current:
        return "pending"
    if status == "refuted" and key + "-refutation" not in current:
        return "pending"
    return status


def project(view, targets, held, *, current=frozenset(), numbered=True):
    if numbered:
        number(view)
    outcomes = {
        i["goal"]: i.get("status") for i in (view.get("delivery") or {}).get("items", []) if "goal" in i
    }
    goals = view["goals"]
    for k, g in goals.items():
        if g.get("proof"):
            g["proof_current"] = k in current
        g["proof_status"] = verdict(
            k, goals, targets, outcomes.get(k), held, view["integrity"], current=current
        )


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
                **(dict(proof_current=g["proof_current"]) if "proof_current" in g else {}),
                activity=jobs.get(k),
                dependencies=g["children"],
                dependents=reverse[k],
                **(dict(reused=True, version=g["version"]) if k not in view["goals"] else {}),
                **(dict(preset=g["preset"]) if g.get("preset") else {}),
            )
            for k, g in goals.items()
            if k in selected
        ],
    )
