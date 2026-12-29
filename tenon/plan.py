"""Goal-directed decomposition over existing, independently audited Lean workspaces.

A plan is a small versioned JSON document. Its graph is owned by the planner.
All completion and scheduling information is derived anew, never written as flags.
"""

import json
import re
import sys
from collections import defaultdict
from graphlib import CycleError, TopologicalSorter
from pathlib import Path

from .portable import relative_path
from .kernel_gate import evidence
from .store import Store, write


ID = re.compile(r"[\w][\w.-]*")
FIELDS = {"statement", "source", "kind", "children", "via", "steps", "routes", "proof", "blocked", "retired"}
ACTIONS = {
    "split": "拆分",
    "prove": "证明",
    "compose": "合成父目标",
    "verify": "核验",
    "review": "复核原文",
    "repair": "修正证明",
    "connect": "核对实际引用",
    "mismatch": "核对目标陈述",
    "waiting": "等子目标",
    "blocked": "受阻",
    "done": "完成",
}


def require_text(value, label):
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{label} 必须是非空文本")
    return value


def proof_steps(value):
    if not isinstance(value, list):
        raise ValueError("证明步骤须为文本数组")
    return [require_text(step, "证明步骤") for step in value]


def archive_route(goal, reason):
    """Save a decision, not an alternative source of proof evidence."""
    previous = goal.get("routes", [])
    snapshot = dict(
        version=len(previous) + 1,
        via=goal["via"],
        children=goal.get("children", []),
        steps=goal.get("steps", []),
        reason=require_text(reason, "路线变更原因"),
    )
    goal["routes"] = [*previous, snapshot]


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"重复字段或目标 {key}")
        result[key] = value
    return result


def read_json(path):
    text = sys.stdin.read() if str(path) == "-" else path.read_text(encoding="utf-8")
    return json.loads(text, object_pairs_hook=unique_keys)


def workspace_path(project):
    require_text(project, "工作区")
    if "#" in project or not relative_path(project) or Path(project).as_posix() != project:
        raise ValueError(f"{project} 应写成工作区相对路径")
    return project


def reference(ref):
    project, sep, key = require_text(ref, "证明引用").partition("#")
    if not sep or not key or "#" in key:
        raise ValueError(f"{ref} 应写成 相对工作区路径#节点ID")
    return workspace_path(project), key


def matches(goal, ws, node):
    kinds = ("definition",) if goal.get("kind") == "definition" else ("lemma", "theorem")
    return (
        node.kind in kinds
        and node.literal_statement == goal["statement"]
        and ("source" not in goal or goal["source"] == (node.source or ws.workspace.source))
    )


class WorkspaceEvidence:
    """Read one workspace once, including reviews of upstream declarations."""

    def __init__(self, path):
        store = Store(path)
        self.workspace, nodes = store.load()
        self.nodes = {n.id: n for n in nodes}
        self.states = evidence(store, self.workspace, nodes)

    def closure(self, key, *, actual=False):
        todo, seen = [key], set()
        while todo:
            current = todo.pop()
            if current in seen:
                continue
            seen.add(current)
            node = self.nodes[current]
            refs = self.states[current].direct
            yield current
            if not actual:
                todo.extend(node.depends_on)
            todo.extend(refs or ())

    def readiness(self, key, *, reviewed=True):
        # A completed declaration may still depend on a rejected or stale review.
        for item in self.closure(key):
            status, review = self.states[item].status, self.states[item].review
            if status == "abandoned":
                return "blocked", item, "引用的声明已放弃"
            if status in ("blocked", "skeleton_valid", "locally_proved", "blueprint"):
                return "repair", item, status
            if status != "fully_verified":
                return "verify", item, status
            if reviewed and review != "已审":
                return ("repair" if review == "审查未通过" else "review"), item, review
        return "done", key, ""


def premises(items, key):
    """A nonempty collection adds no extra mathematical step."""
    todo, seen = list(reversed(items[key].get("children", []))), set()
    while todo:
        child = todo.pop()
        if child in seen:
            continue
        seen.add(child)
        g = items[child]
        if g.get("kind") == "group" and g.get("children"):
            todo.extend(reversed(g.get("children", [])))
        else:
            yield child


class Plan:
    """One root. Ordered, shared prerequisites. Only groups close by aggregation."""

    def __init__(self, path, data, *, reviewed=False):
        self.path = Path(path)
        if not isinstance(data, dict) or set(data) - {"validation"} != {"root", "goals"}:
            raise ValueError("计划须有 root 与 goals，可选 validation")
        mode = data.get("validation", "reviewed")
        if mode not in ("lean", "reviewed"):
            raise ValueError("validation 应为 lean 或 reviewed")
        self.validation = "reviewed" if reviewed else mode
        self.data = data
        self.root = require_text(data["root"], "root")
        self.goals = data["goals"]
        if not isinstance(self.goals, dict) or self.root not in self.goals:
            raise ValueError("找不到唯一的根目标")
        self.projects = {}
        self.items = dict(self.goals)
        self.parents = defaultdict(list)
        self.states = {}
        self.reasons = {}
        self.uncovered = {}
        self.targets = {}
        self._validate()

    @classmethod
    def load(cls, path, *, reviewed=False):
        return cls(path, read_json(Path(path)), reviewed=reviewed)

    def _resolve(self, ref):
        project, key = reference(ref)
        if project not in self.projects:
            path = (self.path.parent / project).resolve()
            for name in self.projects:
                if path == (self.path.parent / name).resolve():
                    raise ValueError(f"{project} 与 {name} 是同一个工作区，请统一引用")
            self.projects[project] = WorkspaceEvidence(path)
        ws = self.projects[project]
        if key not in ws.nodes:
            raise ValueError(f"找不到已登记节点 {ref}")
        return ws, ws.nodes[key]

    def _validate(self):
        bound, statements = {}, {}
        historical = defaultdict(set)
        self.retired = set()
        for key, g in self.goals.items():
            if not isinstance(key, str) or not ID.fullmatch(key) or not isinstance(g, dict):
                raise ValueError(f"非法目标 {key!r}")
            extra = g.keys() - FIELDS
            if extra:
                raise ValueError(f"{key} 未知字段 {sorted(extra)}")
            require_text(g.get("statement"), f"{key}.statement")
            text = " ".join(g["statement"].split())
            if text in statements:
                raise ValueError(f"{key} 重复了 {statements[text]} 的陈述，请复用已有目标或写清区别")
            statements[text] = key
            for name in ("source", "via", "proof", "blocked"):
                if name in g:
                    require_text(g[name], f"{key}.{name}")
            kind = g.get("kind", "claim")
            if kind not in ("claim", "leaf", "group", "definition"):
                raise ValueError(f"{key} 非法目标种类")
            children = g.get("children", [])
            if "children" in g:
                if (
                    not isinstance(children, list)
                    or not children
                    or not all(isinstance(c, str) and c for c in children)
                ):
                    raise ValueError(f"{key} 需要非空子目标列表")
                if kind == "leaf" or len(children) != len(set(children)):
                    raise ValueError(f"{key} 叶目标有子项或子目标重复")
            if "steps" in g:
                proof_steps(g["steps"])
                require_text(g.get("via"), "证明方案")
            if ("via" in g) != bool(children or "steps" in g):
                raise ValueError(f"{key} 拆分必须同时给出 children 和推回原目标的理由 via")
            if "routes" in g:
                if kind == "group" or not isinstance(g["routes"], list) or not g["routes"]:
                    raise ValueError(f"{key} 需要非空的历史方案列表")
                for version, old in enumerate(g["routes"], 1):
                    if (
                        not isinstance(old, dict)
                        or set(old) != {"version", "via", "steps", "children", "reason"}
                        or old["version"] != version
                        or not isinstance(old["children"], list)
                    ):
                        raise ValueError(f"{key} 第 {version} 版方案格式无效")
                    require_text(old["via"], "原方案")
                    require_text(old["reason"], "路线变更原因")
                    proof_steps(old["steps"])
                    for child in old["children"]:
                        if "#" in require_text(child, "历史子目标"):
                            reference(child)
                        elif child not in self.goals or child == key:
                            raise ValueError(f"{key} 历史子目标无效 {child}")
                        else:
                            historical[key].add(child)
            # A retired pair records the former route, never a proof or a
            # dependency. Only existing blocked claims and bound checks qualify.
            if "retired" in g:
                history = g["retired"]
                if not isinstance(history, dict) or not history or kind == "group":
                    raise ValueError(f"{key} 的旧路线须记录已反驳的辅助项")
                for old, check in history.items():
                    item = self.goals.get(old)
                    negation = self.goals.get(check) if isinstance(check, str) else None
                    if (
                        not isinstance(old, str)
                        or check != old + "-refutation"
                        or not isinstance(item, dict)
                        or not item.get("blocked")
                        or "proof" in item
                        or item.get("children")
                        or not isinstance(negation, dict)
                        or negation.get("kind", "claim") not in ("claim", "leaf")
                        or "blocked" in negation
                        or reference(negation.get("proof"))[1] != check
                        or old in children
                        or check in children
                    ):
                        raise ValueError(f"{key} 的旧路线缺少原项或否定检验")
                    self.retired.update((old, check))
            if "proof" in g:
                ref = g["proof"]
                if kind == "group" or ref in bound:
                    raise ValueError(f"{key} 不能绑定集合或重复绑定 {ref}，请复用已有目标")
                self._resolve(ref)
                bound[ref] = key
            for child in children:
                if "#" in child:
                    ws, n = self._resolve(child)
                    self.items[child] = dict(
                        statement=n.literal_statement,
                        proof=child,
                        source=n.source or ws.workspace.source,
                        title=n.title,
                    )
                    if n.kind == "definition":
                        self.items[child]["kind"] = "definition"
                elif child not in self.goals:
                    raise ValueError(f"{key} 引用了未知子目标 {child}")
                self.parents[child].append(key)
        for ref in bound.keys() & self.items.keys():
            raise ValueError(f"{ref} 已绑定到 {bound[ref]}，请按目标 ID 复用")
        graph = {
            k: [*v.get("children", []), *v.get("retired", {}), *v.get("retired", {}).values()]
            for k, v in self.items.items()
        }
        try:
            self.order = list(TopologicalSorter(graph).static_order())
        except CycleError as exc:
            raise ValueError("目标循环 " + " → ".join(exc.args[1])) from exc
        active = {k for k, _, _ in self.walk(self.root)}
        # History preserves detached subtrees without scheduling them, claiming
        # shared children, or requiring old edges to form an acyclic union.
        reached, todo = set(), [self.root]
        while todo:
            key = todo.pop()
            if key not in reached:
                reached.add(key)
                todo.extend(graph[key])
                todo.extend(historical.get(key, ()))
        orphans = set(self.goals) - reached
        if orphans:
            raise ValueError(f"存在无法从根到达的目标 {sorted(orphans)}")
        self.detached = set(self.items) - active
        if self.detached:
            for key, parents in self.parents.items():
                self.parents[key] = [k for k in parents if k in active]
        for key in self.order:
            g = self.items[key]
            self.states[key] = self._state(key, g)

    def premises(self, key):
        return premises(self.items, key)

    def inputs(self, key):
        for child in self.premises(key):
            g = self.items[child]
            if "proof" in g:
                yield g["proof"]

    def external_names(self, root):
        """Other projects' declarations required by a composition in this workspace."""
        names = {}
        for key, g in self.goals.items():
            if "proof" not in g:
                continue
            project, _ = reference(g["proof"])
            if (self.path.parent / project).resolve() != root:
                continue
            for ref in self.inputs(key):
                if reference(ref)[0] == project:
                    continue
                _, node = self._resolve(ref)
                name = node.lean_decl_name
                if name and names.setdefault(name, ref) != ref:
                    raise ValueError(f"跨工程声明 {name} 指向多个目标")
        return names.keys()

    def _state(self, key, g):
        children = g.get("children", [])
        if "blocked" in g:
            self.reasons[key] = g["blocked"]
            return "blocked"
        if any(self.states[c] != "done" for c in children):
            if all(self.states[c] in ("done", "blocked") for c in children):
                return "blocked"
            return "waiting"
        if g.get("kind") == "group":
            return "done" if children else "split"
        if "proof" not in g:
            return "compose" if children else ("prove" if g.get("kind") == "leaf" else "split")
        ref = g["proof"]
        project, _ = reference(ref)
        ws, n = self._resolve(ref)
        if key != ref and not matches(g, ws, n):
            self.reasons[key] = f"{ref} 的种类、原文或陈述与目标不一致"
            return "mismatch"
        action, item, reason = ws.readiness(n.id, reviewed=self.validation == "reviewed")
        if action != "done":
            self.targets[key] = f"{project}#{item}"
            self.reasons[key] = reason
            return action
        if not children:
            return "done"
        # A planned edge alone cannot certify a composition. Follow actual local
        # edges and compare imported declarations against the other project's type.
        actual = set(ws.closure(n.id, actual=True))
        records = [ws.states[k] for k in actual]
        imported = {k: v for row in records for k, v in (row.external or {}).items()}
        missing, audit = [], False
        for child in self.inputs(key):
            p, k = reference(child)
            if p == project:
                if k in actual and k != n.id:
                    continue
                audit |= any(row.direct is None for row in records)
            else:
                _, used = self._resolve(child)
                name = used.lean_decl_name
                if name in imported and imported[name] == used.header_hash:
                    continue
                audit |= any(row.external is None for row in records)
            missing.append(child)
        if audit:
            self.reasons[key] = f"缺少实际引用记录，核验 {project} 时加 --plan {self.path}"
            self.targets[key] = ref
            return "verify"
        if missing:
            self.uncovered[key] = sorted(missing)
            self.reasons[key] = f"{ref} 的实际引用没有覆盖 {sorted(missing)}"
            return "connect"
        return "done"

    def report(self, focus=None, *, extra_roots=()):
        """Walk each shared obligation once. A manual block prunes only that path."""
        start = focus or self.root
        if start not in self.items:
            raise ValueError(f"未知目标 {start}")
        ready, blocked, visited, scheduled = [], [], set(), {}
        # DFS keeps the ancestors of the next item on one trail. Copy it only
        # for returned tasks, so a single deep chain takes linear work.
        trail = []
        todo = [(key, 0) for key in extra_roots] + [(start, 0)]
        while todo:
            key, depth = todo.pop()
            if key in visited or self.states[key] == "done":
                continue
            visited.add(key)
            g, state = self.items[key], self.states[key]
            del trail[depth:]
            if state == "waiting" or (state == "blocked" and key not in self.reasons):
                trail.append(key)
                for child in reversed(g["children"]):
                    todo.append((child, depth + 1))
                continue
            packet = dict(
                id=key,
                action=state,
                path=trail + [key],
                parents=self.parents.get(key, []),
                statement=g["statement"],
            )
            if g.get("kind") == "definition":
                packet["kind"] = "definition"
            for field in ("source", "via", "steps", "children", "proof"):
                if field in g:
                    packet[field] = g[field]
            if trail or packet["parents"]:
                parent_id = trail[-1] if trail else packet["parents"][0]
                parent = self.items[parent_id]
                packet["return_to"] = dict(id=parent_id, statement=parent["statement"], via=parent["via"])
            if key in self.reasons:
                packet["reason"] = self.reasons[key]
            if key in self.targets:
                packet["target"] = self.targets[key]
                # A single verify covers the whole workspace. A rejected prerequisite
                # needs one repair even when several dependants point at it.
                target = reference(packet["target"])[0] if state == "verify" else packet["target"]
                if (state, target) in scheduled:
                    scheduled[state, target].setdefault("also_for", []).append(key)
                    continue
                scheduled[state, target] = packet
                ws, node = self._resolve(packet["target"])
                packet["declaration"] = dict(
                    file=node.lean_file,
                    decl=node.lean_decl_name,
                    statement=node.literal_statement,
                    source=node.source or ws.workspace.source,
                )
            if state in ("compose", "connect"):
                packet["inputs"] = []
                for ref in self.inputs(key):
                    _, n = self._resolve(ref)
                    packet["inputs"].append(dict(proof=ref, file=n.lean_file, decl=n.lean_decl_name))
            (blocked if state == "blocked" else ready).append(packet)
        return dict(
            root=self.root,
            goal=start,
            state=self.states[start],
            validation=self.validation,
            statement=self.items[start]["statement"],
            ready=ready,
            blocked=blocked,
        )

    def distribute(self, report, team, worker=None):
        """Partition one frontier. The manager owns the plan and unresolved overlaps."""
        if not isinstance(team, dict) or not team:
            raise ValueError("分工表须按执行者列出 workspace 和 goals")
        writers, scopes = {}, {}
        for name, entry in team.items():
            if (
                not isinstance(name, str)
                or not ID.fullmatch(name)
                or not isinstance(entry, dict)
                or set(entry) != {"workspace", "goals"}
            ):
                raise ValueError(f"执行者 {name} 需要 workspace 和 goals")
            project = workspace_path(entry["workspace"])
            path = (self.path.parent / project).resolve()
            if path in writers:
                raise ValueError(f"同一工作区只能由一位执行者写入：{writers[path]}、{name}")
            writers[path] = name
            goals = entry["goals"]
            if not isinstance(goals, list) or not goals:
                raise ValueError(f"{name} 需要至少一个目标范围")
            for key in goals:
                if not isinstance(key, str) or key not in self.goals or key in scopes:
                    raise ValueError(f"目标范围未知或重复 {key}")
                scopes[key] = name
        if worker is not None and worker not in team:
            raise ValueError(f"未知执行者 {worker}")

        # Propagate in parent-first order. An explicit assignment overrides
        # inherited ones. A shared, unbound claim with two owners stays unassigned.
        owners = defaultdict(set)
        for key in reversed(self.order):
            if key in self.detached:
                continue
            if key in scopes:
                owners[key] = {scopes[key]}
            if "blocked" not in self.items[key]:
                for child in self.items[key].get("children", []):
                    owners[child].update(owners[key])
        checks = {}
        for queue in ("ready", "blocked"):
            routed = []
            for task in report[queue]:
                choices = owners[task["id"]]
                ref = task.get("target") or task.get("proof")
                if ref:
                    project, _ = reference(ref)
                    writer = writers.get((self.path.parent / project).resolve())
                    # The first stale consumer can be outside the worker's
                    # mathematical scope. A workspace check is a separate job.
                    if task["action"] == "verify":
                        if worker is None or worker == writer:
                            checks[project] = dict(workspace=project, worker=writer, reason=task["reason"])
                        continue
                    choices = choices.intersection({writer})
                task["worker"] = next(iter(choices)) if len(choices) == 1 else None
                if len(choices) > 1:
                    task["shared_by"] = sorted(choices)
                if worker is None or task["worker"] == worker:
                    routed.append(task)
            report[queue] = routed
        report["workspace_checks"] = list(checks.values())
        if worker is not None:
            report.update(worker=worker, scope=team[worker])
        return report

    def contains(self, start, key):
        """Reachable in the active scope, including external proof references."""
        if start == self.root:
            return key in self.items and key not in self.detached
        return any(k == key for k, _, _ in self.walk(start))

    def view(self, start, depth=None):
        if start not in self.items:
            raise ValueError(f"未知目标 {start}")
        goals = {k: dict(self.items[k], state=self.states[k]) for k, _, _ in self.walk(start, depth)}
        return dict(root=self.root, goal=start, goals=goals, validation=self.validation)

    def walk(self, start, depth=None):
        todo, levels = [(start, 0)], {}
        while todo:
            key, level = todo.pop()
            # A shorter second route can expose children hidden by a depth limit.
            reuse = key in levels and (depth is None or levels[key] <= level)
            yield key, level, reuse
            if reuse:
                continue
            levels[key] = level
            if depth is None or level < depth:
                todo.extend((c, level + 1) for c in reversed(self.items[key].get("children", [])))

    def draft(self, key, ref, file, decl, title=None, kind=None, *, batch=()):
        """Create a tree --add payload without mutating the plan or proof workspace."""
        if key not in self.goals or (
            self.states[key] not in ("prove", "compose", "split")
            and not (key in batch and self.states[key] == "waiting")
        ):
            raise ValueError(f"{key} 不是可直接登记的目标")
        g = self.goals[key]
        if g.get("kind") == "group" or "proof" in g:
            raise ValueError(f"{key} 是集合或已绑定证明")
        definition = g.get("kind") == "definition"
        if kind is None:
            kind = "definition" if definition else "lemma"
        if definition != (kind == "definition"):
            raise ValueError(f"{key} 不能互换命题与定义的种类")
        project, node = reference(ref)
        if project in self.projects and node in self.projects[project].nodes:
            raise ValueError(f"{ref} 已登记，请核对后用 bind")
        local = [k for p, k in map(reference, self.inputs(key)) if p == project]
        for child in self.premises(key):
            if self.states[child] != "done":
                if child not in batch:
                    raise ValueError(f"{key} 仍缺少本批之外的前提 {child}")
                local.append(child)
        data = dict(
            id=node,
            title=title or key,
            kind=kind,
            literal_statement=g["statement"],
            lean_file=require_text(file, "Lean 文件"),
            lean_decl_name=require_text(decl, "声明名"),
            depends_on=local,
        )
        if "source" in g:
            data["source"] = g["source"]
        return data

    def batch(self, project, file, declarations, kind=None):
        """Draft connected claims in one workspace without marking any as done."""
        if not isinstance(declarations, dict) or not declarations:
            raise ValueError("需要从目标 ID 到 Lean 声明名的映射")
        if declarations.keys() - self.goals.keys():
            raise ValueError(f"未知目标 {sorted(declarations.keys() - self.goals.keys())}")
        nodes = [
            self.draft(k, f"{project}#{k}", file, declarations[k], kind=kind, batch=declarations)
            for k in self.order
            if k in declarations
        ]
        if len(set(declarations.values())) != len(nodes):
            raise ValueError("不能重复登记同一个 Lean 声明")
        return nodes

    def bind_many(self, bindings):
        """Validate the whole batch against one workspace snapshot."""
        new = self.goals.copy()
        for key, ref in bindings.items():
            if key not in self.goals:
                raise ValueError(f"未知或外部目标 {key}")
            if key in self.detached or key in self.retired:
                raise ValueError(f"{key} 属于旧路线，不能直接修改")
            ws, node = self._resolve(ref)
            if not matches(self.goals[key], ws, node):
                raise ValueError(f"{ref} 的种类、原文或陈述与 {key} 不一致")
            new[key] = dict(self.goals[key], proof=ref)
        return Plan(self.path, dict(self.data, goals=new))

    def resume_many(self, keys):
        """Reopen a chain of propagated waits as a single validated plan."""
        new = self.goals.copy()
        for key in keys:
            if key in self.detached or key in self.retired:
                raise ValueError(f"{key} 属于旧路线，不能直接修改")
            if key not in new or not new[key].get("blocked"):
                raise ValueError(f"{key} 未直接标记受阻，请先检查子目标")
            new[key] = dict(new[key])
            del new[key]["blocked"]
        return Plan(self.path, dict(self.data, goals=new))

    def change(self, key, action, value=None):
        """Validate a candidate copy before writing so a failed edit never loses a plan."""
        if action == "bind":
            return self.bind_many({key: value})
        if action == "resume":
            return self.resume_many([key])
        if key not in self.goals:
            raise ValueError(f"未知或外部目标 {key}")
        if key in self.detached or key in self.retired:
            raise ValueError(f"{key} 属于旧路线，不能直接修改")
        new = self.goals.copy()
        g = new[key] = dict(self.goals[key])
        if action in ("split", "extend", "route"):
            if "blocked" in g:
                raise ValueError(f"{key} 受阻，请先解除阻塞")
            if action == "split" and ("children" in g or self.states[key] == "done"):
                raise ValueError(f"{key} 已拆分或完成，补充缺失前提可用 --extend")
            if action == "extend" and "children" not in g:
                raise ValueError(f"{key} 尚未拆分，请省略 --extend")
            expected = {"via", "children", "steps", "reason"} if action == "route" else {"via", "children"}
            if (
                not isinstance(value, dict)
                or set(value) != expected
                or not isinstance(value["children"], list)
                or (not value["children"] and action != "route")
            ):
                raise ValueError("拆分须给出 via 和非空 children 数组")
            if action == "route":
                if g.get("kind") == "group" or "proof" in g:
                    raise ValueError("不能改换交付目录或已绑定证明的路线")
                if "via" in g:
                    archive_route(g, value["reason"])
                g["steps"] = proof_steps(value["steps"])
            children = list(g.get("children", [])) if action == "extend" else []
            for entry in value["children"]:
                if isinstance(entry, str):
                    children.append(entry)
                    continue
                if not isinstance(entry, dict):
                    raise ValueError("子目标须为 ID 或对象")
                if "retired" in entry or "routes" in entry:
                    raise ValueError("不能在拆分中指定旧路线")
                child = entry.copy()
                cid = require_text(child.pop("id", None), "子目标 ID")
                if cid in new:
                    raise ValueError(f"目标 {cid} 已存在，复用时只写 ID")
                new[cid] = child
                children.append(cid)
            if children:
                if g.get("kind") == "leaf":
                    del g["kind"]
                g["children"] = children
            else:
                g.pop("children", None)
                if g.get("kind") != "definition":
                    g["kind"] = "leaf"
            g["via"] = value["via"]
        elif action == "block":
            g["blocked"] = require_text(value, "受阻原因")
        else:
            raise ValueError(f"未知操作 {action}")
        return Plan(self.path, dict(self.data, goals=new))

    def save(self):
        write(self.path, self.data)


def register(commands):
    parser = commands.add_parser("plan", help="从根目标拆分、调度并检查回接证明")
    group = parser.add_subparsers(dest="action", required=True)

    def action(name, help_text):
        cmd = group.add_parser(name, help=help_text, description=help_text)
        cmd.add_argument("path", type=Path, help="计划 JSON 文件")
        cmd.add_argument("--json", action="store_true", help="输出结构化任务")
        return cmd

    init = action("init", "以一个待证问题创建目标计划")
    init.add_argument("id")
    init.add_argument("statement")
    init.add_argument("--source")
    init.add_argument(
        "--lean-only", action="store_true", help="以 Lean 内核和实际引用作为验收条件，单独保留原文复核"
    )
    init.add_argument("--kind", choices=("claim", "leaf", "group", "definition"), default="claim")
    show = action("show", "显示目标树和复用关系")
    show.add_argument("--depth", type=int)
    advance = action("next", "从当前证据推导下一项，默认只显示第一项")
    advance.add_argument("--all", action="store_true", help="列出全部当前可做的目标")
    advance.add_argument("--team", type=Path, help="按分工 JSON 中的工作区和目标范围分派，- 表示标准输入")
    advance.add_argument("--worker", help="仅查看分给指定执行者的任务，配合 --team 使用")
    check = action("check", "检查目标是否全部闭合，未完成时退出 1")
    for cmd in (advance, show, check):
        cmd.add_argument("--goal", help="只看指定子目标")
        cmd.add_argument("--reviewed", action="store_true", help="本次查询额外要求原文复核通过")
    split = action("split", "给出父目标如何由子目标推出，默认从标准输入读取 JSON")
    split.add_argument("--input", type=Path, default=Path("-"))
    split.add_argument("--extend", action="store_true", help="保留已有子目标，追加新前提并更新推导")
    draft = group.add_parser("draft", help="生成可直接送给 tree --add - 的节点 JSON")
    draft.add_argument("path", type=Path)
    draft.add_argument("--file", required=True, help="工作区内的 Lean 文件")
    draft.add_argument("--decl", required=True, help="完全限定声明名")
    draft.add_argument("--kind", choices=("lemma", "theorem", "definition"))
    draft.add_argument("--title")
    draft.add_argument("--init-workspace", metavar="TITLE", help="为首次登记附带工作区信息")
    batch = group.add_parser("batch", help="在已有工程中成批准备同一文件的父子证明，输出供 tree --add - 使用")
    batch.add_argument("path", type=Path)
    batch.add_argument("workspace", help="相对于计划文件的工作区路径")
    batch.add_argument("--file", required=True, help="工作区内的 Lean 文件")
    batch.add_argument("--kind", choices=("lemma", "theorem", "definition"))
    batch.add_argument("--input", type=Path, default=Path("-"), help="目标 ID 到 Lean 声明名的 JSON 映射")
    bind = action("bind", "绑定原文与陈述一致的 Lean 节点")
    block = action("block", "记录当前目标的具体障碍，继续其余分支")
    resume = action("resume", "解除指定目标的人工阻塞")
    for cmd in (split, draft, bind, block, resume):
        cmd.add_argument("id")
    for cmd in (draft, bind):
        cmd.add_argument("proof", help="相对计划文件的工作区路径#节点ID")
    block.add_argument("reason")


def display(plan, report, args):
    if not args.json and plan.validation == "lean":
        print("验收范围 · Lean 核验与实际引用，原文复核另计")
    if args.action == "show":
        if args.depth is not None and args.depth < 0:
            raise ValueError("层数必须非负")
        if args.json:
            print(json.dumps(plan.view(report["goal"], args.depth), ensure_ascii=False, indent=2))
        else:
            for key, level, reuse in plan.walk(report["goal"], args.depth):
                g = plan.items[key]
                label = g.get("title", g["statement"])
                line = f"↳ {key}（复用）" if reuse else f"[{ACTIONS[plan.states[key]]}] {key}  {label}"
                print("  " * level + line)
        return
    if not getattr(args, "all", False):
        report["ready"] = report["ready"][:1]
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return
    print(f"{report['goal']} · {ACTIONS[report['state']]} · {report['statement']}")
    if "worker" in report:
        scope = report["scope"]
        print("  执行者", report["worker"], "工作区", scope["workspace"], "范围", ", ".join(scope["goals"]))
        if not report["ready"]:
            print("  当前范围内没有可领取的数学任务")
    for job in report.get("workspace_checks", []):
        print("  工程核验", job["workspace"], job["worker"] or "待分配", job["reason"])
    for task in report["ready"] + report["blocked"]:
        if "worker" in task and "worker" not in report:
            print("  分工", task["worker"] or "待分配", ", ".join(task.get("shared_by", [])))
        print(f"  {ACTIONS[task['action']]}  " + " → ".join(task["path"]))
        if task["id"] != report["goal"]:
            print("  " + task["statement"])
        if task.get("source"):
            print("  原文", task["source"])
        if task.get("target") or task.get("proof"):
            print("  核对", task.get("target") or task["proof"])
        if task.get("declaration"):
            d = task["declaration"]
            print("  声明", d["decl"], d["file"])
            if task.get("target") != task.get("proof"):
                print("  依赖", d["statement"], d["source"] or "")
        if task.get("reason"):
            print("  原因", task["reason"])
        if task.get("via"):
            print("  合成", task["via"])
        for item in task.get("inputs", []):
            print("  调用", item["decl"], item["proof"], item["file"])
        if task.get("also_for"):
            print("  同时影响", ", ".join(task["also_for"]))
        if task.get("return_to"):
            print("  回到", task["return_to"]["id"], task["return_to"]["via"])
        if len(task["parents"]) > 1:
            print("  共用", ", ".join(task["parents"]))


def run(args):
    path, action = args.path, args.action
    if action == "init":
        if path.exists():
            raise ValueError(f"计划已存在 {path}")
        root = {"statement": args.statement, "kind": args.kind}
        if args.source is not None:
            root["source"] = args.source
        data = {"root": args.id, "goals": {args.id: root}}
        if args.lean_only:
            data["validation"] = "lean"
        plan = Plan(path, data)
        plan.save()
    else:
        plan = Plan.load(path, reviewed=getattr(args, "reviewed", False))
        if action == "batch":
            nodes = plan.batch(args.workspace, args.file, read_json(args.input), args.kind)
            print(json.dumps(nodes, ensure_ascii=False, indent=2))
            return 0
        if action == "draft":
            node = plan.draft(args.id, args.proof, args.file, args.decl, args.title, args.kind)
            data = [node]
            if args.init_workspace is not None:
                name = (path.parent / reference(args.proof)[0]).resolve().name
                workspace = dict(
                    id=name,
                    title=require_text(args.init_workspace, "工作区标题"),
                    lean_project_root=".",
                    root_node_id=node["id"],
                )
                data = dict(workspace=workspace, nodes=data)
            print(json.dumps(data, ensure_ascii=False, indent=2))
            return 0
        if action in ("split", "bind", "block", "resume"):
            value = (
                read_json(args.input)
                if action == "split"
                else (args.proof if action == "bind" else getattr(args, "reason", None))
            )
            op = "extend" if action == "split" and args.extend else action
            plan = plan.change(args.id, op, value)
            plan.save()
    report = plan.report(getattr(args, "goal", None))
    if action == "next":
        if args.worker is not None and not args.team:
            raise ValueError("--worker 需要 --team")
        if args.team:
            plan.distribute(report, read_json(args.team), args.worker)
    display(plan, report, args)
    return int(action == "check" and report["state"] != "done")
