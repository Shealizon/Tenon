"""Data-only Tenon tool catalogue, shared by Python, the CLI and Codex."""

from dataclasses import dataclass, field
import json
from typing import Tuple

from .declarations import MODULE
from .state import RunError


class SerializedEdit(RunError):
    """The ledger can distinguish a misencoded action without logging its text."""


_TOOL_ROLES = ("owner", "manager", "prover", "verifier", "observer")
# Doctor only sees the incident supplied by the scheduler. It has no tools.
ROLES = (*_TOOL_ROLES, "doctor")
_READ = ("owner", "manager", "prover", "observer")
_MANAGE = ("manager",)
_PROVE = ("prover",)
_WORK = ("manager", "prover")
_OWNER = ("owner",)

# Keys with a trailing '?' are optional. task/workspace are always routing
# parameters, never part of model-controlled identity or tool-specific data.
LIBRARIES = ("project", "lean", "mathlib", "all")
LEAN_SEARCH_TERMS = 12
SEARCH = {"query": str, "limit?": int}
BLOCK = {"decl": str, "signature": str, "body": str, "revision?": int}
BLOCK_TOOLS = ("claim.create", "definition.create", "leanblock.use", "leanblock.reset")
READ = {"start?": int, "end?": int}
INCLUDE = ("statement", "proof", "refs")
_ELEMENTS = {
    "items": {"goal": str, "short_name?": str, "statement": str, "start": int, "end": int},
    "modules": dict(file=str, decl=str, header=str),
    "parts": dict(decl=str, body=str),
}


def independent_read(name, args, *, paper):
    """Inputs a project commit cannot change. Never include mixed-library or LSP queries."""
    if name in ("source.read", "source.search"):
        return paper
    return args.get("library") == "mathlib" and (
        name in ("file.read", "file.search", "file.list", "lean.search")
        or (name == "lean.definition" and args.get("mode") == "source")
    )


@dataclass(frozen=True)
class Tool:
    name: str
    roles: Tuple[str, ...]
    description: str
    parameters: dict = field(default_factory=dict)
    writes: bool = False
    requires_task: bool = False

    def public(self):
        return dict(
            name=self.name,
            roles=list(self.roles),
            description=self.description,
            writes=self.writes,
            requires_task=self.requires_task,
            parameters={
                k.rstrip("?"): schema(v, k.rstrip("?"), strict=False) for k, v in self.parameters.items()
            },
            required=[k for k in self.parameters if not k.endswith("?")],
        )


TOOLS = {
    tool.name: tool
    for tool in (
        Tool("scope.show", ("owner", "manager", "observer"), "查看本轮的用户委托及来源"),
        Tool(
            "scope.assign",
            _OWNER,
            "固定委托范围并交给内置 Manager",
            {"items": list, "assumptions": str, "instruction": str},
            writes=True,
        ),
        Tool("delivery.show", ("owner", "manager", "observer"), "逐项查看委托范围内的核验结果"),
        Tool("reference.list", _READ, "项目参考资料和编号"),
        Tool("reference.search", _READ, "检索项目资料，id 为空跨库检索", {"id": str, "query": str}),
        Tool(
            "reference.acquire",
            ("owner", "manager"),
            "按书目键、arXiv 号、DOI 或题名获取缺失的公开文献",
            {"query": str},
            writes=True,
        ),
        Tool(
            "reference.index",
            _READ,
            "查定理、标签或书目，start 为偏移量，query 为空列出索引",
            {"id": str, "scope": ("math", "bibliography"), "query": str, "start": int},
        ),
        Tool(
            "reference.read",
            _READ,
            "按行读原文，digest 为空用首选版本，长段用 next_cursor 续读",
            {"id": str, "digest": str, "start": int, "end": int, "cursor": str},
        ),
        Tool(
            "reference.annotate",
            ("owner", *_WORK),
            "补充带来源的文献注释",
            {"id": str, "field": ("note", "bibliography", "summary"), "value": str},
            writes=True,
        ),
        Tool(
            "reference.cite",
            _WORK,
            "将资料版本与行号关联到当前命题",
            {"id": str, "digest": str, "line": int},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "source.read",
            _READ,
            "按行、标签或章节阅读原文，支持续读",
            {**READ, "label?": str, "section?": str, "include?": list, "cursor?": str},
        ),
        Tool(
            "source.search", _READ, "在原文或指定章节中分页搜索", {**SEARCH, "section?": str, "cursor?": str}
        ),
        Tool("file.list", _READ, "列出工作区文件", {"library?": LIBRARIES[:-1], "limit?": int}),
        Tool("file.read", _READ, "读取工作区文件", {"file": str, "library?": LIBRARIES[:-1], **READ}),
        Tool("file.search", _READ, "搜索工作区文件", {**SEARCH, "library?": LIBRARIES}),
        Tool("plan.show", _READ, "查看目标及其依赖"),
        Tool("plan.next", _READ, "查看可推进的目标"),
        Tool("plan.check", _READ, "检查计划完成情况"),
        Tool(
            "plan.split",
            _MANAGE,
            "拆分目标或补充依赖",
            {"via": str, "children": list, "extend?": bool},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "plan.route",
            _MANAGE,
            "为本层建立或调整方案和直接依赖声明。仍有未结项且仅删已证边时，"
            "用 task.context 读取 task.children，children 按原顺序列出保留项，须保留全部未结项",
            {"via": str, "children": list, "steps": list, "target?": dict, "reason?": str},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "plan.replan",
            _MANAGE,
            "替换正式证伪的子目标，保留有效前提",
            {"via": str, "children": list},
            writes=True,
            requires_task=True,
        ),
        Tool("plan.bind", _MANAGE, "绑定目标与证明", {"ref": str}, writes=True, requires_task=True),
        Tool(
            "task.assign",
            _MANAGE,
            "分配任务",
            {"agent": str, "instruction": str},
            writes=True,
            requires_task=True,
        ),
        Tool("task.release", _MANAGE, "交回待处理的分工", {"reason?": str}, writes=True, requires_task=True),
        Tool(
            "task.context",
            _READ,
            "读取任务上下文或接口变化",
            {"view?": ("full", "interfaces", "parent", "history"), "since?": str, "offset?": int, "query?": str},
            requires_task=True,
        ),
        Tool(
            "task.propose",
            _PROVE,
            "向 Manager 报告证明缺口",
            {"message": str, "category?": ("lemma", "premise", "definition", "statement", "commission")},
            writes=True,
            requires_task=True,
        ),
        Tool("task.block", _MANAGE, "登记任务阻碍", {"reason": str}, writes=True, requires_task=True),
        Tool(
            "task.refute",
            _MANAGE,
            "保留原声明并另建其否定的检验任务",
            {"reason": str},
            writes=True,
            requires_task=True,
        ),
        Tool("task.resume", _MANAGE, "解除任务阻碍", writes=True, requires_task=True),
        Tool(
            "lean.search",
            _READ,
            "搜索 Lean 源码或声明，query 与 queries 二选一",
            {
                "query?": str,
                "queries?": list,
                "library?": LIBRARIES,
                "limit?": int,
                "view?": ("text", "declarations"),
                "module?": str,
            },
        ),
        Tool(
            "lean.definition",
            _READ,
            "查看 Lean 类型或递归读取定义源码",
            {"name": str, "library?": LIBRARIES, "mode?": ("type", "source"), "depth?": int},
        ),
        Tool("lean.types", _READ, "批量检查当前导入下的声明类型", {"names": list}),
        Tool(
            "lean.goals",
            _WORK,
            "查看当前证明目标",
            {"line?": int, "column?": int, "proof?": str},
            requires_task=True,
        ),
        Tool("lean.check", _WORK, "试编译当前候选", {"proof?": str}, requires_task=True),
        Tool(
            "lean.diagnostics", _READ, "读取 Lean 诊断，按 cursor 和 offset 续读复诊",
            {"cursor?": str, "offset?": int}, requires_task=True,
        ),
        Tool(
            "proof.declare",
            _MANAGE,
            "登记待证声明与可选的辅助模块",
            {"file": str, "decl": str, "header": str, "modules?": list},
            writes=True,
            requires_task=True,
        ),
        Tool("proof.read", _READ, "读取任务的证明草稿", requires_task=True),
        Tool(
            "proof.previous", _OWNER, "本地只读查看上次长稿，或指定 revision 查看已归档的完整多文件稿",
            {"revision?": int}, requires_task=True,
        ),
        Tool(
            "claim.create", _PROVE, "在任务草稿中新建或修改辅助命题", BLOCK, writes=True, requires_task=True
        ),
        Tool(
            "definition.create", _PROVE, "在任务草稿中新建或修改定义", BLOCK, writes=True, requires_task=True
        ),
        Tool(
            "leanblock.use",
            _PROVE,
            "按全名复用已核验声明，decl 单项或 decls 数组，草稿累计最多 8 项",
            {"decl?": str, "decls?": list, "revision?": int, "base?": str},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "leanblock.reset",
            _PROVE,
            "撤回当前草稿中自行添加的声明和复用项",
            {"revision?": int},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "proof.edit",
            _PROVE,
            "保存证明草稿。替换多文件稿已有正文须按返回的 revision、base、confirm 显式确认。",
            {"proof": str, "revision?": int, "parts?": list, "base?": str, "check?": bool, "confirm?": str},
            writes=True,
            requires_task=True,
        ),
        Tool(
            "proof.submit",
            _PROVE,
            "提交证明候选",
            {"proof?": str, "revision?": int, "message?": str, "parts?": list, "base?": str},
            writes=True,
            requires_task=True,
        ),
        Tool("verify.run", ("verifier",), "执行独立核验", {"partial?": bool}, writes=True),
        Tool("verify.status", _TOOL_ROLES, "查看核验结果"),
        Tool(
            "log.query",
            _READ,
            "查询运行日志",
            {
                "after?": int,
                "limit?": int,
                "by?": str,
                "tool?": str,
                "as_role?": ROLES,
                "call_id?": str,
                "outcome?": ("success", "denied", "failed"),
            },
        ),
        Tool("role.tools", _TOOL_ROLES, "列出当前角色可用的工具"),
        Tool(
            "actor.register",
            _OWNER,
            "登记参与者并签发凭据",
            {"name": str, "kind": ("human", "llm", "program")},
            writes=True,
        ),
        Tool(
            "role.grant",
            _OWNER,
            "授予角色和范围",
            {"name": str, "grant": ("manager", "prover", "observer")},
            writes=True,
        ),
        Tool(
            "role.revoke",
            _OWNER,
            "撤销角色和范围",
            {"name": str, "grant": ("manager", "prover", "observer")},
            writes=True,
        ),
        Tool("role.list", _OWNER, "查看参与者和授权"),
        Tool(
            "decision.resolve",
            _OWNER,
            "答复待确认决策",
            {"number": int, "state": ("approved", "rejected"), "note?": str},
            writes=True,
        ),
        Tool(
            "run.control",
            _OWNER,
            "控制本轮运行",
            {
                "request": ("pause", "drain", "stop", "resume", "recheck"),
                "extra_turns?": int,
                "fresh?": bool,
                "fresh_task?": str,
                "plan_task?": str,
            },
            writes=True,
        ),
    )
}


def schema(kind, field=None, *, strict=True):
    if isinstance(kind, tuple):
        return {"type": "string", "enum": list(kind)}
    if kind is list and field in ("queries", "names", "decls", "include"):
        return {"type": "array", "items": schema(INCLUDE if field == "include" else str)}
    if kind is list and field in _ELEMENTS:
        members = _ELEMENTS[field]
        required = [k.rstrip("?") for k in members if strict or not k.endswith("?")]
        properties = {k.rstrip("?"): schema(v) for k, v in members.items()}
        return dict(
            type="array",
            items=dict(type="object", required=required, properties=properties, additionalProperties=False),
        )
    return {"type": {str: "string", int: "integer", bool: "boolean", list: "array", dict: "object"}[kind]}


def _body(value):
    # Parse only entire JSON envelopes. Do not match words, comments, tactic
    # braces or arbitrary array literals. Also catch string-encoded envelopes.
    if not isinstance(value, str):
        raise RunError("正文必须为字符串")
    raw = value.lstrip("\ufeff \t\r\n")
    structured = False

    def obj(mapping):
        nonlocal structured
        structured |= bool(mapping)
        return mapping

    try:
        while raw.startswith(("{", "[", '"')):
            decoded = json.loads(raw, object_hook=obj, parse_int=str)
            if not isinstance(decoded, str):
                break
            raw = decoded.lstrip("\ufeff \t\r\n")
    except ValueError:
        return  # Incomplete tactic bodies are still editable.
    except RecursionError:
        raise SerializedEdit("结构嵌套过深，未保存。") from None
    if structured:
        raise SerializedEdit("局部修改等结构化对象不能作为正文保存。请按工具参数分字段提交。")


def validate(name, args):
    params = TOOLS[name].parameters
    if set(args) - {k.rstrip("?") for k in params}:
        raise RunError(f"{name} 含有未声明的参数")
    for key, kind in params.items():
        k = key.rstrip("?")
        if k not in args:
            if key.endswith("?"):
                continue
            raise RunError(f"{name} 缺少参数 {k}")
        value = args[k]
        if isinstance(kind, tuple):
            if value not in kind:
                raise RunError(f"{name}.{k} 取值须为 {'、'.join(kind)}")
        elif type(value) is not kind:
            raise RunError(f"{name}.{k} 需要 {schema(kind)['type']}")
        if isinstance(value, str) and (
            "\0" in value
            or len(value) > 200000
            or (
                key == k
                and k != "proof"
                and not value.strip()
                and (name, k)
                not in {
                    ("reference.search", "id"),
                    ("reference.index", "query"),
                    ("reference.read", "digest"),
                    ("reference.cite", "digest"),
                    ("reference.read", "cursor"),
                }
            )
        ):
            raise RunError(f"{name}.{k} 字符串无效或过长")
        if kind is int and not 0 <= value <= 2**63 - 1:
            raise RunError(f"{name}.{k} 需要非负整数")
    if name == "proof.edit":
        _body(args["proof"])
        for part in args.get("parts", []):
            if isinstance(part, dict):
                _body(part.get("body"))
        if "confirm" in args and not (args["confirm"] and "revision" in args and args.get("base")):
            raise RunError("整稿确认必须同时指定 revision、base、confirm。")
    if name in ("claim.create", "definition.create"):
        _body(args["body"])
    if name == "lean.diagnostics" and ("offset" in args) != ("cursor" in args):
        raise RunError("读取复诊页需要同时提供 cursor 和 offset")
    if name == "task.context":
        if "offset" in args and args.get("view") not in ("parent", "history"):
            raise RunError("offset 仅用于读取上级陈述或历史索引")
        if "query" in args and args.get("view") != "history":
            raise RunError("query 仅用于历史索引")
    if name == "reference.acquire" and (len(args["query"]) > 512 or not args["query"].isprintable()):
        raise RunError("请提供单条书目键、arXiv 号、DOI 或题名，限 512 字符")
    if name == "leanblock.use":
        if ("decl" in args) == ("decls" in args):
            raise RunError("decl 与 decls 须且只能提供一个")
        names = args["decls"] if "decls" in args else [args["decl"]]
        if not 1 <= len(names) <= 8 or any(
            type(n) is not str or len(n) > 200000 or not MODULE.fullmatch(n) or n.startswith("_root_.")
            for n in names
        ):
            raise RunError("请提供 1 至 8 个声明全名")
        if sum(map(len, names)) > 200000:
            raise RunError("复用声明列表过长")
        if len(set(names)) != len(names):
            raise RunError("复用声明不能重复")
    if name == "lean.search":
        if ("query" in args) == ("queries" in args):
            raise RunError("query 与 queries 须且只能提供一个")
        terms = args["queries"] if "queries" in args else [args["query"]]
        size = 1024 if "queries" in args or args.get("view") == "declarations" else 200000
        if not 1 <= len(terms) <= LEAN_SEARCH_TERMS:
            raise RunError(f"本次有 {len(terms)} 个搜索词，每次允许 1 至 {LEAN_SEARCH_TERMS} 个")
        if any(
            not isinstance(q, str) or not q.strip() or len(q) > size or any(c in q for c in "\0\r\n")
            for q in terms
        ):
            raise RunError(f"搜索词须为不超过 {size} 字符的单行非空文本")
    if name == "source.read" and any(k not in INCLUDE for k in args.get("include", [])):
        raise RunError("include 只允许 statement、proof 和 refs")
    if name in ("plan.split", "plan.replan"):
        if (name == "plan.split" and not args["children"]) or any(
            not isinstance(c, str)
            and not (
                isinstance(c, dict)
                and {"id", "statement"} <= set(c)
                and set(c) <= {"id", "statement", "source", "kind"}
                and all(isinstance(v, str) for v in c.values())
            )
            for c in args["children"]
        ):
            raise RunError("children 需要一层子目标对象或引用")
