"""CLI bindings for the same catalogue used by Session.call."""

import argparse
import json
import os
from pathlib import Path
import sys

from .session import Session
from .state import RunError
from .tools import TOOLS


def add_tools(commands, base):
    common = argparse.ArgumentParser(add_help=False, parents=[base], argument_default=argparse.SUPPRESS)
    common.add_argument("--task", help="本轮目标 ID")
    common.add_argument("--workspace", help="工作区，优先由任务绑定确定")
    common.add_argument("--token-out", type=Path, help="登记参与者时写入新凭据文件，拒绝覆盖")
    listing = commands.add_parser("tools", parents=[common], help="列出当前角色可用工具")
    listing.add_argument("--all", action="store_true", help="离线查看完整工具目录，不代表已有权限")
    listing.set_defaults(tool_name="role.tools")
    call = commands.add_parser("call", parents=[common], help="调用一项已授权工具，参数为 JSON")
    call.add_argument("tool_name", metavar="TOOL", help="例如 proof.edit，目录见 tenon tools --all")
    data = call.add_mutually_exclusive_group()
    data.add_argument("--args", default="{}", help="参数对象，默认 {}")
    data.add_argument("--input", help="参数文件，- 表示读取标准输入")
    groups = {}
    exclusive = {"lean.search": ("query?", "queries?"), "leanblock.use": ("decl?", "decls?")}
    for name, spec in TOOLS.items():
        group, verb = name.split(".")
        if group not in groups:
            parent = commands.add_parser(group, parents=[common], help=f"{group} 工具")
            groups[group] = parent.add_subparsers(required=True)
        sub = groups[group].add_parser(
            verb,
            help=spec.description,
            description=spec.description,
            parents=[common],
            argument_default=argparse.SUPPRESS,
        )
        sub.set_defaults(tool_name=name)
        alternatives = exclusive.get(name)
        terms = sub.add_mutually_exclusive_group(required=True) if alternatives else None
        for key, kind in TOOLS[name].parameters.items():
            fields = {"required": not key.endswith("?")}
            if kind is bool:
                fields["action"] = "store_true"
            elif isinstance(kind, tuple):
                fields["choices"] = (*kind, "director") if "manager" in kind else kind
            elif kind in (list, dict):
                fields.update(type=json.loads, help="JSON 数组或对象")
            else:
                fields["type"] = kind
            target = terms if terms and key in alternatives else sub
            target.add_argument("--" + key.rstrip("?").replace("_", "-"), **fields)

    return groups


def credentials(args):
    return dict(
        actor=getattr(args, "actor", None),
        role=getattr(args, "role", None),
        token_file=getattr(args, "token_file", None) or os.environ.get("TENON_TOKEN_FILE"),
    )


def _params(args):
    if args.command == "call":
        path = getattr(args, "input", None)
        data = (
            sys.stdin.read()
            if path == "-"
            else Path(path).read_text(encoding="utf-8")
            if path is not None
            else getattr(args, "args", "{}")
        )
        values = json.loads(data)
        if not isinstance(values, dict):
            raise RunError("参数必须是 JSON 对象")
    else:
        keys = [k.rstrip("?") for k in TOOLS[args.tool_name].parameters]
        values = {key: getattr(args, key) for key in keys if hasattr(args, key)}
    for key in ("workspace", "task"):
        if hasattr(args, key):
            if key in values:
                raise RunError(f"不要重复提供 {key}")
            values[key] = getattr(args, key)
    return values


def invoke(db, args):
    if args.command == "tools" and getattr(args, "all", False):
        return [spec.public() for spec in TOOLS.values()]
    creds = credentials(args)
    path = creds.pop("token_file")
    token = Path(path).expanduser().read_text(encoding="utf-8").strip() if path else None
    with Session._cli(db, token=token, **creds) as session:
        params = _params(args)
        destination = getattr(args, "token_out", None)
        if args.tool_name == "actor.register" and session.actor.role == "owner":
            if not destination:
                raise RunError("请用 --token-out 指定新的凭据文件")
            destination = destination.expanduser()
            fd = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            try:
                with os.fdopen(fd, "w", encoding="utf-8") as out:
                    result = session.call(args.tool_name, **params)
                    out.write(result.pop("token") + "\n")
            except BaseException:
                destination.unlink(missing_ok=True)
                raise
            return dict(result, token_file=str(destination))
        if destination and args.tool_name != "actor.register":
            raise RunError("--token-out 仅用于 actor.register")
        return session.call(args.tool_name, **params)


def brief(entries, *, show_roles=False):
    lines = []
    for spec in entries:
        fields = ["--" + key.replace("_", "-") for key in spec["required"]]
        if spec["requires_task"]:
            fields.insert(0, "--task")
        roles = "  [" + ", ".join(spec["roles"]) + "]" if show_roles else ""
        lines.append(f"{spec['name']:<20}  {spec['description']}  {' '.join(fields)}".rstrip() + roles)
    return "\n".join(lines)
