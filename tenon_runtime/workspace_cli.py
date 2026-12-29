"""Terminal adapter for local Workspace calls. Project participants stay in tool_cli."""

import json
from pathlib import Path
import sys
import time

from .state import RunError, encode


def add_commands(add, tools, base):
    def options(cmd):
        cmd.add_argument("--input", help="操作参数 JSON 文件，- 从标准输入读取")
        cmd.add_argument("--output", type=Path, help="另存文件，不覆盖")
        cmd.set_defaults(local_operation=True)
        return cmd

    def field(cmd, *keys):
        for key in keys:
            cmd.add_argument("--" + key, type=int if key in ("version", "base") else str)

    def background(cmd):
        cmd.add_argument("--wait", action="store_true", help="等待已提交的任务，不重复提交")

    graph = options(add("graph", "证明图与递归依赖，使用稳定 ID 或显示编号"))
    field(graph, "node")
    graph.add_argument("--dependencies", action="store_true", default=None)
    graph.add_argument("--dependents", action="store_true", default=None)
    graph.add_argument("--depth", type=int)
    export = options(add("export", "导出已检查的工程或报告"))
    export.add_argument(
        "--format",
        dest="kind",
        default=None,
        choices=(
            "project",
            "readable",
            "bundle",
            "report",
            "tex",
            "tex-stats",
            "pdf",
            "pdf-stats",
            "full",
            "full-stats",
        ),
    )

    for group, description, actions in (
        (
            "project",
            "项目、委托及运行控制",
            "list snapshot create edit template inspect summary update control models mode budget quota doctor index events activity",
        ),
        ("revision", "委托修订", "info view revise"),
        ("collection", "项目分组", "list save dissolve move undo"),
        ("library", "项目 Lean 库", "list read source definitions accepted"),
        (
            "preset",
            "Lean 预设",
            "systems install list detail contents file export preview prepare publish restore import audit audit_status",
        ),
        ("settings", "新建项目默认设置", "show save"),
        (
            "connection",
            "模型连接与授权，密钥从标准输入读取",
            "list discover refresh login codex_logout save delete revoke defaults test probe authorize",
        ),
        (
            "pilot",
            "工作区助手，省略操作进入连续对话",
            "ask list new read cancel search confirm history settings manage",
        ),
        ("purge", "永久删除前在本终端确认", "preview delete status retry"),
    ):
        cmd = options(add(group, description))
        cmd.add_argument("operation", choices=actions.split(), **({"nargs": "?"} if group == "pilot" else {}))
        if group == "pilot":
            cmd.add_argument("text", nargs="?")
            field(cmd, "thread")
            cmd.add_argument("--detach", action="store_true")
        if group in ("pilot", "project"):
            cmd.add_argument("--start", action="store_true", default=None)
            cmd.add_argument("--file", action="append", type=Path)
        if group == "project":
            field(cmd, "problem", "title", "system-env")
            cmd.add_argument("--before", type=int)
        if group == "preset":
            cmd.add_argument("install_name", nargs="?", choices=["mathlib"])
            field(cmd, "id", "name", "base", "mode", "path", "token", "target")
            cmd.add_argument("--version", type=lambda s: int(s) if s.isdecimal() else s)
            cmd.add_argument("--scope", choices=("foundational", "all", "direct"))
            cmd.add_argument("--receipt", type=int)
            background(cmd)
        if group == "library":
            field(cmd, "goal", "id")
        if group == "connection":
            cmd.add_argument("provider", nargs="?", choices=["codex"])
            field(cmd, "version", "id")
        if group == "revision":
            field(cmd, "version")
        if group == "purge":
            field(cmd, "id", "job")
    for verb in ("axioms", "note"):
        cmd = options(tools["delivery"].add_parser(verb, parents=[base], help="交付核验 · " + verb))
        cmd.set_defaults(operation=verb)
        if verb == "note":
            field(cmd, "fingerprint")
        else:
            field(cmd, "goal", "axiom")
    # Keep all role-scoped reference.* tools, including reference list and search.
    for verb in (
        "shelf",
        "upload",
        "identify",
        "import",
        "resolve",
        "parse",
        "deep",
        "copy",
        "detail",
        "batch",
        "batch_status",
        "batch_retry",
        "manage",
    ):
        cmd = options(tools["reference"].add_parser(verb, parents=[base], help="工作区资料 · " + verb))
        cmd.set_defaults(operation=verb)
        if verb == "upload":
            cmd.add_argument("--file", type=Path, required=True)
        field(cmd, "id", "key", "job", "query")
        if verb.startswith("batch"):
            background(cmd)


def _login(ws, data):
    version = data.get("version")
    if version is None:
        version = ws.call("connection.list")["version"]
    ticket = ws.call("connection.codex_login", version=version, device=True)["ticket"]
    shown = False
    try:
        while True:
            state = ws.call("connection.codex_status", ticket=ticket)
            if state["status"] == "waiting" and not shown:
                print(state["url"], state["code"], file=sys.stderr, flush=True)
                shown = True
            if state["status"] == "complete":
                return state
            if state["status"] not in ("starting", "waiting"):
                raise RunError(state.get("error", "登录未完成"))
            time.sleep(0.4)
    except KeyboardInterrupt:
        ws.call("connection.codex_cancel", ticket=ticket)
        raise


def _reply(view):
    if view["status"] == "error":
        raise RunError(view["error"] or "对话助手请求中断")
    return "\n".join(
        m.get("text", "") + ("\n" + encode(m["card"]) if m.get("card") else "")
        for m in view["messages"][-1:]
        if m["role"] == "pilot"
    )


def _terminal(ws, params):
    if not sys.stdin.isatty():
        raise RunError("请使用 pilot ask 提交问题")
    while True:
        try:
            line = input("You › ").strip()
        except EOFError:
            return
        if line in ("/exit", "/quit"):
            return
        if line:
            view = ws.wait("pilot.send", ws.call("pilot.send", message=line, **params), **params)
            params["thread"] = view["thread"]["id"]
            print(_reply(view))


def command(home, args, output):
    from .workspace import Workspace

    ws = Workspace.open(home)
    group, verb = args.command, getattr(args, "operation", None)
    data = {}
    if args.input:
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text(encoding="utf-8")
        data = json.loads(raw)
        if not isinstance(data, dict) or "action" in data:
            raise RunError("请输入操作参数对象")
    for name in (
        "run",
        "id",
        "thread",
        "fingerprint",
        "version",
        "receipt",
        "base",
        "start",
        "title",
        "system_env",
        "problem",
        "name",
        "mode",
        "target",
        "key",
        "path",
        "token",
        "job",
        "query",
        "goal",
        "axiom",
        "node",
        "depth",
        "before",
        "dependencies",
        "dependents",
        "kind",
    ):
        if (v := getattr(args, name, None)) is not None:
            if name in data and data[name] != v:
                raise RunError("参数冲突 " + name)
            data[name] = v
    if group in ("graph", "export"):
        group, verb = "project", group
    if verb == "manage":
        verb = data.pop("operation", "")
        if not isinstance(verb, str) or not verb:
            raise RunError("请在输入中指定 operation")
    if group == "reference":
        if verb == "upload":
            data["file"] = ws.attachment(args.file, partial=True)
        elif verb == "shelf":
            verb = "list"
            data["run"] = "@library"
    if group == "preset":
        if verb == "install":
            if args.install_name != "mathlib":
                raise RunError("请指定 mathlib")
            verb = "install_mathlib"
        if args.scope:
            data["mode"] = "basic" if args.scope == "foundational" else args.scope
    if group == "connection":
        if verb == "login":
            return output(_login(ws, data))
        if verb == "refresh":
            verb = "codex_refresh"
        if (
            verb in ("save", "test", "probe")
            and args.input != "-"
            and (data.get("connection") or {}).get("key")
        ):
            raise RunError("API Key 请通过 --input - 输入")
    if group in ("project", "pilot") and getattr(args, "file", None):
        data["files"] = [ws.attachment(p) for p in args.file]
    if group == "pilot":
        if not verb:
            return _terminal(ws, data)
        if verb == "ask":
            verb = "send"
            if args.text:
                data["message"] = args.text
        elif verb == "confirm":
            verb = "confirm_draft"
            if args.text:
                data["proposal"] = args.text
        elif verb in ("list", "history", "search"):
            if verb == "history":
                verb = "list"
            if args.text:
                data["q" if verb == "list" else "query"] = args.text
    if group == "purge" and verb in ("preview", "delete"):
        data.setdefault("kind", "project")
        if data["kind"] == "project" and "run" in data:
            data["id"] = data.pop("run")
        result = ws.call("purge.preview", **data)
        token = result.pop("token", None)
        if verb == "preview" or not token:
            return output(result)
        print(encode(result), file=sys.stderr)
        if not sys.stdin.isatty() or input("请输入 DELETE 确认永久删除 › ") != "DELETE":
            raise RunError("未确认删除")
        return output(ws.call("purge.confirm", token=token))
    op = group + "." + verb
    if getattr(args, "wait", False) and op not in (
        "preset.audit",
        "preset.audit_status",
        "reference.batch",
        "reference.batch_status",
        "reference.batch_retry",
    ):
        raise RunError("此操作不支持等待")
    result = ws.call(op, **data)
    if (op in ("pilot.send", "pilot.organize") and not args.detach) or getattr(args, "wait", False):
        result = ws.wait(op, result, **data)
        if op == "pilot.send" and not args.json and not args.output:
            return output(result, _reply(result))
    if isinstance(result, tuple):
        if isinstance(result[0], bytes):
            body, _, name, *_ = result
        else:
            name, body = result
        path = args.output or Path(name).name
        with Path(path).open("xb") as stream:
            stream.write(body)
        result = dict(path=str(path), bytes=len(body))
    elif args.output:
        with args.output.open("x", encoding="utf-8") as stream:
            stream.write(encode(result) + "\n")
        result = dict(path=str(args.output))
    output(result)
