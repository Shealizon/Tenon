"""User commands for independent proof runs. Compatible with the old Tenon CLI."""

import argparse
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import sys
import time

from . import budget, feedback, slots
from . import connections
from .codex import DEFAULT_MODEL, CodexError
from .proof import ProofError
from .report import budget_lines, budget_snapshot, delivery_markdown, markdown, review
from .scheduling import DEFAULT_MODE, MODES, effective_mode
from .session import Session
from .startup import STRATEGIES, StartOptions, _limits, codex_path, start
from .state import FINISHED, LIVE, RUN_ID, Journal, RunError, encode, home_path, run_ids, run_path, set_mode
from .tool_cli import add_tools, brief, credentials, invoke
from .version import __version__


LEGACY = {"plan", "tree", "check", "verify", "hot", "attest", "replay", "note", "run"}
MODE_HELP = "运行模式。economy 经济，fast 效率。保留证明策略、预算与并发上限"


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError("需要正整数")
    return n


def _optional_limit(value):
    if value.lower() == "off":
        return None
    try:
        return int(value)
    except ValueError:
        raise argparse.ArgumentTypeError("请输入整数，或用 off 关闭此项") from None


def _budget_options(cmd, *, initial=False):
    group = cmd.add_argument_group("运行预算", "任一条件触发后暂停新请求。可选限制用 off 关闭。")
    group.add_argument(
        "--max-api-cents",
        type=_optional_limit,
        default=argparse.SUPPRESS,
        metavar="N|off",
        help="自动请求的 API 费用上限（人民币分，按本机配置估算）",
    )
    group.add_argument(
        "--max-tokens",
        type=_optional_limit,
        default=argparse.SUPPRESS,
        metavar="N|off",
        help="本轮所有角色累计 Token 上限",
    )
    group.add_argument(
        "--max-responses",
        type=_optional_limit,
        default=argparse.SUPPRESS,
        metavar="N|off",
        help="成功返回结构化响应的轮数上限，失败不计",
    )
    group.add_argument(
        "--min-remaining-percent",
        type=_optional_limit,
        default=argparse.SUPPRESS,
        metavar="1–100|off",
        help="任一订阅窗口的剩余百分比达到或低于该值时暂停",
    )
    group.add_argument(
        "--max-turns",
        type=positive,
        default=StartOptions.max_turns if initial else argparse.SUPPRESS,
        metavar="N",
        help="自动请求保护上限（新运行默认 60），含重试，不含等待。低于响应上限时会先触发请求保护",
    )


def _slot_options(cmd, *, initial=False):
    cmd.add_argument(
        "--max-agents",
        type=int,
        choices=range(1, slots.MAX_SLOTS + 1),
        default=StartOptions.max_agents if initial else argparse.SUPPRESS,
        help="所有角色共享的模型并发上限，等待和工具执行不占名额",
    )
    cmd.add_argument(
        "--lean-slots",
        type=lambda s: 0 if s.lower() == "auto" else int(s),
        choices=range(slots.MAX_SLOTS + 1),
        default=StartOptions.lean_slots if initial else argparse.SUPPRESS,
        metavar=f"auto|1–{slots.MAX_SLOTS}",
        help="Lean 核验并发上限，默认自动",
    )


def parser():
    base = argparse.ArgumentParser(add_help=False, argument_default=argparse.SUPPRESS)
    base.add_argument("--home", type=Path, help="本地运行数据目录，默认读取 TENON_HOME")
    base.add_argument("--run", help="运行 ID，多轮时需显式指定")
    base.add_argument("--json", action="store_true", help="输出 JSON")
    base.add_argument(
        "--session-key",
        action="store_true",
        help="为当前临时连接读取一次密钥（终端隐藏输入，或标准输入首行）",
    )
    base.add_argument("--actor", help="本轮登记的参与者，默认本地 local")
    base.add_argument("--role", help="选择已获授权的角色")
    base.add_argument("--token-file", help="读取参与者凭据，也可设置 TENON_TOKEN_FILE")
    root = argparse.ArgumentParser(
        prog="tenon",
        parents=[base],
        description="独立运行、管理及核验 Lean 证明",
        epilog="安装面板后，直接运行 tenon 打开工作区，tenon desktop --help 查看启动选项。原有 plan、tree、check、verify、hot、review 工程路径等命令继续可用。",
    )
    root.add_argument("--version", action="version", version=f"Tenon {__version__}", help="显示内核版本并退出")
    commands = root.add_subparsers(dest="command", required=True)

    def add(name, text, *, wait=False):
        cmd = commands.add_parser(name, parents=[base], help=text, description=text)
        if wait:
            cmd.add_argument("--wait", action="store_true", help="等到本轮暂停或结束")
        return cmd

    add("models", "列出本机可选模型与角色默认值，不读取 API Key")
    history = add("codex-history", "预览或归档 Tenon 创建的 Codex 对话")
    history.add_argument("--personal", action="store_true", help="仅整理个人 ~/.codex 中旧版 Tenon 的对话")
    history.add_argument("--limit", type=int, help="本次最多处理的对话数")
    action = history.add_mutually_exclusive_group()
    action.add_argument("--apply", action="store_true", help="执行归档，默认仅预览")
    action.add_argument("--undo", metavar="BATCH", help="撤销指定批次")
    check = add("doctor", "检查本地运行环境，指定 --run 时只读检查本轮数据")
    check.add_argument("--codex")
    check.add_argument("--evaluate", action="store_true", help="仅用本地日志评估本轮，写入 CLI 专用反馈库")
    repair = add("repair", "修复可恢复的数据并重新生成报告，不启动模型")
    repair.add_argument(
        "--mathlib", type=Path, help="从可信纯 Mathlib 工程注册同版依赖，修复空白环境，恢复待核验候选"
    )
    backup = add("checkpoint", "保存本轮检查点")
    backup.add_argument("--list", action="store_true", help="列出检查点，包括原工程丢失时")
    restore = add("restore", "在新运行中恢复检查点，保留原工程")
    restore.add_argument("--checkpoint", help="指定检查点 ID，默认使用最新版本")
    label = "打开本机证明空间，默认只读，支持回放（需安装 Tenon-Panel）"
    monitor = commands.add_parser(
        "monitor", help=label, description=label, argument_default=argparse.SUPPRESS
    )
    monitor.add_argument("--home", type=Path, help="本地运行数据目录，默认读取 TENON_HOME")
    monitor.add_argument("--run", help="固定显示此轮，省略时自动跟随最新运行")
    monitor.add_argument("--json", action="store_true", help="以 JSON 输出本机地址和进程 ID")
    monitor.add_argument("--port", type=int, default=0, help="监听端口，默认自动选择空闲端口")
    monitor.add_argument("--open", action="store_true", default=False, help="打开浏览器")
    monitor.add_argument("--detach", action="store_true", default=False, help="让页面服务独立在后台运行")
    monitor.add_argument(
        "--edit-budget", action="store_true", default=False, help="允许在本机页面调整运行预算"
    )
    monitor.add_argument(
        "--interactive",
        action="store_true",
        default=False,
        help="允许本机用户新建项目、调整模式与预算、配置模型、控制运行与联系 Owner",
    )
    start = add("start", "复制输入并启动一个无历史的新运行", wait=True)
    mode = start.add_mutually_exclusive_group()
    mode.add_argument("--case", type=Path, help="含 case.json 的模板目录")
    mode.add_argument("--plan", type=Path, help="已有 Tenon 计划文件")
    mode.add_argument("--paper", type=Path, help="以一篇 TeX 原文开始新计划")
    start.add_argument("--workspace", action="append", help="额外带入计划旁的 Lake 工程，可重复")
    start.add_argument("--environment", type=Path, help="为新问题或论文复制已有 Lake 工程及其依赖")
    start.add_argument(
        "--system-env", choices=("mathlib", "basic"), help="使用已准备的 Mathlib 或基础 Lean 系统预设"
    )
    start.add_argument("--problem", help="新问题陈述，也可指定论文中的局部结论")
    start.add_argument("--goal", help="选定计划内的目标，或命名新问题的根")
    start.add_argument("--owner", choices=("human", "llm"), help="委托方式。新问题或 TeX 默认使用 llm")
    start.add_argument("--toolchain", help="新建工程的 Lean 版本，默认 leanprover/lean4:v4.35.0")
    _slot_options(start, initial=True)
    _slot_options(add("concurrency", "查看或调整模型和 Lean 的并发上限，保留在途任务"))
    start.add_argument(
        "--strategy",
        choices=(*STRATEGIES, "direct"),
        default=StartOptions.strategy,
        help="auto 按范围选择并按需升级，solo 整组直证，grouped 关联分组，"
        "hierarchical 分层协作，direct 按依赖顺序逐项证明",
    )
    start.add_argument(
        "--mode", choices=MODES, default=DEFAULT_MODE, help=MODE_HELP + f"（默认 {DEFAULT_MODE}）"
    )
    start.add_argument(
        "--evaluate-on-completion",
        action="store_true",
        help="完成后由 Doctor 基于本机日志评估结果和性能，不额外调用模型",
    )
    start.add_argument(
        "--prover-effort",
        choices=("low", "medium", "high", "xhigh", "max", "ultra"),
        help="固定 Astra Prover 思考强度，默认按重试次数调整",
    )
    _budget_options(start, initial=True)
    start.add_argument(
        "--attempts", type=positive, default=StartOptions.attempts, help="每个目标连续试证次数"
    )
    start.add_argument("--timeout", type=positive, default=StartOptions.timeout, help="单次模型调用超时秒数")
    start.add_argument(
        "--lean-timeout", type=positive, default=StartOptions.lean_timeout, help="单次核验命令超时秒数"
    )
    start.add_argument("--codex", help="Codex 可执行文件，默认从 PATH 查找")
    start.add_argument(
        "--model",
        default=DEFAULT_MODEL,
        help="自动选择本机已配置的默认模型或当前账号可用模型",
    )
    start.add_argument("--paused", action="store_true", help="只准备独立工程，等待 resume")
    add("list", "列出独立运行")
    add("status", "查看当前目标、进程和下一步")
    add("mode", "查看或切换运行模式，下一次调度生效").add_argument("--mode", choices=MODES, help=MODE_HELP)
    _budget_options(add("budget", "查看用量与预算，或仅修改指定的限制。修改后不会自动恢复运行"))
    add("agents", "查看各角色的会话、分工和调用次数")
    add("wait", "等待当前后台进程结束")
    logs = add("logs", "按序读取运行事件")
    logs.add_argument("--follow", "-f", action="store_true")
    logs.add_argument("--after", type=int, default=0, help="只查看给定序号之后的事件")
    add("review", "生成这一轮的复盘").add_argument(
        "--responses", action="store_true", help="只读列出模型请求、用量、工具回执和稿件版本，缺少关联时单列"
    )
    feedback.add_commands(add("feedback", "登记和管理本机反馈，按 P0 至 P5 分级"), base)
    pause = add("pause", "暂停并保留未交接的工作", wait=True)
    pause.add_argument("--after-step", action="store_true", help="等待在途任务交接后暂停，保留队列")
    resume = add("resume", "只恢复指定的同一轮", wait=True)
    resume.add_argument("--extra-turns", type=positive, default=0)
    resume.add_argument("--recheck", action="store_true", help="仅本地核验已有成果或可恢复候选，不调用模型")
    resume.add_argument("--plan-task", help="单独恢复被上层阻塞的规划分支，保留上层阻塞与其余任务")
    fresh = resume.add_mutually_exclusive_group()
    fresh.add_argument("--fresh-agents", action="store_true", help="原会话不可用时重建角色，保留本轮工作")
    fresh.add_argument("--fresh-task", help="只重建对应会话，例如 manager:目标 或 prover:目标")
    add("stop", "终止本轮，保留记录与独立工程", wait=True)
    add("send", "异步送达本轮 Owner 或工作主代理").add_argument("message")
    add("chat", "与本轮 Owner 或工作主代理对话，未运行时只读").add_argument("message", nargs="?")
    add("messages", "查看本轮用户消息及答复")
    add("decisions", "查看需要操作者确认的决策")
    for name, title in (("approve", "同意决策"), ("reject", "否决决策")):
        cmd = add(name, title)
        cmd.add_argument("number", help="例如 D-001")
        cmd.add_argument("--note", default="")
        cmd.add_argument("--resume", action="store_true", help="处理完后立即恢复")
    from .workspace_cli import add_commands

    add_commands(add, add_tools(commands, base), base)
    return root


def doctor(args):
    checks = {
        "python": sys.version.split()[0],
        "sqlite": sqlite3.sqlite_version,
        "home": str(home_path(args.home)),
        "lake": shutil.which("lake"),
        "lean": shutil.which("lean"),
    }
    try:
        default = connections.defaults(checks["home"])
        if not args.codex and connections.api_only(default["model"], default["roles"]):
            checks["api_hosts"] = connections.domains(checks["home"], default["model"], default["roles"])
            checks["ok"] = bool(checks["lean"] and checks["lake"])
            return checks
        path = codex_path(args.codex)
        checks["codex"] = path
        from .codex import checked_profile, client_environment

        env = client_environment(checked_profile(checks["home"]))
        proc = subprocess.run(
            [path, "--version"], capture_output=True, encoding="utf-8", timeout=10, check=True, env=env
        )
        checks["version"] = proc.stdout.strip()
        flags = ["-c", 'cli_auth_credentials_store="file"']
        checks["login"] = (
            subprocess.run(
                [path, *flags, "login", "status"],
                capture_output=True,
                env=env,
                timeout=15,
            ).returncode
            == 0
        )
    except (OSError, RunError, CodexError, subprocess.SubprocessError) as exc:
        checks["error"] = str(exc)
    checks["ok"] = bool(checks["lean"] and checks["lake"] and checks.get("login"))
    return checks


def wait_for(db):
    while True:
        row = db.info()
        if row["state"] not in LIVE and not db.owned():
            return row
        time.sleep(0.2)


def status_info(row):
    config = row["config"]
    return dict(row, config=dict(config, mode=effective_mode(config.get("mode"), row["state"])))


def show_status(row):
    lines = [
        f"{row['id']}  {row['state']}  {row['goal']}  {row['detail']}".rstrip(),
        f"工程  {row['project']}",
        f"模式  {row['config']['mode'] or '未记录'}",
    ]
    if row["config"].get("environment"):
        lines.append(f"背景  {row['config']['environment']}")
    if row["pid"]:
        lines.append(f"进程  {row['pid']}")
    if row.get("activity"):
        lines.append(f"正在执行  {row['activity']}")
    for key in ("ready", "blocked"):
        for task in row["progress"].get(key, []):
            lines.append(f"  {task['id']}  {task['action']}  {task.get('reason', '')}".rstrip())
    return "\n".join(lines)


def logs(db, args):
    cursor = args.after
    while True:
        rows = db.events(cursor)
        for event in rows:
            cursor = event["id"]
            data = event["data"]
            who = data.get("actor") or event["agent"] or "-"
            line = f"{cursor}  {event['time']}  {who}/{data.get('role', '-')}  {event['kind']}"
            print(encode(event) if args.json else line + "  " + encode(event["data"]), flush=True)
        if len(rows) >= 200:
            continue
        if not args.follow or (db.info()["state"] not in LIVE and not db.owned()):
            if args.follow and db.events(cursor, 1):
                continue
            return
        time.sleep(0.3)


def chat(db, prompt):
    if db.info()["state"] in LIVE:
        number = db.send(prompt)
        while True:
            row = db.rows("SELECT reply FROM messages WHERE id=?", (number,))[0]
            if row["reply"] is not None:
                return row["reply"]
            if db.info()["state"] not in LIVE:
                return f"第 {number} 条消息尚未答复，请查看 messages"
            time.sleep(0.25)
    with db.lock():
        from .runtime import Supervisor

        return Supervisor(db).chat(prompt)


def command(args):
    home = home_path(args.home)
    cmd = args.command

    def output(data, text=None):
        if args.json:
            print(encode(data))
        elif text is not None:
            print(text)
        elif isinstance(data, list):
            for item in data:
                print(encode(item))
        else:
            print(json.dumps(data, ensure_ascii=False, indent=2))

    if hasattr(args, "tool_name"):
        offline = cmd == "tools" and getattr(args, "all", False)
        data = invoke(None if offline else Journal.select(home, args.run), args)
        if args.tool_name == "role.tools":
            output(data, brief(data, show_roles=offline))
        elif cmd == "delivery" and args.tool_name == "delivery.show":
            output(data, delivery_markdown(data))
        else:
            output(data)
        return 0
    if any(v is not None for v in credentials(args).values()):
        raise RunError("指定身份时请使用 tools、call 或对应的工具子命令")
    if getattr(args, "local_operation", False):
        from .workspace_cli import command as local_command

        try:
            local_command(home, args, output)
        except (TypeError, KeyError, AttributeError, IndexError) as exc:
            raise RunError("请检查操作参数及数据格式") from exc
        return 0
    if cmd == "codex-history":
        from .codex_history import organize

        result = organize(home, personal=args.personal, apply=args.apply, undo=args.undo, limit=args.limit)
        output(result)
        return int(bool(result.get("failed")))
    if cmd == "models":
        options = connections.public(home)
        labels = {
            k: m["name"] + " · " + m["model"]
            for k, m in connections.catalog(home, active=options["active"]).items()
        }
        result = dict(defaults=options["defaults"], choices=options["choices"], labels=labels)
        lines = ["默认模型  " + result["defaults"]["model"]]
        lines.extend(f"{key}  {value}" for key, value in result["defaults"]["roles"].items())
        lines.extend(f"{m}  {labels.get(m, 'Codex')}" for m in result["choices"])
        output(result, "\n".join(lines))
        return 0
    if cmd == "feedback":
        output(*feedback.command(home, args))
        return 0
    if cmd == "monitor":
        from importlib.metadata import PackageNotFoundError, distribution

        try:
            plugins = distribution("tenon-panel").entry_points
        except PackageNotFoundError:
            raise RunError(
                "请在当前 Python 环境安装 Tenon-Panel 后运行 tenon monitor。"
                " https://github.com/Shealizon/Tenon-Panel"
            ) from None
        provider = next((p for p in plugins if p.group == "tenon.commands" and p.name == "monitor"), None)
        if provider is None:
            raise RunError("当前 Tenon-Panel 未注册 monitor 命令，请检查安装版本。")
        provider.load()(home, args)
        return 0
    if cmd in ("restore", "checkpoint", "repair") or (cmd == "doctor" and args.run):
        from .checkpoints import checkpoint, list_checkpoints, restore
        from .recovery import inspect_run, repair_run

        if not RUN_ID.fullmatch(args.run or ""):
            raise RunError("请用 --run 指定有效的运行 ID")
        if cmd == "restore":
            output(restore(home, args.run, args.checkpoint))
            return 0
        if cmd == "checkpoint" and args.list:
            output(list_checkpoints(home, args.run))
            return 0
        if cmd == "doctor" and args.evaluate:
            from .doctor import evaluate
            from .recovery import require_ok
            from .roles import Roles

            db = Journal.select(home, args.run)
            with db.lock():
                Roles(db).authenticate()
                require_ok(inspect_run(db))
                result = evaluate(db, review(db))
            output(result, feedback.render_assessment(args.run, result))
            return 0
        if cmd == "doctor":
            result = inspect_run(Journal(run_path(home, args.run), home=home))
        else:
            db = Journal.select(home, args.run)
            with db.lock():
                from .roles import Roles

                Roles(db).authenticate()
                if cmd == "repair" and args.mathlib:
                    from .recovery import repair_mathlib

                    result = repair_mathlib(db, args.mathlib)
                else:
                    result = repair_run(db) if cmd == "repair" else inspect_run(db)
                if cmd == "checkpoint" and result["ok"]:
                    saved = checkpoint(db)
                    db.event("checkpoint", "user", **saved)
                    output(saved)
                    return 0
        output(result)
        return int(not result["ok"])
    if cmd == "doctor":
        if args.evaluate:
            raise RunError("请用 --run 指定要评估的项目")
        result = doctor(args)
        output(result)
        return int(not result["ok"])
    if cmd == "list":
        rows = []
        for item in run_ids(home):
            try:
                rows.append(status_info(Journal.select(home, item).info()))
            except (OSError, RunError, sqlite3.Error, KeyError, TypeError, ValueError):
                rows.append(dict(id=item, state="damaged", goal="记录异常，请运行 doctor --run " + item))
        output(rows, "\n".join(f"{r['id']}  {r['state']}  {r['goal']}" for r in rows))
        return 0
    if cmd == "review" and getattr(args, "responses", False):
        from .response_usage import response_usage

        db = Journal.select(home, args.run, recover=False)
        with db.connect(read_only=True) as conn:
            output(response_usage(conn))
        return 0
    db = start(args) if cmd == "start" else Journal.select(home, args.run)
    if cmd == "concurrency":
        changes = {key: vars(args)[key] for key in ("max_agents", "lean_slots") if key in vars(args)}
        if changes:
            from .roles import Roles

            Roles(db).authenticate()
            with db.connect(write=True) as connection:
                row = connection.execute("SELECT state,config FROM run").fetchone()
                config = json.loads(row["config"])
                slots.configure(connection, row["state"], config, changes, channel="cli")
                connection.execute("UPDATE run SET config=?", (encode(config),))
        else:
            config = db.info()["config"]
        model, lean = config.get("max_agents", 4), config.get("lean_slots", 0)
        output(
            dict(id=db.id, max_agents=model, lean_slots=lean),
            f"并发上限  {db.id}  模型 {model}  Lean {lean or '自动'}",
        )
        return 0
    if cmd == "mode":
        if args.mode:
            from .roles import Roles

            Roles(db).authenticate()
            with db.connect(write=True) as connection:
                row = connection.execute("SELECT state,config FROM run").fetchone()
                result = set_mode(connection, row, args.mode, channel="cli")
        else:
            config = status_info(db.info())["config"]
            result = dict(mode=config["mode"], version=config.get("mode_version", 0))
        output(dict(id=db.id, **result), f"运行模式  {db.id}  {result['mode'] or '未记录'}")
        return 0
    if cmd == "budget":
        changes = _limits(args)
        if changes:
            from .roles import Roles

            Roles(db).authenticate()
            result = budget.update(db, changes)
        else:
            result = budget_snapshot(db)
        output(result, "\n".join([f"运行预算  {db.id}", *budget_lines(result)]))
        return 0
    if cmd == "logs":
        logs(db, args)
        return 0
    if cmd == "agents":
        agents = db.agents()
        output(
            agents,
            "\n".join(
                f"{r['name']}  {r['role'] or '-'}  {r['status']}  {r['task'] or '-'}  {r['turns']} 次调用  {r['thread_id'] or '-'}"
                for r in agents
            )
            or "尚未启动角色",
        )
        return 0
    if cmd == "review":
        result = review(db)
        output(result, markdown(result))
        return 0
    if cmd == "messages":
        output(db.messages(pending=False))
        return 0
    if cmd == "decisions":
        items = db.decisions()
        output(
            items, "\n".join(f"D-{r['id']:03d}  {r['state']}  {r['question']}" for r in items) or "暂无决策"
        )
        return 0
    if cmd == "send":
        if db.info()["state"] in FINISHED:
            raise RunError("本轮已结束，仍可用 chat 只读询问")
        number = db.send(args.message)
        output({"id": db.id, "message": number}, f"已登记第 {number} 条消息")
        return 0
    if cmd == "chat":
        if args.message is not None:
            answer = chat(db, args.message)
            output({"id": db.id, "message": answer}, answer)
        else:
            while True:
                try:
                    line = input("你 > " if sys.stdin.isatty() else "").strip()
                except EOFError:
                    break
                if line in ("/quit", "/exit"):
                    break
                if line:
                    answer = chat(db, line)
                    output({"id": db.id, "message": answer}, answer)
        return 0
    if cmd in ("approve", "reject"):
        number = positive(args.number.upper().removeprefix("D-"))
        with Session._cli(db) as owner:
            owner.call(
                "decision.resolve",
                number=number,
                state="approved" if cmd == "approve" else "rejected",
                note=args.note,
            )
            if args.resume:
                owner.call("run.control", request="resume")
    if cmd == "resume":
        with Session._cli(db) as owner:
            if args.recheck:
                if args.extra_turns or args.fresh_agents or args.fresh_task or args.plan_task:
                    raise RunError("--recheck 不接受派工或预算参数")
                owner.call("run.control", request="recheck")
            else:
                owner.call(
                    "run.control",
                    request="resume",
                    extra_turns=args.extra_turns,
                    fresh=args.fresh_agents,
                    **{
                        k: getattr(args, k)
                        for k in ("fresh_task", "plan_task")
                        if getattr(args, k, None) is not None
                    },
                )
    if cmd in ("pause", "stop"):
        requested = "drain" if cmd == "pause" and args.after_step else cmd
        with Session._cli(db) as owner:
            owner.call("run.control", request=requested)
    waiting = cmd == "wait" or getattr(args, "wait", False)
    info = status_info(wait_for(db) if waiting else db.info())
    output(info, show_status(info))
    if waiting and info["state"] != "completed":
        return 0 if cmd in ("pause", "stop") else 3 if info["state"] in ("paused", "waiting") else 1
    return 0


def desktop(argv, *, implicit=False):
    """Find only the optional panel distribution, keeping core-only installs independent."""
    from importlib.metadata import PackageNotFoundError, distribution

    if os.environ.get("TENON_TOKEN_FILE"):
        print("Desktop requires the workspace owner. 请从工作区所有者的终端启动面板。", file=sys.stderr)
        return 2
    try:
        entries = distribution("tenon-panel").entry_points
    except PackageNotFoundError:
        entries = ()
    for entry in entries:
        if entry.group == "tenon.commands" and entry.name == "desktop":
            return entry.load()(argv)
    if implicit:
        parser().print_help()
        return 0
    print(
        "Install the matching Tenon Panel to open the workspace. 请先安装匹配的 Tenon 面板。"
        "\nhttps://github.com/Shealizon/Tenon-Panel  ·  tenon --help",
        file=sys.stderr,
    )
    return 2


def _read_key(destination):
    import getpass
    import warnings

    if not sys.stdin.isatty():
        return sys.stdin.readline(4099).rstrip("\r\n")
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("error", getpass.GetPassWarning)
            return getpass.getpass(f"API Key · {destination} › ")
    except (EOFError, getpass.GetPassWarning, OSError):
        raise RunError("无法隐藏输入，请通过安全的标准输入提供密钥") from None


def main(argv=None):
    if os.name == "nt":
        for stream in (sys.stdin, sys.stdout, sys.stderr):
            if hasattr(stream, "reconfigure"):
                stream.reconfigure(encoding="utf-8")
    argv = sys.argv[1:] if argv is None else argv
    if not argv or argv[0] == "desktop":
        return desktop(argv[1:], implicit=not argv)
    flags = argv[: argv.index("--")] if "--" in argv else argv
    routed = any(
        arg.split("=", 1)[0] in ("--run", "--token-file", "--role", "--home") for arg in flags
    ) or os.environ.get("TENON_TOKEN_FILE")
    if argv[:2] in (["plan", "route"], ["plan", "replan"]):
        routed = True
    if (
        argv
        and not routed
        and (argv[0] in LEGACY or (argv[0] == "review" and len(argv) > 1 and not argv[1].startswith("-")))
    ):
        from tenon.__main__ import main as tenon_main

        return tenon_main(argv)
    args = parser().parse_args(argv)
    if hasattr(args, "model") and not any(a.split("=", 1)[0] == "--model" for a in flags):
        args.model = None  # Resolve this installation's defaults only at launch.
    for name, default in (("run", None), ("home", None), ("json", False)):
        if not hasattr(args, name):
            setattr(args, name, default)
    configured = "TENON_FEEDBACK_HOME" in os.environ
    try:
        feedback.configure()
        if getattr(args, "session_key", False):
            with connections.session_key(home_path(args.home), _read_key):
                return command(args)
        return command(args)
    except KeyboardInterrupt:
        return 130
    except (
        RunError,
        ProofError,
        CodexError,
        argparse.ArgumentTypeError,
        sqlite3.Error,
        OSError,
        ValueError,
        KeyError,
        TypeError,
    ) as exc:
        if args.json:
            error = {"error": str(exc)}
            if args.command == "preset" and args.operation == "install":
                from .presets import MathlibInstallError

                if isinstance(exc, MathlibInstallError):
                    error["diagnostic"] = exc.diagnostic
            if hasattr(exc, "current"):
                error["current"] = exc.current
            print(encode(error), file=sys.stderr)
        else:
            print("tenon:", exc, file=sys.stderr)
        return 2
    finally:
        if not configured:
            os.environ.pop("TENON_FEEDBACK_HOME", None)
