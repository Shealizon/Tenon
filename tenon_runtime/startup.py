"""Shared startup options and preparation for both delegated and explicit Lean runs."""

from contextlib import nullcontext
from dataclasses import dataclass
import os
from pathlib import Path
import shutil
from typing import Optional

from tenon import host_resources
from tenon.portable import open_local, private_dir
from . import budget, connections, slots
from .codex import DEFAULT_MODEL
from .proof import NoWorkspace, ProofProject
from .protocol import DEFAULT_TOOLCHAIN, MATHLIB_REVISION, basic_workspace, mathlib_environment, new_input
from .report import save_review
from .scheduling import DEFAULT_MODE
from .scope import document
from .state import Journal, RunError, home_path


@dataclass
class StartOptions:
    """The same defaults apply to CLI arguments, commissions and examples."""

    home: Optional[Path] = None
    run: Optional[str] = None
    paper: Optional[Path] = None
    plan: Optional[Path] = None
    case: Optional[Path] = None
    workspace: Optional[list] = None
    environment: Optional[Path] = None
    system_env: Optional[str] = None
    owner: Optional[str] = None
    goal: Optional[str] = None
    problem: Optional[str] = None
    toolchain: Optional[str] = None
    codex: Optional[str] = None
    model: Optional[str] = None
    paused: bool = False
    max_turns: int = 60
    max_agents: int = 4
    lean_slots: int = 0
    strategy: str = "auto"
    mode: str = DEFAULT_MODE
    attempts: int = 3
    timeout: int = 300
    lean_timeout: int = 1200


APP_CODEX = "/Applications/ChatGPT.app/Contents/Resources/codex-cli/CodexCLI.app/Contents/MacOS/codex"
STRATEGIES = ("auto", "solo", "grouped", "hierarchical")


def codex_path(value):
    path = value or os.environ.get("TENON_CODEX")
    if not path and os.name == "nt":
        # Command-line workers can use the same private installation as the desktop.
        tools = Path(os.getenv("TENON_TOOLS_HOME") or Path.home() / ".local/share/tenon/desktop")
        local = tools / "bin/codex.exe"
        if local.is_file():
            path = str(local)
    resolved = shutil.which(path) if path else shutil.which("codex") or shutil.which(APP_CODEX)
    if not resolved:
        raise RunError("找不到 Codex CLI，请指定 --codex 路径")
    return str(Path(resolved).absolute())


def bind_codex(journal, config):
    """Resolve automatic bindings in the launcher, before worker env filtering."""
    if connections.api_only(config.get("model"), config.get("role_models") or {}):
        return None
    saved = config.get("codex")
    automatic = config.get("codex_auto")
    if automatic is None:
        # Older runs recorded only an absolute path. Only infer defaults for
        # known creation routes without --codex, never from the filename.
        automatic = saved == "codex" or (config.get("request_id") and config.get("request_hash"))
        if not automatic and saved:
            from . import collections

            try:
                examples = collections.example_links(collections.read(journal.home))["ids"]
            except RunError:
                return saved
            automatic = any(i in examples for i in (journal.id, *config.get("restored_ancestors", [])))
    if automatic:
        config.update(codex=codex_path(None), codex_auto=True)
    return config.get("codex")


def _limits(args):
    return {key: vars(args)[key] for key in budget.FIELDS if key in vars(args)}


def start(args, *, title="", uploads=(), journal=None, intake=None, progress=None, previous_mathlib=None, cancelled=None):
    home = home_path(args.home)
    if not args.model:
        defaults = connections.defaults(home)
        args.model = defaults["model"]
        intake = dict(intake or {}, **connections.for_project(defaults))
    overrides = (intake or {}).get("role_models", {})
    connections.domains(home, args.model, overrides)
    limits = budget.validate(_limits(args))
    slots.validate_slots("max_agents", args.max_agents)
    lean_slots = slots.validate_slots("lean_slots", getattr(args, "lean_slots", 0))
    if args.run:
        raise RunError("每次 start 都创建新的运行 ID，续跑请用 resume")
    if args.problem and (args.plan or args.case):
        raise RunError("--problem 只适用于新问题或 --paper")
    if args.workspace and not args.plan:
        raise RunError("--workspace 需配合 --plan")
    if not (args.plan or args.case or args.paper or (args.problem or "").strip()):
        raise RunError("请选择 --case、--plan、--paper 或 --problem")
    fresh = not (args.plan or args.case)
    toolchain = args.toolchain or DEFAULT_TOOLCHAIN
    system = getattr(args, "system_env", None)
    if system and (not fresh or args.environment or toolchain != DEFAULT_TOOLCHAIN):
        raise RunError("系统预设限新问题或论文使用，不可叠加自定义环境或其他工具链")
    auto_environment = fresh and not args.environment and system != "basic"
    startup = None
    if system == "mathlib":
        from .mathlib_warm import Startup

        startup = Startup(home_path(args.home), progress, previous_mathlib)
    if auto_environment:
        revision = MATHLIB_REVISION if system == "mathlib" else None
        args.environment = mathlib_environment(
            home_path(args.home), toolchain, args.problem, revision=revision
        )
    if args.environment:
        if not fresh:
            raise RunError("--environment 只适用于 --problem 或 --paper")
        args.environment = args.environment.expanduser().resolve(strict=True)
        version = args.environment / "lean-toolchain"
        if (
            version.is_file()
            and args.toolchain
            and version.read_text(encoding="utf-8").strip() != args.toolchain
        ):
            raise RunError("--toolchain 与背景工程的 lean-toolchain 不符")
    owner = args.owner or ("llm" if fresh else "human")
    if not shutil.which("lake"):
        raise RunError("找不到 Lake，请确认 PATH")
    try:
        executable = (
            "codex"
            if not args.codex and connections.api_only(args.model, overrides)
            else codex_path(args.codex)
        )
    except RunError:
        if not args.paused or args.codex or os.environ.get("TENON_CODEX"):
            raise
        executable = "codex"
    journal = journal or Journal.new(home_path(args.home))
    try:
        source = args.case or args.plan
        if source is None:
            source = new_input(
                journal.path / "input",
                args.problem,
                args.paper,
                args.goal,
                toolchain,
                inventory=owner == "llm",
                environment=args.environment,
            )
        if args.case and not source.is_dir() or not args.case and not source.is_file():
            raise RunError("请检查输入目录或计划文件的路径")

        def waiting(reason):
            if startup:
                startup.step("host_wait")
            elif progress:
                progress("host_wait")

        # Reserve before materializing the workspace. The synchronous import
        # reuses this ticket; publication and normal dispatch do not hold it.
        guard = (host_resources.reserve("setup", on_wait=waiting, cancelled=cancelled)
                 if args.environment else nullcontext())
        with guard:
            try:
                project = ProofProject.prepare(
                    source,
                    journal.project,
                    goal=args.goal,
                    workspaces=args.workspace,
                    environment=args.environment,
                    claim_environment=startup.claim if startup else None,
                    package_metrics=startup.metrics if startup and os.name == "nt" else None,
                    imports=intake.pop("imports", None) if intake else None,
                    timeout=args.lean_timeout,
                )
            except ValueError as exc:
                if auto_environment and args.environment:
                    raise RunError(
                        "本机 Mathlib 依赖与锁定版本不一致，请在 Lean 环境中选择完整的 Mathlib 工程"
                    ) from exc
                raise
            except NoWorkspace:
                if not args.plan or args.workspace:
                    raise
                folder = journal.path / "input"
                folder.mkdir()
                basic_workspace(folder, toolchain)
                shutil.copyfile(source, folder / "plan.json")
                project = ProofProject.prepare(
                    folder / "plan.json",
                    journal.project,
                    goal=args.goal,
                    workspaces=["main"],
                    timeout=args.lean_timeout,
                )
            config = {k: getattr(args, k) for k in ("max_agents", "attempts", "timeout", "lean_timeout", "model")}
            config["lean_slots"] = lean_slots
            config.update(limits)
            config["strategy"] = getattr(args, "strategy", "auto")
            config["mode"] = getattr(args, "mode", DEFAULT_MODE)
            config["evaluate_on_completion"] = getattr(args, "evaluate_on_completion", False)
            if getattr(args, "prover_effort", None):
                if args.model != DEFAULT_MODEL:
                    raise RunError("--prover-effort 仅适用于 Astra")
                config["prover_effort"] = args.prover_effort
            if args.environment:
                config["environment"] = str(args.environment)
                version = project._workspace(project.environment) / "lean-toolchain"
                if not version.exists():
                    version.write_text(toolchain + "\n", encoding="utf-8")
            if system:
                config.update(system_env=system, system_toolchain=toolchain)
                if system == "mathlib":
                    config["mathlib_revision"] = MATHLIB_REVISION
                    config["mathlib_startup"] = startup.finish(project)
                    if startup.seal:
                        config["mathlib_seal"] = startup.seal
        config.update(
            model_gateway=1,
            management="layered",
            context_scope="branch",
            codex=executable,
            codex_auto=not args.codex,
            plan=project.plan.relative_to(project.root).as_posix(),
            owner=owner,
            inventory=fresh and owner == "llm",
            request=args.problem or "",
            fixed=list(project.targets),
            document=document(journal),
            input=next(k for k in ("case", "plan", "paper", "problem") if getattr(args, k)),
        )
        origin = args.paper or source
        if title:
            config["title"] = title
        if uploads:
            # Keep user documents out of every Lake root, including when a
            # submitted document happens to be called lakefile.lean.
            folder = journal.path / "input" / ".uploads"
            private_dir(folder, exist_ok=False)
            for path in uploads:
                with (
                    path.open("rb") as src,
                    os.fdopen(
                        open_local(folder / path.name, os.O_CREAT | os.O_EXCL | os.O_WRONLY), "wb"
                    ) as out,
                ):
                    shutil.copyfileobj(src, out)
            config["files"] = [path.name for path in uploads]
            origin = folder / uploads[0].name if len(uploads) == 1 else journal.path / "input/paper.tex"
        if intake:
            config.update(intake)
        if progress:
            progress("project")
        if startup is not None:
            # Mark the publication boundary separately from the environment
            # check. The prepared event is committed with the run record.
            startup.step("publish", notify=False)
            startup.metrics["before_publish_ms"] = startup.metrics["elapsed_ms"]
        journal.init(project, origin.resolve(), config)
        journal.frontier(project.next())
        if args.paused:
            save_review(journal)
        else:
            from .runtime import launch

            launch(journal)
        return journal
    except BaseException:
        if not journal.database.exists():
            shutil.rmtree(journal.path, ignore_errors=True)
        raise
