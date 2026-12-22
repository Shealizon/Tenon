"""Intake for the local Owner. Web clients provide documents, never CLI arguments."""

from contextlib import ExitStack, contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import tempfile
import unicodedata

from . import budget, role_models, connections
from .cli import STRATEGIES, parser, start
from .proof import LAKE_FILES, ProofError, inside, lake_root, workspace_names
from .report import save_review
from .scheduling import MODES, DEFAULT_MODE
from .slots import validate_slots
from .state import Journal, RUN_ID, RunError, encode, home_path, now, record, run_ids


_EXTENSIONS = {".tex", ".txt", ".md", ".lean"}
_MIB = 1024 * 1024


def _text(value):
    if not isinstance(value, str) or "\x00" in value:
        raise RunError("请使用 UTF-8 文本")
    try:
        value.encode("utf-8")
    except UnicodeError:
        raise RunError("请使用 UTF-8 文本") from None
    return value


def validate_documents(files, *, chat=False):
    if not isinstance(files, list) or len(files) > 8:
        raise RunError("最多可添加 8 个文件")
    names, total = set(), 0
    for item in files:
        if not isinstance(item, dict) or item.keys() - {"origin"} != {"name", "content"}:
            raise RunError("附件需要文件名和文本内容")
        name = _text(item["name"])
        if (
            not name
            or name.strip() != name
            or not name.isprintable()
            or name.startswith(".")
            or any(c in name for c in "/\\:")
            or len(name.encode()) > 255
        ):
            raise RunError("请使用不含路径的有效文件名")
        if Path(name).suffix.lower() not in _EXTENSIONS:
            raise RunError("支持 .tex、.txt、.md 和 .lean 文本文件")
        key = unicodedata.normalize("NFC", name).casefold()
        if key in names:
            raise RunError("附件重名，请先重命名")
        names.add(key)
        content = _text(item["content"])
        if not content.strip():
            raise RunError("附件内容不能为空")
        body = content.encode("utf-8")
        total += len(body)
        if chat and total > 128 * 1024:
            raise RunError("对话附件合计最多 128 KiB")
        if len(body) > 10 * _MIB or total > 20 * _MIB:
            raise RunError("单个文件最多 10 MiB，合计最多 20 MiB")


def _documents(files, folder):
    validate_documents(files)
    paths = []
    for item in files:
        path = folder / item["name"]
        with path.open("xb") as stream:
            stream.write(item["content"].encode("utf-8"))
        paths.append(path)
    return paths


def _directory(text, *, environment=False):
    if not text:
        return None
    if not text.startswith(("/", "~/")) or not text.isprintable():
        raise RunError("请填写本机目录的绝对路径或以 ~/ 开头的路径")
    try:
        path = Path(text).expanduser().resolve(strict=True)
        if not path.is_dir():
            raise ValueError
    except (OSError, RuntimeError, ValueError):
        raise RunError("请选择存在且可读的本机目录") from None
    if environment:
        if not path.name or "#" in path.name or not lake_root(path):
            raise RunError("请选择含 lakefile.toml 或 lakefile.lean 的本机工程目录，目录名不能含 #")
    else:
        if not os.access(path, os.W_OK | os.X_OK):
            raise RunError("请选择可写的保存位置")
        if any((p / "runtime.sqlite3").exists() for p in (path, *path.parents)):
            raise RunError("请选择已有项目以外的保存位置")
    return path


def inspect_directory(data):
    """Inspect Lake metadata and literal local dependencies without building the project."""
    from .monitor_data import _environments

    if not isinstance(data, dict) or data.get("kind") not in ("location", "environment"):
        raise RunError("请指定目录用途")
    env = data["kind"] == "environment"
    path = _directory(_text(data.get("path")).strip(), environment=env)
    if not path:
        raise RunError("请先选择目录")
    result = dict(path=str(path), name=path.name, dependencies=[], mathlib=False, version=None, warnings=[])
    if not env:
        return result
    try:
        names = workspace_names(path.parent, {"goals": {}}, {}, [path.name])
        for name in names:
            folder = inside(path.parent, name)
            for key in LAKE_FILES:
                file = inside(folder, key)
                if file.exists() and (not file.is_file() or not os.access(file, os.R_OK)):
                    raise OSError
        details = _environments(path.parent, dict(plan="plan.json", workspaces=[path.name]))[0]
        deps = details["dependencies"]
        if deps is None:
            deps = [name for name in names if name != path.name]
            result["warnings"].append("未记录依赖清单，首次编译时由 Lake 解析依赖")
        if not details["version"]:
            result["warnings"].append(
                "未识别 Lean 版本"
                if (path / "lean-toolchain").exists()
                else "未指定 Lean 版本，将使用默认工具链"
            )
        result.update(
            version=details["version"],
            dependencies=deps,
            mathlib=any(name.casefold() == "mathlib" for name in [*deps, details["package"] or ""]),
        )
        return result
    except (ProofError, OSError, ValueError, KeyError, TypeError, AttributeError):
        raise RunError("请检查 Lake 配置和本机路径依赖是否可读，路径依赖须相对且位于工程父目录内") from None


def editable(db, row, config):
    """Never edit a launched project, even if it was paused before the first response."""
    return (
        row["state"] == "paused"
        and not config.get("revisions")
        and config.get("owner") == "llm"
        and config.get("inventory") is True
        and config.get("input") in ("problem", "paper")
        and not db.execute(
            "SELECT 1 FROM events WHERE kind IN "
            "('start','state','model_request','chat_request','commission','restored') LIMIT 1"
        ).fetchone()
        and not db.execute("SELECT 1 FROM agents LIMIT 1").fetchone()
        and not db.execute("SELECT 1 FROM jobs LIMIT 1").fetchone()
    )


def _owner(home, run_id):
    from .monitor_data import _local_owner, _read

    with _read(home, run_id) as (folder, db, row):
        if not _local_owner(folder, db):
            raise RunError("仅本机项目所有者可操作")
        config = json.loads(row["config"])
        row["editable"] = editable(db, row, config)
    return folder, row, config


def _verified_environment(home, row, stage=None):
    """Use the export gate. Copy only pinned files, never a prior proof plan or its metadata."""
    if row["state"] != "completed":
        return None
    from .monitor_library import _bytes
    from .monitor_report import verified_sources

    path, sources = verified_sources(home, row["id"])
    if not path or not sources:
        return None
    if stage is None:
        return path
    for name, (file, digest) in sources.items():
        dest = inside(stage, name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        raw = _bytes(file)
        if hashlib.sha256(raw).hexdigest() != digest:
            raise RunError("来源工程已变更，请重新核验")
        dest.write_bytes(raw)
    root = inside(stage, path.name)
    if not lake_root(root):
        raise RunError("未找到独立的已核验工程")
    # copy_pinned_packages in prepare() validates and copies tracked files
    # from this temporary mount. No .lake symlink survives in the new run.
    if (path / ".lake").is_dir():
        (root / ".lake").symlink_to(path / ".lake", target_is_directory=True)
    return root


def template(home, run_id):
    """Return material for an independent commission. Never copy runtime state or read external inputs."""
    from .monitor_library import _bytes

    home = home_path(home)
    folder, row, config = _owner(home, run_id)
    files, missing = [], []
    uploads = config.get("files")
    if not uploads and config.get("input") == "paper":
        uploads = [Path(row["source"]).name]
    for name in uploads or []:
        try:
            validate_documents([dict(name=name, content="x")])
            base = (
                ".submitted"
                if row["state"] in ("preparing", "setup_failed", "stopped")
                and (folder / ".submitted").is_dir()
                else "input/.uploads"
            )
            path = inside(folder, Path(base) / name if config.get("files") else "input/paper.tex")
            content = _bytes(path).decode("utf-8")
            file = dict(name=name, content=content)
            if config.get("origins", {}).get(name):
                file["origin"] = config["origins"][name]
            validate_documents([*files, file])
            files.append(file)
        except (RunError, ProofError, ValueError, OSError):
            missing.append(str(name))
    for scan in config.get("reference_files", []):
        files.append(dict(scan, content="", referenceOnly=True))
    system = config.get("system_env")
    original = "" if system else config.get("environment") or ""
    # A historical basic project must not gain a dependency on edit or copy.
    if (
        not system
        and not original
        and not config.get("preset")
        and not config.get("reuse")
        and config.get("input") in ("problem", "paper")
    ):
        system = "basic"
    # Older checkpoint restorations only retained the new working copy.
    unavailable = bool(original and Path(original).is_relative_to(folder))
    if unavailable:
        original = ""
    models = role_models.snapshot(config, editable=False, home=home)
    return dict(
        title=config.get("title", ""),
        model=config.get("model"),
        preset=config.get("preset"),
        system_env=system,
        problem=config.get("request", "")
        or ("" if uploads else row["statement"].removeprefix("用户委托范围 · ")),
        files=files,
        environment=original,
        environment_missing=unavailable or bool(original and not lake_root(Path(original))),
        missing=missing,
        location="" if folder.parent == home / "runs" else str(folder.parent),
        strategy=config["strategy"] if config.get("strategy") in STRATEGIES else "auto",
        mode=config["mode"] if config.get("mode") in MODES else DEFAULT_MODE,
        evaluate_on_completion=config.get("evaluate_on_completion") is True,
        max_agents=config.get("max_agents", 4),
        lean_slots=config.get("lean_slots", 0),
        models=models["roles"],
        efforts=models.get("efforts", {}),
        budget={key: config.get(key) for key in budget.FIELDS},
        reuse=config.get("reuse", ""),
        can_reuse=bool(_verified_environment(home, row)),
        editable=row["editable"],
    )


@contextmanager
def _submission(home, data):
    """Treat retries as a single request across tabs and local monitor processes."""
    from .monitor_data import _json, _read

    token = data.get("request_id")
    if token is None:
        yield {}, None
        return
    if not isinstance(token, str) or not re.fullmatch(r"[a-zA-Z0-9_-]{16,80}", token):
        raise RunError("提交编号无效")
    digest = hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()
    folder = home / "runs"
    folder.mkdir(mode=0o700, parents=True, exist_ok=True)
    fd = os.open(folder, os.O_RDONLY | os.O_DIRECTORY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        for key in run_ids(home):
            try:
                with _read(home, key) as (_, _, row):
                    previous = _json(row["config"])
            except RunError:
                continue
            if previous.get("request_id") == token:
                if previous.get("request_hash") != digest:
                    raise RunError("提交内容已更改，请重新提交")
                yield {}, key
                return
        yield dict(request_id=token, request_hash=digest), None
    finally:
        os.close(fd)


def _publish_edit(current, stage, original):
    """Keep the run ID, lock, user settings and journal. Only replace a prepared input and project."""
    from .checkpoints import checkpoint
    from .monitor_data import _journal_locks

    item = stage.info()
    source = str(current.path / Path(item["source"]).relative_to(stage.path))
    config = item["config"]
    for name in ("favorite", "archived"):
        if name in original:
            config[name] = original[name]
    for key in ("models_version", "budget_version", "mode_version"):
        config[key] = original.get(key, 0) + 1
    save_review(stage, project_path=current.project)
    # Even a prepared workspace may contain local file edits. Keep it recoverable.
    checkpoint(current, automatic=True)
    with _journal_locks[current.id], ExitStack() as undo:
        with current.connect(write=True) as db:
            row = db.execute("SELECT * FROM run WHERE id=?", (current.id,)).fetchone()
            if not row or json.loads(row["config"]) != original or not editable(db, row, original):
                raise RunError("项目状态或设置已变化，请刷新后重试")
            for name in ("input", "project", "delivery.json", "delivery.md", "review.md"):
                active, updated = inside(current.path, name), inside(stage.path, name)
                if active.exists():
                    backup = stage.path / ("old-" + name)
                    active.rename(backup)
                    undo.callback(backup.rename, active)
                updated.rename(active)
                undo.callback(active.rename, updated)
            db.execute(
                "UPDATE run SET goal=?,source=?,config=?,progress=?,updated=?",
                (item["goal"], source, encode(config), encode(item["progress"]), now()),
            )
            db.execute(
                "UPDATE events SET data=? WHERE kind='prepared'",
                (encode(dict(goal=item["goal"], source=source)),),
            )
        undo.pop_all()


def _prepare(args, data, title, intake, location, *, reserved=None):
    home = args.home

    def progress(phase, **metrics):
        with reserved.connect(write=True) as db:
            if db.execute("SELECT state FROM run").fetchone()[0] != "preparing":
                raise RunError("已取消准备")
            record(
                db,
                "setup",
                task=phase,
                duration_ms=metrics.get("elapsed_ms"),
                reused=metrics.get("cache") == "warm",
            )

    with ExitStack() as ctx:
        if data.get("edit"):
            folder, row, config = _owner(home, data["edit"])
            if not row["editable"]:
                raise RunError("项目已启动，请使用“以此新建”修改委托")
            if location and folder.parent != location:
                raise RunError("已创建的项目不支持迁移保存位置")
            current = Journal(folder, home=home)
            ctx.enter_context(current.lock())
        else:
            current = None
            config = {}
        args.evaluate_on_completion = data.get(
            "evaluate_on_completion", config.get("evaluate_on_completion") is True
        )
        for field in ("max_agents", "lean_slots"):
            if field not in data and field in config:
                setattr(args, field, config[field])
        tmp = Path(
            ctx.enter_context(
                tempfile.TemporaryDirectory(prefix=".tenon-intake-", dir=current.path if current else None)
            )
        ).resolve()
        if reserved and args.system_env != "mathlib":
            progress("environment")
        if args.system_env:
            args.environment = None
        elif data.get("preset") is not None:
            from .presets import environment

            if data.get("reuse") or data.get("environment"):
                raise RunError("Lean 预设与本机工程、已有项目不可同时作为环境")
            args.environment, selected = environment(home, tmp / "preset", data["preset"])
            # Never persist a path to the temporary mount or follow a future version.
            intake.update(preset=selected, environment=None)
        elif data.get("reuse"):
            folder, row, saved = _owner(home, data["reuse"])
            ctx.enter_context(Journal(folder, home=home).lock())
            args.environment = _verified_environment(home, row, tmp / "verified")
            if not args.environment:
                raise RunError("来源工程未通过完整核验或已变更，请重新选择环境")
            intake.update(reuse=row["id"], environment=saved.get("environment"))
        limits = data.get("budget", {})
        if not isinstance(limits, dict):
            raise RunError("预算设置无效")
        previous = {key: config[key] for key in budget.FIELDS if key in config}
        for key, value in budget.validate({"max_turns": args.max_turns, **previous, **limits}).items():
            setattr(args, key, value)

        # Always materialize from the approved payload, including after an
        # asynchronous handoff. The recovery copy is never an input to Lean.
        documents = tmp / "documents"
        documents.mkdir()
        uploads = _documents(data.get("files", []), documents)
        if not uploads and not args.problem:
            raise RunError("请填写委托或添加文件")
        if len(uploads) == 1:
            args.paper = uploads[0]
        elif uploads:
            args.paper = tmp / "paper.tex"
            line, ranges = 1, []
            with args.paper.open("x", encoding="utf-8") as stream:
                for path in uploads:
                    text = path.read_text(encoding="utf-8")
                    stream.write(f"% 文件 {path.name}\n{text}\n")
                    start_line = line + 1
                    ranges.append(dict(name=path.name, start=start_line, end=line + len(text.splitlines())))
                    line += len((text + "\n").splitlines()) + 1
            intake["file_ranges"] = ranges

        if current:
            stage = Journal(tmp / current.id, home=home)
            stage.path.mkdir(mode=0o700)
        else:
            stage = reserved or Journal.new(home, location=location)
        try:
            if not reserved:
                ctx.enter_context(stage.lock())
            start(
                args,
                title=title,
                uploads=uploads,
                journal=stage,
                intake=intake,
                progress=progress if reserved else None,
            )
            if current:
                _publish_edit(current, stage, config)
            elif not reserved:
                stage.register_location()
            if uploads or intake.get("reference_files"):
                from .references import seed

                try:
                    seed(current or stage)
                except (RunError, OSError, sqlite3.Error, ValueError):
                    # Retry on first library access. Indexing is never a proof gate.
                    pass
            return {"id": stage.id}
        except BaseException:
            if not current and not reserved:
                shutil.rmtree(stage.path, ignore_errors=True)
            raise


def _reserve(args, data, title, intake, location, pending):
    """Persist the accepted input before returning to Pilot. Only the owner
    of the reservation can publish and hand off this particular project."""
    stage = Journal.new(args.home, location=location)
    with ExitStack() as stack:
        stack.enter_context(stage.lock())
        try:
            docs = stage.path / ".submitted"
            docs.mkdir(mode=0o700)
            uploads = _documents(data.get("files", []), docs)
            config = dict(
                intake,
                owner="llm",
                title=title,
                request=args.problem,
                files=[p.name for p in uploads],
                input="paper" if uploads else "problem",
                mode=args.mode,
                strategy=args.strategy,
                max_agents=args.max_agents,
                lean_slots=args.lean_slots,
                system_env=args.system_env,
                environment=data.get("environment"),
                preset=data.get("preset"),
                reuse=data.get("reuse"),
                model=args.model,
                evaluate_on_completion=data.get("evaluate_on_completion", False),
                **budget.validate({"max_turns": args.max_turns, **data.get("budget", {})}),
            )
            stage.init(None, uploads[0] if uploads else "", config)
            stage.register_location()
        except BaseException:
            shutil.rmtree(stage.path, ignore_errors=True)
            raise
        lock = stack.pop_all()

    def prepare(*, abort=False):
        with lock:
            try:
                if abort:
                    raise RunError("准备中断，委托与附件已保留")
                _prepare(args, data, title, intake, location, reserved=stage)
            except Exception as exc:
                detail = str(exc) if isinstance(exc, RunError) else "请检查工程、附件及本机依赖"
                with stage.connect(write=True) as db:
                    if db.execute("SELECT state FROM run").fetchone()[0] == "preparing":
                        db.execute("UPDATE run SET state='setup_failed',detail=?,updated=?", (detail, now()))
                        record(db, "state", state="setup_failed", detail=detail)
                return None
            shutil.rmtree(docs, ignore_errors=True)
        return stage

    pending.append(prepare)
    return {"id": stage.id, "preparing": True}


def create(home, data, *, pending=None, expected_domains=None, language=None):
    """Prepare one independent, paused run. The runtime never starts on upload."""
    fields = {
        "title",
        "problem",
        "files",
        "reference_files",
        "environment",
        "system_env",
        "max_agents",
        "lean_slots",
        "strategy",
        "mode",
        "location",
        "request_id",
        "collection",
        "edit",
        "reuse",
        "budget",
        "connection_version",
        "models",
        "efforts",
        "preset",
        "evaluate_on_completion",
    }
    if not isinstance(data, dict) or data.keys() - fields:
        raise RunError("新建项目的字段无效")
    for key in ("edit", "reuse"):
        if key in data and (not isinstance(data[key], str) or data[key] and not RUN_ID.fullmatch(data[key])):
            raise RunError("无效的项目 ID")
    title = _text(data.get("title", "")).strip()
    if len(title) > 80 or not title.isprintable():
        raise RunError("项目名称请使用 80 字以内的单行文本")
    args = parser().parse_args(["start", "--owner", "llm", "--paused"])
    args.system_env = data.get("system_env")
    if args.system_env is not None and (
        args.system_env not in ("mathlib", "basic")
        or data.get("preset") is not None
        or data.get("reuse")
        or data.get("environment")
    ):
        raise RunError("请选择一个 Lean 环境，系统预设不可与其他工程叠加")
    args.problem = _text(data.get("problem", "")).strip()
    if len(args.problem) > 50000:
        raise RunError("委托内容最多 50,000 字，长文请添加附件")
    from .preferences import load as run_preferences

    prefs = run_preferences(home) if not data.get("edit") else {}
    if prefs:
        args.max_turns = prefs["max_turns"]
    args.max_agents = validate_slots("max_agents", data.get("max_agents", prefs.get("max_agents", 4)))
    args.lean_slots = validate_slots("lean_slots", data.get("lean_slots", prefs.get("lean_slots", 0)))
    args.strategy = data.get("strategy", "auto")
    args.mode = data.get("mode", prefs.get("mode", DEFAULT_MODE))
    if args.strategy not in STRATEGIES:
        raise RunError("请选择有效的证明策略")
    if not isinstance(args.mode, str) or args.mode not in MODES:
        raise RunError("请选择有效的运行模式")
    if type(data.get("evaluate_on_completion", False)) is not bool:
        raise RunError("完成后评估须为布尔值")
    args.home, args.run = home_path(home), None
    if (args.home / "runs").is_symlink():
        raise RunError("运行目录异常，请检查本机设置")
    try:
        with _submission(args.home, data) as (intake, previous):
            if previous:
                return {"id": previous}
            default = connections.defaults(args.home, version=data.get("connection_version"))
            if data.get("edit"):
                saved = _owner(args.home, data["edit"])[2]
                default = dict(
                    model=saved.get("model") or connections.DEFAULT_MODEL,
                    roles=saved.get("role_models", {}),
                    efforts=saved.get("role_efforts", {}),
                )
                # Replacing the prepared workspace must preserve the project's original language.
                language = saved.get("language")
            if language in ("en", "zh-CN"):
                intake["language"] = language
            args.model = default["model"]
            roles = data.get("models", {})
            choices = role_models.snapshot(
                {"owner": "llm", "role_models": default["roles"]}, home=args.home, editable=True
            )
            if (
                not isinstance(roles, dict)
                or roles.keys() - choices["roles"].keys()
                or any(m is not None and m not in choices["choices"] for m in roles.values())
            ):
                raise RunError("请选择本机可用的角色模型")
            intake.update(
                connections.for_project(default, roles, home=args.home, efforts=data.get("efforts"))
            )
            domains = connections.domains(args.home, args.model, intake["role_models"])
            if expected_domains is not None and expected_domains != domains:
                raise RunError("模型服务地址已变化，请重新确认委托")
            location = _directory(_text(data.get("location", "")).strip())
            # Validate the destination before reserving a directory inside the source.
            if not args.system_env and data.get("preset") is None and not data.get("reuse"):
                args.environment = _directory(_text(data.get("environment", "")).strip(), environment=True)
                if location and args.environment and location.is_relative_to(args.environment):
                    raise RunError("请选择 Lean 背景工程以外的保存位置")
            if "reference_files" in data:
                from .references import _origin

                scans = data["reference_files"]
                validate_documents(data.get("files", []))
                if not isinstance(scans, list) or len(scans) + len(data.get("files", [])) > 8:
                    raise RunError("最多可添加 8 个文件")
                for item in scans:
                    if (
                        not isinstance(item, dict)
                        or set(item) != {"name", "origin"}
                        or _origin(args.home, item["origin"], "").get("format") != "pdf"
                    ):
                        raise RunError("请重新添加扫描件")
                validate_documents(
                    [dict(name=item["name"], content="PDF") for item in scans + data.get("files", [])]
                )
                intake["reference_files"] = scans
            origins = {
                f["name"]: f["origin"]
                for f in data.get("files", [])
                if isinstance(f, dict) and f.get("origin")
            }
            if origins:
                from .references import _origin

                for file in data["files"]:
                    _origin(args.home, file.get("origin"), file["content"])
                intake["origins"] = origins
            destination = data.get("collection")
            if destination:
                from .collections import attach, group

                if data.get("edit"):
                    raise RunError("项目集设置无效")
                group(args.home, destination)
            if pending is not None and not data.get("edit"):
                result = _reserve(args, data, title, intake, location, pending)
            else:
                result = _prepare(args, data, title, intake, location)
            if destination:
                attach(args.home, result["id"], destination)
            return result
    except (ProofError, OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error):
        if data.get("environment") or data.get("reuse"):
            raise RunError("未能创建项目，请检查背景工程和本地依赖是否完整、可读") from None
        raise RunError("无法创建项目，请检查文件内容和运行目录权限") from None
