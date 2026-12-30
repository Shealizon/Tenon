"""Intake for the local Owner. Web clients provide documents, never CLI arguments."""

from contextlib import ExitStack, closing, contextmanager
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unicodedata

from tenon.portable import (
    directory_fd,
    extended_path,
    file_lock,
    mount_directory,
    open_local,
    private_dir,
    relative_path,
)
from . import background, budget, role_models, connections
from .startup import STRATEGIES, StartOptions, start
from .proof import LAKE_FILES, META, PENDING, ProofError, inside, lake_root, workspace_names
from .report import delivery_markdown, save_review, usage_segments
from .scheduling import MODES, DEFAULT_MODE
from .slots import validate_slots
from .state import (
    FINISHED,
    LIVE,
    UNPREPARED,
    Journal,
    RUN_ID,
    RunError,
    check_database,
    encode,
    home_path,
    now,
    record,
    run_ids,
)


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
            or not relative_path(name)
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
        mount_directory(path / ".lake", root / ".lake")
    return root


def paper_name(source, config):
    """A legacy one-file submission stores its text only in input/paper.tex."""
    name = Path(str(config.get("paper_name") or source).replace("\\", "/")).name
    return name if Path(name).suffix.lower() in _EXTENSIONS else "paper.tex"


def single_upload(folder, config):
    """Resolve an anonymized package source only from this run's verified input."""
    from .monitor_library import _document_hash, _read_bytes, _stamp

    files = config.get("files")
    if config.get("input") != "paper" or config.get("file_ranges"):
        return None
    if not isinstance(files, list) or len(files) != 1:
        return None
    name = files[0]
    try:
        validate_documents([dict(name=name, content="x")])
        paper = folder / "input/paper.tex"
        upload = folder / "input/.uploads" / name
        proof = _document_hash(paper, _stamp(paper))
        doc = config.get("document")
        if not proof or (isinstance(doc, dict) and doc.get("sha256") and doc["sha256"] != proof):
            return None
        stamp = _stamp(upload)
        if proof == _document_hash(upload, stamp):
            return name
        # new_input normalizes Windows line endings in the private proof copy.
        original = _read_bytes(upload, stamp)
        normalized = original.replace(b"\r\n", b"\n").replace(b"\r", b"\n")
        if original and hashlib.sha256(normalized).hexdigest() == proof:
            return name
    except (OSError, RunError, ValueError):
        pass
    return None


def paper_pages(home, config):
    """Older projects have page counts only on their local upload receipts."""
    pages = dict(config["paper_pages"]) if isinstance(config.get("paper_pages"), dict) else {}
    origins = config.get("origins")
    if pages or not isinstance(origins, dict) or not (home / "pilot" / "papers").is_dir():
        return pages
    from .references import _origin

    for name, key in origins.items():
        if not name.lower().endswith(".pdf.txt"):
            continue
        try:
            meta = _origin(home, key, None)
            if isinstance(meta, dict) and meta.get("format") == "pdf" and meta.get("pages"):
                pages[name] = meta["pages"]
        except (RunError, OSError, ValueError):
            continue
    return pages


def _pdf_id(home, origin, content):
    """Resolve a local PDF receipt, including its binding to the extracted text."""
    from .references import _origin

    try:
        meta = _origin(home, origin, content)
        if meta.get("format") == "pdf" and re.fullmatch("[0-9a-f]{64}", meta.get("id", "")):
            return meta["id"]
    except (OSError, ValueError, RunError):
        pass
    return None


def template(home, run_id):
    """Return material for an independent commission. Never copy runtime state or read external inputs."""
    from .monitor_library import _bytes

    home = home_path(home)
    folder, row, config = _owner(home, run_id)
    files, missing = [], []
    uploads = config.get("files")
    if not uploads and config.get("input") == "paper":
        uploads = [paper_name(row["source"], config)]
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
        rawDigests={
            f["name"]: digest
            for f in files
            if f.get("origin") and (digest := _pdf_id(home, f["origin"], f["content"]))
        },
        pages=paper_pages(home, config),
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


def _request_hash(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def _reattached_retry(home, data, previous):
    """Recheck a retry against the original request, allowing only renewed PDF receipts."""
    retry = dict(data)
    changed = False
    for field in ("files", "reference_files"):
        if field not in data:
            continue
        items = data[field]
        if not isinstance(items, list) or len(items) > 8:
            return False
        retry[field] = []
        keys = (
            previous.get("origins", {})
            if field == "files"
            else {f["name"]: f["origin"] for f in previous.get("reference_files", [])}
        )
        for item in items:
            if not isinstance(item, dict) or not isinstance(item.get("name"), str):
                return False
            new, old = item.get("origin"), keys.get(item["name"])
            if new and old and new != old:
                text = item.get("content", "")
                if not isinstance(text, str):
                    return False
                digest = _pdf_id(home, new, text)
                if not digest or digest != _pdf_id(home, old, text):
                    return False
                item = dict(item, origin=old)
                changed = True
            retry[field].append(item)
    return changed and _request_hash(retry) == previous.get("request_hash")


@contextmanager
def _submission(home, data):
    """Treat retries as a single request across tabs and local monitor processes."""
    from .monitor_data import SnapshotUnavailable, _json, _local_owner, _read

    token = data.get("request_id")
    if token is None:
        yield {}, None
        return
    if not isinstance(token, str) or not re.fullmatch(r"[a-zA-Z0-9_-]{16,80}", token):
        raise RunError("提交编号无效")
    digest = _request_hash(data)
    folder = home / "runs"
    private_dir(folder, parents=True)
    fd = directory_fd(folder)
    try:
        file_lock(fd)
        for key in run_ids(home):
            try:
                with _read(home, key) as (path, db, row):
                    previous = _json(row["config"])
                    if previous.get("request_id") != token:
                        continue
                    owned = _local_owner(path, db)
            except SnapshotUnavailable as exc:
                # A busy journal may contain the receipt. Never dispatch twice.
                if any(part in str(exc.__cause__) for part in ("locked", "busy")):
                    raise RunError("运行记录暂不可用，请稍后重试") from exc
                continue
            except RunError:
                continue
            if not owned:
                raise RunError("仅本机项目所有者可操作")
            if previous.get("request_hash") != digest and not _reattached_retry(home, data, previous):
                raise RunError("提交内容已更改，请重新提交")
            yield {}, key
            return
        yield dict(request_id=token, request_hash=digest), None
    finally:
        os.close(fd)


def _publish_edit(current, stage, original):
    """Keep the run ID, lock, user settings and journal. Only replace a prepared input and project."""
    from .checkpoints import checkpoint
    from .monitor_data import _journal_guard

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
    with _journal_guard(current.id), ExitStack() as undo:
        with current.connect(write=True) as db:
            row = db.execute("SELECT * FROM run WHERE id=?", (current.id,)).fetchone()
            if not row or json.loads(row["config"]) != original or not editable(db, row, original):
                raise RunError("项目状态或设置已变化，请刷新后重试")
            if config.get("mathlib_startup", {}).get("cache") == "existing":
                # Move the unchanged environment inside the existing rollback
                # transaction. It is never shared with another run.
                old_main = inside(current.project, "main")
                new_main = inside(stage.project, "main")
                shutil.rmtree(new_main)
                old_main.rename(new_main)
                undo.callback(new_main.rename, old_main)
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


_editing = {}


def edit_stage(home, run, request_id):
    """Only ephemeral stage names. No pending papers or account data."""
    return _editing.get((home_path(home), run, request_id))


def _prepare(args, data, title, intake, location, *, reserved=None):
    home = args.home

    def cancelled():
        with reserved.connect(read_only=True) as db:
            if db.execute("SELECT state FROM run").fetchone()[0] != "preparing":
                raise RunError("已取消准备")
        return False

    def progress(phase, **metrics):
        if reserved is None:
            _editing[edit_key] = phase
            return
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
            edit_key = (home, current.id, data.get("request_id"))
            ctx.callback(_editing.pop, edit_key, None)
            progress("files")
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
            imports = {}
            args.environment, selected = environment(home, tmp / "preset", data["preset"], imports=imports)
            if imports:
                from tenon.kernel_gate import fingerprint

                intake.update(imports=imports, preset_digest=fingerprint([selected, imports]))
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
            private_dir(stage.path, exist_ok=False)
        else:
            stage = reserved or Journal.new(home, location=location)
        try:
            if not reserved:
                ctx.enter_context(stage.lock())
            if not reserved and "reference_sources" in data:
                from .reference_library import seed_intake

                seed_intake(stage, data)
            start(
                args,
                title=title,
                uploads=uploads,
                journal=stage,
                intake=intake,
                progress=progress if reserved or current else None,
                cancelled=cancelled if reserved else None,
                previous_mathlib=(current.project / "main", config["mathlib_seal"])
                if current and config.get("system_env") == "mathlib" and config.get("mathlib_seal")
                else None,
            )
            if current:
                progress("save")
                _publish_edit(current, stage, config)
            elif not reserved:
                stage.register_location()
            if uploads or intake.get("reference_files"):
                from .references import seed

                if current:
                    progress("references")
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


def _setup_failed(stage, error):
    from tenon.host_resources import Unavailable, resource_error

    if isinstance(error, (RunError, Unavailable)):
        detail = str(error)
    elif resource_error(error):
        detail = "系统文件或内存资源不足，请稍后重试"
    else:
        detail = "请检查工程、附件及本机依赖"
    with stage.connect(write=True) as db:
        if db.execute(
            "UPDATE run SET state='setup_failed',detail=?,updated=? WHERE state='preparing'", (detail, now())
        ).rowcount:
            record(db, "state", state="setup_failed", detail=detail)


def _prepare_and_start(request):
    """Hold the inherited lock until the approved input is fully materialized."""
    from .project_actions import _finish_submission

    fd = request["fd"]
    with os.fdopen(fd, "a") as lock:
        os.set_inheritable(lock.fileno(), False)
        args = StartOptions(**request["options"])
        args.home = Path(args.home)
        if args.environment:
            args.environment = Path(args.environment)
        stage = Journal.select(args.home, request["id"])
        if not os.path.samestat(os.fstat(fd), (stage.path / "owner.lock").stat()):
            raise RunError("无效的运行锁")
        try:
            _prepare(args, request["data"], request["title"], request["intake"], None, reserved=stage)
        except Exception as exc:
            _setup_failed(stage, exc)
            return
        shutil.rmtree(stage.path / ".submitted", ignore_errors=True)
    if request.get("start") is True:
        _finish_submission(stage)
    elif args.system_env == "mathlib":
        from .mathlib_warm import prewarm

        prewarm(stage.home, wait=True)


def _reserve(args, data, title, intake, location, publish, *, start):
    """Save one recovery copy. Only the private descriptor supplies input to Lean."""
    stage = Journal.new(args.home, location=location)
    with stage.lock() as fd:
        try:
            docs = stage.path / ".submitted"
            private_dir(docs, exist_ok=False)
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
            if "reference_sources" in data:
                from .reference_library import seed_intake

                seed_intake(stage, data)
            stage.init(None, uploads[0] if uploads else "", config)
            stage.register_location()
        except BaseException:
            shutil.rmtree(stage.path, ignore_errors=True)
            raise
        try:
            publish(stage.id)
        except Exception as exc:
            _setup_failed(stage, exc)
            raise
        options = {k: str(v) if isinstance(v, Path) else v for k, v in vars(args).items()}
        request = dict(
            fd=fd, id=stage.id, data=data, title=title, intake=intake, options=options, start=start
        )
        try:
            background.spawn(
                _prepare_and_start, request, pass_fds=(fd,), key_home=args.home if start else None
            )
        except (OSError, RuntimeError, ValueError) as exc:
            # The receipt was committed. A retry must show the failed project, never auto-launch it.
            _setup_failed(stage, exc)
            return {"id": stage.id, "preparing": False}
    return {"id": stage.id, "preparing": True}


def _check_selection(home, data):
    """Validate the ordered selection without retaining a second copy of the files."""
    from .references import _origin

    documents = data.get("files", [])
    scans = data.get("reference_files", [])
    if not isinstance(documents, list) or not isinstance(scans, list) or len(documents) + len(scans) > 8:
        raise RunError("最多可添加 8 个文件")
    manifest = []
    for item in documents + scans:
        if not isinstance(item, dict) or not isinstance(item.get("content", ""), str):
            raise RunError("请重新选择委托附件")
        text = item.get("content", "")
        _origin(home, item.get("origin"), text)
        manifest.append(
            dict(
                name=item.get("name"),
                digest=hashlib.sha256(text.encode()).hexdigest(),
                origin=item.get("origin") or "",
            )
        )
    if manifest != data.get("selection"):
        raise RunError("委托附件清单已变化，请核对后重新提交")


def submit(home, data, **kwargs):
    """Browser clients can follow a setup receipt even for a paused Mathlib project."""
    return create(home, data, background_setup=True, **kwargs)


def create(
    home,
    data,
    *,
    start=False,
    thread=None,
    expected_domains=None,
    language=None,
    _receipt=None,
    background_setup=False,
):
    """Create a paused project or explicitly hand off its preparation and launch."""
    fields = {
        "title",
        "problem",
        "files",
        "reference_files",
        "reference_sources",
        "selection",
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
    if os.environ.get("TENON_TOKEN_FILE"):
        raise RunError("仅本机工作区所有者可操作")
    if type(start) is not bool or (thread is not None and not isinstance(thread, str)):
        raise RunError("委托启动参数无效")
    if "reference_sources" in data and (data.get("edit") or not data.get("files")):
        raise RunError("仅新建项目可复用文献标注")
    if "selection" in data:
        _check_selection(home_path(home), data)
        data = {k: v for k, v in data.items() if k != "selection"}
    if data.get("edit") and (start or thread):
        raise RunError("修改已有委托后请单独启动")
    title = _text(data.get("title", "")).strip()
    if len(title) > 80 or not title.isprintable():
        raise RunError("项目名称请使用 80 字以内的单行文本")
    args = StartOptions(owner="llm", paused=True, home=home_path(home))
    args.system_env = data.get("system_env")
    if args.system_env is not None and (
        args.system_env not in ("mathlib", "basic")
        or data.get("preset") is not None
        or data.get("reuse")
        or data.get("environment")
    ):
        raise RunError("请选择一个 Lean 环境，系统预设不可与其他工程叠加")
    from .scope import validate_math_text

    args.problem = validate_math_text(_text(data.get("problem", ""))).strip()
    if not args.problem and not data.get("files"):
        raise RunError("请填写委托或添加文件")
    if len(args.problem) > 50000:
        raise RunError("委托内容最多 50,000 字，长文请添加附件")
    from .preferences import load as run_preferences

    prefs = run_preferences(home) if not data.get("edit") else {}
    if prefs:
        args.max_turns = prefs["max_turns"]
    args.max_agents = validate_slots(
        "max_agents", data.get("max_agents", prefs.get("max_agents", args.max_agents))
    )
    args.lean_slots = validate_slots(
        "lean_slots", data.get("lean_slots", prefs.get("lean_slots", args.lean_slots))
    )
    args.strategy = data.get("strategy", args.strategy)
    args.mode = data.get("mode", prefs.get("mode", DEFAULT_MODE))
    if args.strategy not in STRATEGIES:
        raise RunError("请选择有效的证明策略")
    if not isinstance(args.mode, str) or args.mode not in MODES:
        raise RunError("请选择有效的运行模式")
    if type(data.get("evaluate_on_completion", False)) is not bool:
        raise RunError("完成后评估须为布尔值")
    if (args.home / "runs").is_symlink():
        raise RunError("运行目录异常，请检查本机设置")
    # Include the launch and binding intent in the idempotency check. Preserve
    # the original hash for older synchronous clients.
    submission = dict(data)
    if start:
        submission["start"] = True
    if thread:
        submission["thread"] = thread
    try:
        with _submission(args.home, submission) as (intake, previous):
            if thread:
                from .pilot import _store, _thread

                # Retrying an accepted request must find the actual binding.
                with _store(args.home) as db:
                    if previous:
                        if not db.execute(
                            "SELECT 1 FROM threads WHERE id=? AND run=?", (thread, previous)
                        ).fetchone():
                            raise RunError("项目已创建，但对话未绑定，请检查项目列表")
                    elif _thread(db, "", thread)["pending"]:
                        raise RunError("请等待对话结束后绑定项目")
            if previous:
                if _receipt:
                    _receipt(previous)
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
            roles = data.get("models", {})
            choices = role_models.snapshot(
                {"owner": "llm", "role_models": default["roles"]}, home=args.home, editable=True
            )
            routes = connections.for_project(
                default, roles, home=args.home, efforts=data.get("efforts"), available=choices
            )
            args.model = routes.pop("model")
            intake.update(routes)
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
                    meta = _origin(args.home, file.get("origin"), file["content"])
                    if meta.get("format") == "pdf" and meta.get("pages"):
                        intake.setdefault("paper_pages", {})[file["name"]] = meta["pages"]
                intake["origins"] = origins
            destination = data.get("collection")
            if destination:
                from .collections import attach, group

                if data.get("edit"):
                    raise RunError("项目集设置无效")
                group(args.home, destination)

            def publish(key):
                if destination:
                    attach(args.home, key, destination)
                if thread:
                    from .pilot import dispatch

                    dispatch(args.home, dict(action="bind", run=key, thread=thread))
                if _receipt:
                    _receipt(key)

            if start or (background_setup and args.system_env == "mathlib" and not data.get("edit")):
                return _reserve(args, data, title, intake, location, publish, start=start)
            result = _prepare(args, data, title, intake, location)
            publish(result["id"])
            if args.system_env == "mathlib":
                from .mathlib_warm import prewarm

                prewarm(args.home)
            return result
    except (ProofError, OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error):
        if data.get("environment") or data.get("reuse"):
            raise RunError("未能创建项目，请检查背景工程和本地依赖是否完整、可读") from None
        raise RunError("无法创建项目，请检查文件内容和运行目录权限") from None


def _copy_tree(src, dst):
    """Clone a directory preserving mtimes and independent files; use APFS CoW on macOS."""
    if sys.platform == "darwin" and src.stat().st_dev == dst.parent.stat().st_dev:
        result = subprocess.run(["cp", "-cRp", str(src), str(dst)], capture_output=True)
        if result.returncode == 0:
            return
        shutil.rmtree(dst, ignore_errors=True)
    shutil.copytree(src, dst, symlinks=True)


def _rewrite_ledger(path, old_id, new_id):
    """Update run_id attribution in a workspace ledger without touching snapshots or hashes."""
    if not path.is_file() or path.is_symlink():
        return
    needle = old_id.encode("utf-8")
    temp = None
    changed = False
    try:
        with path.open("rb") as stream, tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
            temp = Path(tmp.name)
            for line in stream:
                if needle in line:
                    try:
                        entry = json.loads(line.decode("utf-8"))
                    except (UnicodeDecodeError, ValueError):
                        entry = None
                    if isinstance(entry, dict) and entry.get("run_id") == old_id:
                        entry["run_id"] = new_id
                        line = (encode(entry) + "\n").encode("utf-8")
                        changed = True
                tmp.write(line)
        if changed:
            os.chmod(temp, path.stat().st_mode & 0o777)
            temp.replace(path)
    finally:
        if temp is not None:
            temp.unlink(missing_ok=True)


def _rewrite_project_ledgers(project_dir, plan_rel, old_id, new_id):
    meta_path = project_dir / META
    if not meta_path.is_file() or meta_path.is_symlink() or not isinstance(plan_rel, str):
        return
    try:
        meta = json.loads(meta_path.read_bytes())
        base = inside(project_dir, plan_rel).parent
    except (OSError, ValueError, ProofError):
        return
    workspaces = meta.get("workspaces")
    if not isinstance(workspaces, list):
        return
    for name in workspaces:
        if not isinstance(name, str):
            continue
        try:
            root = inside(base, name)
        except ProofError:
            continue
        state_dir = root / ".tenon"
        if state_dir.is_dir() and not state_dir.is_symlink():
            for ledger in ("operations.jsonl", "verifications.jsonl"):
                _rewrite_ledger(state_dir / ledger, old_id, new_id)


def _default_duplicate_title(home, raw_title, *, importing=False):
    from .monitor_data import list_runs

    cleaned = "".join(ch for ch in " ".join(str(raw_title or "").split()) if ch.isprintable()).strip()
    if not cleaned:
        cleaned = "项目"
    base = re.sub(r"\s+(?:副本|Copy)(?:\s+\d+)?$", "", cleaned, flags=re.I).strip() or cleaned
    marker = " 副本"
    if importing and (suffix := re.search(r"(?<=\S)副本(?:\s+\d+)?$", base)):
        # Keep compound names like 隔离副本 instead of appending a second 副本.
        base, marker = base[: suffix.start()], "副本"
    existing = set()
    for item in list_runs(home):
        label = item.get("title") or item.get("statement") or item.get("goal") or ""
        label = " ".join(str(label).split()).strip()
        if label:
            existing.add(label.casefold())
    n = 1
    while True:
        suffix = marker if n == 1 else f"{marker} {n}"
        head = base[: 80 - len(suffix)].rstrip() or "项目"
        candidate = head + suffix
        if candidate.casefold() not in existing:
            return candidate
        n += 1


def _rewrite_path(value, source_folder, dest_dir):
    if not isinstance(value, str) or not value:
        return value
    try:
        path = Path(value)
        if path.is_relative_to(source_folder):
            return str(dest_dir / path.relative_to(source_folder))
    except (OSError, ValueError):
        pass
    return value


def _rewrite_text_file(src, dst, replacements):
    text = src.read_text(encoding="utf-8")
    for old, new in replacements:
        text = text.replace(old, new)
    dst.write_text(text, encoding="utf-8")


def _ensure_dependency_checkpoint(dest_journal, plan_rel):
    """Preserve exportability when a completed project has dependency-only workspaces."""
    from .checkpoints import checkpoint
    from .monitor_report import _layout

    meta, goals, roots = _layout(dest_journal.path, {"plan": plan_rel})
    if not roots:
        return
    bound = {g["proof"].split("#")[0] for g in goals.values() if isinstance(g, dict) and g.get("proof")}
    if not (set(roots) - bound):
        return
    saved = checkpoint(dest_journal, automatic=True)
    with dest_journal.connect(write=True) as conn:
        latest = conn.execute(
            "SELECT id,data FROM events WHERE kind='checkpoint' ORDER BY id DESC LIMIT 1"
        ).fetchone()
        if latest:
            payload = json.loads(latest["data"])
            payload.update(saved)
            conn.execute("UPDATE events SET data=? WHERE id=?", (encode(payload), latest["id"]))
        else:
            record(conn, "checkpoint", **saved)


def _new_copy_database(path):
    # Give the new file the user's private ACL before SQLite opens it.
    os.close(open_local(path, os.O_CREAT | os.O_EXCL | os.O_RDWR))
    return closing(sqlite3.connect(path))


def duplicate(home, run_id, *, title=None, request_id=None, _transfer=None):
    """Clone a quiescent project without recompiling Lean, preserving all data and delivery results."""
    from .monitor_data import _journal_guard
    from .roles import Roles, builtin_prover

    if not isinstance(run_id, str) or not RUN_ID.fullmatch(run_id):
        raise RunError("请选择有效的项目")
    if title is not None:
        title = _text(title).strip()
        if not title or len(title) > 80 or not title.isprintable():
            raise RunError("请使用 1–80 字的项目名")
    home = home_path(home)
    runs_dir = home / "runs"
    if runs_dir.is_symlink():
        raise RunError("运行目录异常，请检查本机设置")
    submission = {"action": "duplicate", "id": run_id}
    if title is not None:
        submission["title"] = title
    if request_id is not None:
        submission["request_id"] = request_id
    try:
        with _submission(home, submission) as (intake, previous):
            if previous:
                return {"id": previous}
            source_folder, row, config = _owner(_transfer.home if _transfer else home, run_id)
            if _transfer and source_folder != _transfer.folder:
                raise RunError("源项目位置已变更")
            if row["state"] in UNPREPARED:
                raise RunError("工程尚未准备就绪，暂不可创建副本")
            if row["state"] in LIVE:
                raise RunError("请先暂停项目再创建副本")
            source_journal = Journal(source_folder, home=home)
            try:
                lock_ctx = _transfer.lock() if _transfer else source_journal.lock()
                lock_ctx.__enter__()
            except RunError:
                if _transfer:
                    raise
                raise RunError("请先暂停项目再创建副本") from None
            try:
                source_project = source_folder / "project"
                if not source_project.is_dir() or source_project.is_symlink():
                    raise RunError("源项目工程目录不可用")
                if (source_project / PENDING).exists():
                    raise RunError("源项目存在未完成的工程事务，请先检查工程")
                resolved_title = title or _default_duplicate_title(
                    home,
                    config.get("title") or config.get("request") or row.get("statement") or row.get("goal"),
                    importing=_transfer is not None,
                )
                dest_parent = runs_dir if _transfer else source_folder.parent
                if dest_parent != runs_dir:
                    if dest_parent.is_symlink() or not os.access(dest_parent, os.W_OK | os.X_OK):
                        dest_parent = runs_dir
                private_dir(dest_parent, parents=True)
                with tempfile.TemporaryDirectory(
                    dir=extended_path(dest_parent), prefix=".tenon-duplicate-"
                ) as tmp:
                    while True:
                        new_id = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-") + secrets.token_hex(5)
                        dest_dir = dest_parent / new_id
                        if not dest_dir.exists() and not (runs_dir / (new_id + ".location")).exists():
                            break
                    # Only TemporaryDirectory uses the extended namespace. Keep
                    # canonical paths for containment checks and journal data.
                    stage_dir = dest_parent / Path(tmp).name / new_id
                    private_dir(stage_dir)

                    # 1. Snapshot SQLite databases cleanly via SQLite backup API.
                    if _transfer:
                        _transfer.snapshot(stage_dir)
                    else:
                        dest_db = stage_dir / "runtime.sqlite3"
                        with (
                            _journal_guard(run_id),
                            source_journal.connect() as src_conn,
                            _new_copy_database(dest_db) as dst_conn,
                        ):
                            src_conn.backup(dst_conn)
                            if dst_conn.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                                raise RunError("源项目数据库校验未通过，无法创建副本")

                        ref_src = source_folder / "references.sqlite3"
                        if check_database(ref_src, "源资料库不可用", create=False):
                            from .references import check_copy

                            ref_dst = stage_dir / "references.sqlite3"
                            with (
                                closing(
                                    sqlite3.connect(ref_src.as_uri() + "?mode=ro", uri=True, timeout=5)
                                ) as r_src,
                                _new_copy_database(ref_dst) as r_dst,
                            ):
                                r_src.execute("PRAGMA trusted_schema=OFF")
                                r_dst.execute("PRAGMA trusted_schema=OFF")
                                r_src.backup(r_dst)
                            check_copy(ref_dst)

                    # 2. Clone project workspace (including .lake build cache) without recompilation.
                    dest_project = stage_dir / "project"
                    _copy_tree(source_project, dest_project)
                    (dest_project / ".proof.lock").unlink(missing_ok=True)
                    for leftover in dest_project.iterdir():
                        if leftover.name.startswith((".verify-", ".repair-", ".tenon-intake-")):
                            if leftover.is_dir() and not leftover.is_symlink():
                                shutil.rmtree(leftover, ignore_errors=True)
                            else:
                                leftover.unlink(missing_ok=True)

                    for sub in ("input",) if _transfer else ("input", "revisions"):
                        src_sub = source_folder / sub
                        if src_sub.is_dir() and not src_sub.is_symlink():
                            _copy_tree(src_sub, stage_dir / sub)

                    if _transfer:
                        _transfer.revisions(stage_dir, config)
                        _transfer.artifacts(stage_dir, config)

                    # 3. Rebind runtime.sqlite3 to the new run ID and clean live-only session state.
                    stage_journal = Journal(stage_dir, home=home)
                    with stage_journal.connect(write=True) as conn:
                        raw_row = conn.execute("SELECT * FROM run").fetchone()
                        if not raw_row or raw_row["id"] != run_id:
                            raise RunError("源项目数据库与目录不一致")
                        new_config = json.loads(raw_row["config"])
                        plan_rel = new_config.get("plan")
                        new_config["title"] = resolved_title
                        for key in ("archived", "archive_batch", "favorite", "request_id", "request_hash"):
                            new_config.pop(key, None)
                        new_config.update(intake)
                        new_config["usage_prefix"] = usage_segments(conn, run_id, new_config)[1]
                        new_config["duplicated_from"] = run_id
                        # Preserve historical logs, never charge the parent's stalled time to its copy.
                        new_config["progress_origin"] = dict(
                            revision=new_config.get("revision", 1),
                            event=conn.execute("SELECT coalesce(max(id),0) FROM events").fetchone()[0],
                        )
                        if new_config.get("environment"):
                            new_config["environment"] = _rewrite_path(
                                new_config["environment"], source_folder, dest_dir
                            )
                        tables = {
                            t[0] for t in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")
                        }
                        if _transfer:
                            _transfer.rebind(home, new_config, conn, tables)
                        budget.reset(new_config)
                        new_source = (
                            _transfer.source_path(raw_row["source"], stage_dir, dest_dir, new_config)
                            if _transfer
                            else _rewrite_path(raw_row["source"], source_folder, dest_dir)
                        )
                        new_state = "interrupted" if raw_row["state"] in LIVE else raw_row["state"]
                        new_detail = (
                            "后台进程已退出，可以从本项目的记录恢复。"
                            if raw_row["state"] in LIVE
                            else raw_row["detail"]
                        )
                        stamp = now()
                        conn.execute(
                            """UPDATE run SET id=?, source=?, config=?, state=?, pid=NULL,
                               created=?, updated=?, detail=?""",
                            (new_id, new_source, encode(new_config), new_state, stamp, stamp, new_detail),
                        )
                        for ev in conn.execute("SELECT id,data FROM events WHERE kind='prepared'").fetchall():
                            try:
                                payload = json.loads(ev["data"])
                            except ValueError:
                                continue
                            if isinstance(payload, dict) and isinstance(payload.get("source"), str):
                                updated_src = (
                                    new_source
                                    if _transfer
                                    else _rewrite_path(payload["source"], source_folder, dest_dir)
                                )
                                if updated_src != payload["source"]:
                                    payload["source"] = updated_src
                                    conn.execute(
                                        "UPDATE events SET data=? WHERE id=?", (encode(payload), ev["id"])
                                    )
                        conn.execute("UPDATE agents SET status='idle', task=NULL, thread_id=NULL")
                        if "prover_threads" in tables:
                            conn.execute("DELETE FROM prover_threads")
                        has_roles = bool({"role_actors", "role_grants"} & tables)
                        for table in ("role_actors", "role_grants"):
                            if table in tables:
                                conn.execute("DELETE FROM " + table)

                    if has_roles:
                        Roles(stage_journal)
                    if new_state not in FINISHED:
                        for job in stage_journal.pending() + stage_journal.conditions():
                            if not builtin_prover(job["agent"], job["goal"], new_config):
                                stage_journal.job(job, "released", "项目副本未继承外部授权，需重新指派")

                    # 4. Update run_id in .tenon ledgers so verification & delivery stay 100% valid.
                    _rewrite_project_ledgers(dest_project, plan_rel, run_id, new_id)

                    # 5. Copy and rebind delivery, scope, review, and profile artifacts.
                    scope_src = source_folder / "scope.json"
                    if scope_src.is_file() and not scope_src.is_symlink():
                        shutil.copy2(scope_src, stage_dir / "scope.json")

                    profile_src = source_folder / "profile.json"
                    if profile_src.is_file() and not profile_src.is_symlink():
                        try:
                            profile_data = json.loads(profile_src.read_bytes())
                        except ValueError:
                            profile_data = None
                        if (
                            isinstance(profile_data, dict)
                            and isinstance(profile_data.get("run"), dict)
                            and profile_data["run"].get("id") == run_id
                        ):
                            profile_data["run"]["id"] = new_id
                            (stage_dir / "profile.json").write_text(encode(profile_data), encoding="utf-8")
                        else:
                            shutil.copy2(profile_src, stage_dir / "profile.json")

                    rewritten_delivery = None
                    delivery_src = source_folder / "delivery.json"
                    if delivery_src.is_file() and not delivery_src.is_symlink():
                        try:
                            delivery_data = json.loads(delivery_src.read_bytes())
                        except ValueError:
                            delivery_data = None
                        if isinstance(delivery_data, dict) and delivery_data.get("id") == run_id:
                            delivery_data["id"] = new_id
                            delivery_data["project"] = str(dest_dir / "project")
                            if isinstance(plan_rel, str) and delivery_data.get("plan"):
                                delivery_data["plan"] = str(dest_dir / "project" / plan_rel)
                            (stage_dir / "delivery.json").write_text(
                                json.dumps(delivery_data, ensure_ascii=False, indent=2) + "\n",
                                encoding="utf-8",
                            )
                            rewritten_delivery = delivery_data
                        else:
                            shutil.copy2(delivery_src, stage_dir / "delivery.json")

                    replacements = [(str(source_folder), str(dest_dir)), (run_id, new_id)]
                    delivery_md = source_folder / "delivery.md"
                    if delivery_md.is_file() and not delivery_md.is_symlink():
                        rendered = None
                        if rewritten_delivery is not None and isinstance(
                            rewritten_delivery.get("items"), list
                        ):
                            try:
                                rendered = delivery_markdown(rewritten_delivery)
                            except (KeyError, TypeError, ValueError):
                                rendered = None
                        if rendered is not None:
                            (stage_dir / "delivery.md").write_text(rendered, encoding="utf-8")
                        else:
                            _rewrite_text_file(delivery_md, stage_dir / "delivery.md", replacements)

                    review_md = source_folder / "review.md"
                    if review_md.is_file() and not review_md.is_symlink():
                        _rewrite_text_file(review_md, stage_dir / "review.md", replacements)

                    # 6. Publish atomically.
                    with ExitStack() as publication:
                        if _transfer:
                            _transfer.progress("publish")
                            if new_state == "completed" and isinstance(plan_rel, str):
                                _ensure_dependency_checkpoint(
                                    Journal(stage_dir, home=stage_dir.parent), plan_rel
                                )
                            publication.enter_context(_transfer.publish(home, stage_dir))
                        stage_dir.rename(dest_dir)
                        dest_journal = Journal(dest_dir, home=home)
                        try:
                            dest_journal.register_location()
                            if not _transfer and new_state == "completed" and isinstance(plan_rel, str):
                                _ensure_dependency_checkpoint(dest_journal, plan_rel)
                        except BaseException:
                            shutil.rmtree(dest_dir, ignore_errors=True)
                            (runs_dir / (new_id + ".location")).unlink(missing_ok=True)
                            raise
                    # Keep the duplicate in the same collection if the source belongs to one.
                    try:
                        from .collections import attach, read as read_collections

                        group_id = (
                            _transfer.collection
                            if _transfer
                            else read_collections(home)["members"].get(run_id)
                        )
                        if group_id:
                            attach(home, new_id, group_id)
                    except (ImportError, RunError, OSError, ValueError, KeyError):
                        pass
                    return {"id": new_id, "title": resolved_title, "state": new_state}
            finally:
                lock_ctx.__exit__(None, None, None)
    except RunError:
        raise
    except (ProofError, OSError, ValueError, KeyError, TypeError, AttributeError, sqlite3.Error):
        raise RunError("无法创建项目副本，请检查磁盘空间、项目文件和本机权限") from None
