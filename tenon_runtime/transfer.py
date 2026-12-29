"""Portable project backups and read-only selections. Never transfer model sessions."""

from collections import Counter
from contextlib import closing, contextmanager
from hashlib import sha256
from io import BytesIO
from zipfile import BadZipFile, ZIP_DEFLATED, ZipFile
import json
import os
from pathlib import Path, PureWindowsPath
from tempfile import TemporaryFile
import re
import shutil
import sqlite3
import stat

from tenon.portable import (
    directory_fd,
    file_lock,
    lease_fd,
    owned,
    private,
    private_dir,
    private_stage,
    write_private,
)

from tenon.store import file_digest
from . import budget, collections, commission, connections, papers
from .proof import PENDING
from .state import (
    LIVE,
    RUN_ID,
    UNPREPARED,
    RunError,
    check_database,
    default_home,
    encode,
    home_path,
)


_CHANGED = "源项目已更改，请核对后重新导出"
_CHAT = "project-chat.txt"
_RESULTS = ("scope.json", "review.md", "delivery.md", "delivery.json")
_CONTENT = ("request", "lean", "results", "references", "chat", "log")


def _stamp(folder):
    if folder.resolve() != folder or not owned(folder):
        raise RunError("源项目位置不可用")
    stamp = {}
    for name in ("runtime.sqlite3", "references.sqlite3"):
        path = folder / name
        if not check_database(path, "源项目数据库不可用", create=False):
            if name == "runtime.sqlite3":
                raise RunError(_CHANGED)
            continue
        for suffix in ("", "-wal", "-journal"):
            item = folder / (name + suffix)
            if item.exists():
                s = item.stat()
                if suffix == "-journal" and s.st_size:
                    raise RunError("源项目正在写入，请稍后重试")
                stamp[item.name] = [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]
    for marker in (folder / "revision.pending", folder / "project" / PENDING):
        if marker.exists() or marker.is_symlink():
            raise RunError("源项目存在未完成的事务")
    # Only the exported files participate in the revision guard. Lake caches
    # and external dependencies are never read or copied into portable archives.
    from .checkpoints import _files

    files = sha256()
    for parent in ("input", "project", "revisions"):
        base = folder / parent
        if base.is_symlink():
            raise RunError("项目目录包含外部链接")
        if base.is_dir():
            for path in _files(base):
                if "sessions" in path.relative_to(base).parts:
                    continue
                meta = path.stat()
                files.update(
                    encode(
                        [str(path), meta.st_ino, meta.st_size, meta.st_mtime_ns, meta.st_ctime_ns]
                    ).encode()
                )
    for name in (*_RESULTS, _CHAT):
        path = folder / name
        if path.exists():
            meta = _regular(path).stat()
            files.update(
                encode([name, meta.st_ino, meta.st_size, meta.st_mtime_ns, meta.st_ctime_ns]).encode()
            )
    stamp["project"] = files.hexdigest()
    return stamp


def _check_journal(stage):
    """Apply the same journal and debit checks as doctor, on the private snapshot only."""
    from .recovery import _journal
    from .state import Journal

    def issue(_code, message, *, warning=False):
        if not warning:
            raise RunError(message)

    row, *_ = _journal(Journal(stage, home=stage.parent), {}, issue, False)
    return row["config"]


class Transfer:
    def __init__(self, home, folder, stamp, progress, collection="", *, packaged=False):
        self.collection = collection
        self.packaged = packaged
        self.home, self.folder, self.stamp = home, folder, stamp
        self.progress = progress or (lambda phase: None)

    @contextmanager
    def lock(self):
        # A freshly cloned, never-run project may have no lock. Don't create
        # one on the source. Its appearance or a database write aborts publish.
        path = self.folder / "owner.lock"
        try:
            fd = lease_fd(path, probe=True) if path.exists() else None
        except BlockingIOError:
            raise RunError("请先暂停项目再创建副本") from None
        try:
            self.lock_id = os.fstat(fd) if fd is not None else None
            self.guard()
            yield
        finally:
            if fd is not None:
                os.close(fd)

    def guard(self):
        lock = self.folder / "owner.lock"
        if (
            lock.is_symlink()
            or lock.exists() != (self.lock_id is not None)
            or self.lock_id is not None
            and not os.path.samestat(lock.stat(), self.lock_id)
            or _stamp(self.folder) != self.stamp
        ):
            raise RunError(_CHANGED)

    def snapshot(self, stage):
        # Open SQLite on private copies only, including any committed WAL.
        self.progress("snapshot")
        with private_stage(stage.parent, ".db-") as scratch:
            for name in self.stamp.keys() - {"project"}:
                shutil.copyfile(self.folder / name, scratch / name)
            self.guard()
            for name in ("runtime.sqlite3", "references.sqlite3"):
                if name not in self.stamp:
                    continue
                with (
                    closing(sqlite3.connect(scratch / name)) as src,
                    closing(sqlite3.connect(stage / name)) as db,
                ):
                    src.execute("PRAGMA trusted_schema=OFF")
                    db.execute("PRAGMA trusted_schema=OFF")
                    src.backup(db)
                    if db.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                        raise RunError("项目数据库校验未通过")
                    if (
                        name == "references.sqlite3"
                        and db.execute(
                            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='batches'"
                        ).fetchone()
                    ):
                        if db.execute(
                            "SELECT 1 FROM batches WHERE pid IS NOT NULL AND state IN ('running','pending') AND op!='stage'"
                        ).fetchone():
                            raise RunError("资料仍在处理中，请稍后重试")
                        db.execute("DELETE FROM batches WHERE op='stage'")
                        db.execute("UPDATE batches SET pid=NULL")
                        db.commit()
        self.progress("files")

    def source_path(self, original, stage, dest, config):
        if name := commission.single_upload(stage, config):
            return str(dest / "input/.uploads" / name)
        source = Path(original)
        if source.is_relative_to(self.folder):
            relative = source.relative_to(self.folder)
            if ".." not in relative.parts and (stage / relative).exists():
                return str(dest / relative)
        for candidate in (Path("input/.uploads") / source.name, Path("input/paper.tex"), Path("input")):
            if (stage / candidate).exists():
                return str(dest / candidate)
        return str(dest / "project")

    def rebind(self, home, config, conn, tables):
        conn.execute("PRAGMA secure_delete=ON")
        if config.get("input") == "paper" and not config.get("files"):
            source = conn.execute("SELECT source FROM run").fetchone()[0]
            config["paper_name"] = commission.paper_name(source, config)
        for key in (
            "prover_effort",
            "thread_id",
            "owner_thread",
            "manager_thread",
            "session_id",
            "auth",
            "authorization",
            "access_token",
            "refresh_token",
            "secret",
            "password",
            "api_key_file",
            "api_key",
            "token_file",
            "api_base",
            "api_token",
            "connection",
            "environment",
        ):
            config.pop(key, None)
        if home is None:
            for key in ("codex", "role_models", "role_efforts", "model", "request_id", "request_hash"):
                config.pop(key, None)
        else:
            config.update(connections.for_project(connections.defaults(home), {}, home=home))
            config.update(codex=os.environ.get("TENON_CODEX") or "codex", codex_auto=True)
        meter = config.get("meter")
        # Early v1 archives stripped both mandatory quota-cache fields. Only
        # normalize that exact shape after package authentication, never live data.
        if self.packaged and isinstance(meter, dict) and not {"windows", "observed_at"} & meter.keys():
            meter.update(windows=[], observed_at=None)
            meter.pop("quota_source", None)
        budget.check(config)
        if meter is not None:
            for key in ("last_account", "quota_account", "quota_source", "quota_retry", "quota_provider"):
                meter.pop(key, None)
            meter.update(windows=[], observed_at=None, checked=None)

        # A thread's total is cumulative, including manual turns. Re-key the
        # history and its high-water marks together, without carrying a session.
        aliases, totals = {}, {}
        for row in conn.execute(
            "SELECT id,kind,data FROM events WHERE kind='token_usage' OR data LIKE '%thread_id%' ORDER BY id"
        ):
            data = json.loads(row["data"])
            thread = data.get("thread_id")
            if row["kind"] == "token_usage":
                total = data.get("total")
                if (
                    not isinstance(thread, str)
                    or not thread
                    or type(total) is not int
                    or not 0 <= total < 2**63
                ):
                    raise RunError("会话累计用量异常，请检查原项目")
                totals[thread] = max(totals.get(thread, 0), total)
            if thread:
                data["thread_id"] = aliases.setdefault(thread, "history-" + str(len(aliases)))
                conn.execute("UPDATE events SET data=? WHERE id=?", (encode(data), row["id"]))
        # Archives must have an empty table. Never reconstruct a missing or
        # inconsistent source ledger when copying from an actual workspace.
        if not self.packaged:
            previous = (
                dict(conn.execute("SELECT thread,total FROM budget_threads"))
                if "budget_threads" in tables
                else {}
            )
            if previous != totals:
                raise RunError("会话累计用量与日志不一致，请检查原项目")
        if "budget_threads" in tables:
            conn.execute("DELETE FROM budget_threads")
        if home is not None and totals:
            conn.execute(
                "CREATE TABLE IF NOT EXISTS budget_threads(thread TEXT PRIMARY KEY, total INTEGER NOT NULL)"
            )
            conn.executemany(
                "INSERT INTO budget_threads(thread,total) VALUES(?,?)",
                ((aliases[thread], total) for thread, total in totals.items()),
            )

    def revisions(self, stage, config):
        # As for checkpoints, never recurse into a revision's sessions directory.
        from .checkpoints import _ARCHIVE
        from .proof import inside

        for entry in config.get("revisions", ()):
            base = f"revisions/v{entry['version']}{entry.get('archive', '')}"
            if not _ARCHIVE.fullmatch(base + "/history.json"):
                raise RunError("历史委托路径无效")
            for name in ("history.json", "scope.json", "delivery.json", "delivery.md", "review.md"):
                path = inside(self.folder, base + "/" + name)
                if path.exists():
                    private_dir(stage / base, parents=True)
                    shutil.copyfile(_regular(path), stage / base / name)

    def artifacts(self, stage, config):
        self.progress("verify")
        # Imported trees were extracted with a path allowlist and no symlinks.
        for name in ("project", "input", "revisions"):
            base = stage / name
            if base.exists():
                from .checkpoints import _files

                for path in _files(base):
                    if _digest(path) != _digest(self.folder / path.relative_to(stage)):
                        raise RunError("工程文件校验未通过")
        if (self.folder / _CHAT).exists():
            shutil.copyfile(_regular(self.folder / _CHAT), stage / _CHAT)
        _copy_papers(self.home, stage.parent, stage, config)
        self.guard()

    @contextmanager
    def publish(self, home, stage):
        """Keep external artifacts private until the run can be committed."""
        _check_journal(stage)
        originals = stage.parent / "pilot" / "papers"
        backup = stage.parent / "checkpoints" / stage.name
        linked = {}
        moved = None
        fd = directory_fd(home)
        try:
            file_lock(fd)
            self.guard()
            if originals.exists():
                folder = papers._storage(home)
                for source in originals.iterdir():
                    target = folder / source.name
                    try:
                        os.link(source, target)
                    except FileExistsError:
                        if _digest(target) != _digest(source):
                            raise RunError("原件与本地资料冲突，已保留本地资料")
                    else:
                        # Readers reject multiple links. Keep our link until commit
                        # so a concurrent writer can replace, but cannot adopt, it.
                        linked[target] = source.stat()
            if backup.exists():
                from .checkpoints import _repository

                destination = _repository(home, stage.name)
                private_dir(destination.parent)
                if destination.exists():
                    raise RunError("目标检查点目录已存在")
                backup.rename(destination)
                moved = destination.stat()
            yield
        except BaseException:
            if moved and destination.exists() and os.path.samestat(moved, destination.lstat()):
                if destination.stat().st_mtime_ns == moved.st_mtime_ns:
                    destination.rename(backup)
            for target, original in linked.items():
                try:
                    current = target.lstat()
                except FileNotFoundError:
                    continue
                if (
                    os.path.samestat(current, original)
                    and current.st_nlink == 2
                    and current.st_ctime_ns == original.st_ctime_ns
                ):
                    target.unlink(missing_ok=True)
            raise
        else:
            for target in linked:
                (originals / target.name).unlink()
        finally:
            os.close(fd)


def _regular(path):
    if path.resolve() != path or not path.is_file() or not owned(path) or path.stat().st_nlink != 1:
        raise RunError("源文件或依赖位置不可用")
    return path


def _digest(path):
    return file_digest(_regular(path))


def _copy_papers(source, target, stage, config):
    """Copy just the receipts and content-addressed documents this run references."""
    folder = source / "pilot" / "papers"
    documents = {}
    raws = set()

    def receipt(key, digest):
        if not key:
            return
        if not re.fullmatch(r"[a-f0-9]{32}", key):
            raise RunError("原件凭据无效")
        path = _regular(folder / (key + ".origin"))
        body = path.read_bytes()
        info = json.loads(body)
        if info.get("digest") != digest:
            raise RunError("原件与正文不匹配")
        documents[path.name] = sha256(body).hexdigest()
        for part in (info, info.get("pdf") or {}):
            if part.get("id"):
                raws.add(part["id"])

    for name, key in (config.get("origins") or {}).items():
        if name != Path(name).name or name in ("", ".", ".."):
            raise RunError("原件文件名无效")
        path = stage / "input" / ".uploads" / name
        if name == "paper.tex" and not path.exists():
            path = stage / "input" / name
        receipt(key, _digest(path))
    for item in config.get("reference_files") or ():
        receipt(item.get("origin"), sha256(b"").hexdigest())
    refs = stage / "references.sqlite3"
    if refs.exists():
        with closing(sqlite3.connect(refs)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='files'").fetchone():
                for raw, digest, text in db.execute("SELECT raw,digest,content FROM files"):
                    if sha256(text.encode()).hexdigest() != digest:
                        raise RunError("资料正文校验未通过")
                    if raw and raw != digest:
                        raws.add(raw)
    for raw in raws:
        if not re.fullmatch(r"[a-f0-9]{64}", raw):
            raise RunError("原件标识无效")
        documents[raw] = raw
    if not documents:
        return
    dest = papers._storage(target)
    for name, digest in documents.items():
        shutil.copyfile(_regular(folder / name), dest / name)
        (dest / name).chmod(0o600)
        if _digest(dest / name) != digest:
            raise RunError("资料原件校验未通过")


# Trusted archives are ordinary ZIP files, minus build caches, version-control
# metadata and sessions. Only files attested locally may become runnable projects.
PACKAGE_LIMIT = 2 * 1024**3
_MAX_EXPANDED = 8 * 1024**3
_TOO_BIG = "项目包超过 2 GiB 或展开后超过 8 GiB，请精简分享内容"
_UNTRUSTED = "无法确认项目包来源，请使用可信来源另行提供的完整 SHA-256 摘要"
_MAX_FILES = 32768
_PRIVATE_NAMES = {".env", ".ssh", ".codex", ".netrc", "credentials.json", "auth.json", "sessions"}


def _entry(name, run_id):
    """Allow only portable proof inputs, journal data and content-addressed originals."""
    from tenon.portable import relative_path

    path = Path(name)
    if (
        not relative_path(path)
        or not relative_path(PureWindowsPath(name))
        or ".." in path.parts
        or path.as_posix() != name
        or "\\" in name
        or any(
            part.casefold() in _PRIVATE_NAMES or part.casefold() in (".git", ".lake") for part in path.parts
        )
    ):
        return False
    if re.fullmatch(r"pilot/papers/(?:[a-f0-9]{64}|[a-f0-9]{32}\.origin)", name):
        return True
    if not name.startswith("runs/" + run_id + "/"):
        return False
    relative = "/".join(path.parts[2:])
    if relative in (*_RESULTS, _CHAT, "runtime.sqlite3", "references.sqlite3"):
        return True
    if relative.startswith("revisions/"):
        return bool(
            re.fullmatch(
                r"revisions/v[1-9][0-9]*(?:-[a-f0-9]{64})?/(?:(?:history|scope|delivery)\.json|(?:review|delivery)\.md)",
                relative,
            )
        )
    return relative.startswith(("project/", "input/")) and (
        path.name == "lean-toolchain"
        or path.suffix in (".json", ".jsonl", ".lean", ".tex", ".toml", ".md", ".txt")
        or path.parent.name == "snapshots"
        and bool(re.fullmatch("[a-f0-9]{64}", path.name))
    )


def _receipt(stream):
    # A local digest is authority, never the manifest supplied by an uploaded ZIP.
    if not hasattr(stream, "seek") or stream.seek(0, 2) > PACKAGE_LIMIT:
        raise RunError(_TOO_BIG)
    stream.seek(0)
    digest = sha256()
    for chunk in iter(lambda: stream.read(1024 * 1024), b""):
        digest.update(chunk)
    stream.seek(0)
    return default_home().expanduser().resolve() / "project-receipts" / digest.hexdigest()


def _messages(home, folder, stage):
    with closing(sqlite3.connect((stage / "runtime.sqlite3").as_uri() + "?mode=ro", uri=True)) as db:
        db.execute("PRAGMA trusted_schema=OFF")
        if (
            not (folder / _CHAT).exists()
            and db.execute("SELECT 1 FROM sqlite_master WHERE name='messages'").fetchone()
        ):
            for date, text, reply in db.execute("SELECT time,text,reply FROM messages ORDER BY id"):
                if text:
                    yield date, "user", text
                if reply:
                    yield date, "assistant", reply
    path = home / "pilot/history.sqlite3"
    if check_database(path, "对话记录不可用", create=False):
        _regular(path)
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            yield from db.execute(
                "SELECT m.time,m.role,m.text FROM messages m JOIN threads t ON m.thread=t.id WHERE t.run=? AND NOT coalesce(t.legacy,0) AND m.text!='' ORDER BY t.id,m.id",
                (folder.name,),
            )


def _chat(home, folder, stage, target):
    # A detached plain-text transcript, never an executable thread or login.
    with target.open("xb") as out:
        if (folder / _CHAT).exists():
            with _regular(folder / _CHAT).open("rb") as old:
                shutil.copyfileobj(old, out, 1024 * 1024)
        for date, role, text in _messages(home, folder, stage):
            out.write(f"[{date}] {role}\n{text}\n\n".encode())
    if not target.stat().st_size:
        target.unlink()


def _parts(parts):
    if (
        not isinstance(parts, list)
        or not parts
        or any(k not in _CONTENT for k in parts)
        or len(parts) != len(set(parts))
    ):
        raise RunError("请选择要分享的内容")
    return parts


def _lean(folder):
    from .checkpoints import _files

    project = folder / "project"
    if project.is_dir() and not project.is_symlink():
        for f in _files(project):
            if f.suffix == ".lean" and _entry(
                f"runs/{folder.name}/project/{f.relative_to(project).as_posix()}", folder.name
            ):
                yield f


def _references(folder):
    path = folder / "references.sqlite3"
    if check_database(path, "资料库不可用", create=False):
        with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
            db.execute("PRAGMA trusted_schema=OFF")
            if db.execute("SELECT 1 FROM sqlite_master WHERE name='files'").fetchone():
                for item in db.execute("SELECT name,fmt,raw,digest,content FROM files ORDER BY name,digest"):
                    if item[4] or (item[1] == "pdf" and item[2] != item[3]):
                        yield item


def _documents(home, folder, stage, config):
    from .references import _origin

    seen = set()
    for item in _references(stage):
        seen.update((item[2], item[3]))
        yield item
    # Projects created before the reference shelf may have only local uploads.
    files = config.get("files") or []
    uploads = [(name, folder / "input/.uploads" / name) for name in files]
    if not files and config.get("input") == "paper":
        uploads.append(("paper.tex", folder / "input/paper.tex"))
    for name, path in uploads:
        if name != Path(name).name or not path.is_relative_to(folder / "input") or ".." in path.parts:
            raise RunError("原件文件名无效")
        if not path.exists():
            continue
        text = _regular(path).read_bytes().decode("utf-8")
        digest = sha256(text.encode()).hexdigest()
        if digest in seen:
            continue
        info = _origin(home, (config.get("origins") or {}).get(name), text)
        fmt = info.get("format") or ("tex" if name.lower().endswith(".tex") else "txt")
        if text or info.get("id"):
            yield name, fmt, info.get("id"), digest, text
    for item in config.get("reference_files") or ():
        info = _origin(home, item.get("origin"), "")
        if info.get("id") and info["id"] not in seen:
            yield item["name"], "pdf", info["id"], sha256(b"").hexdigest(), ""


def _results(folder):
    path = folder / "delivery.json"
    if path.is_file():
        report = json.loads(_regular(path).read_bytes())
        if report.get("items"):
            return report


def available(home, run_id):
    if os.environ.get("TENON_TOKEN_FILE"):
        raise RunError("仅本机项目所有者可操作")
    home = home_path(home)
    folder, row, config = commission._owner(home, run_id)
    if row["state"] in LIVE + UNPREPARED:
        raise RunError("请先暂停项目或等待准备完成")
    with closing(sqlite3.connect((folder / "runtime.sqlite3").as_uri() + "?mode=ro", uri=True)) as db:
        log = db.execute("SELECT 1 FROM events LIMIT 1").fetchone()
    sections = dict(
        request=config.get("request"),
        lean=next(_lean(folder), None),
        results=_results(folder),
        references=next(_documents(home, folder, folder, config), None),
        chat=(folder / _CHAT).is_file() or next(_messages(home, folder, folder), None),
        log=log,
    )
    return [key for key, value in sections.items() if value]


def _share(home, folder, stage, config, tree, parts):
    # Build a positive selection in a separate tree. Never include a journal,
    # session, tool payload, or even a run identifier in the share manifest.
    if "request" in parts and config.get("request"):
        (tree / "request.txt").write_text(config["request"], encoding="utf-8")
    if "lean" in parts:
        for path in _lean(folder):
            dest = tree / "lean" / path.relative_to(folder / "project")
            private_dir(dest.parent, parents=True)
            shutil.copyfile(_regular(path), dest)
    if "results" in parts and (report := _results(folder)):
        data = {
            k: report[k] for k in ("state", "validation", "counts", "accepted", "all_proved") if k in report
        }
        data["items"] = [
            {k: r[k] for k in ("goal", "short_name", "statement", "status", "header") if k in r}
            for r in report.get("items", ())
        ]
        (tree / "results.json").write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    if "references" in parts:
        for n, (name, fmt, raw, digest, text) in enumerate(_documents(home, folder, stage, config), 1):
            stem = re.sub(r"[^\w -]", "_", Path(name).stem)[:54] or "document"
            base = tree / "references" / f"{n:03d}-{stem}"
            private_dir(base.parent, parents=True)
            if sha256(text.encode()).hexdigest() != digest:
                raise RunError("资料正文校验未通过")
            if text:
                base.with_suffix(".tex" if fmt == "tex" else ".txt").write_text(text, encoding="utf-8")
            if raw and raw != digest and fmt == "pdf":
                if not re.fullmatch("[a-f0-9]{64}", raw):
                    raise RunError("原件标识无效")
                target = base.with_suffix(".pdf")
                shutil.copyfile(_regular(home / "pilot/papers" / raw), target)
                if _digest(target) != raw:
                    raise RunError("资料原件校验未通过")
    if "chat" in parts:
        _chat(home, folder, stage, tree / "chat.txt")
    if "log" in parts:
        with (
            closing(sqlite3.connect(stage / "runtime.sqlite3")) as db,
            (tree / "log.jsonl").open("w", encoding="utf-8") as file,
        ):
            db.execute("PRAGMA trusted_schema=OFF")
            for date, kind, agent in db.execute("SELECT time,kind,agent FROM events ORDER BY id"):
                file.write(encode(dict(time=date, kind=kind, agent=agent)) + "\n")
    if {p.stem for p in tree.iterdir() if p.is_dir() or p.stat().st_size} != set(parts):
        raise RunError("所选内容不可用，请重新选择")


def _shared_entry(name, parts):
    path = Path(name)
    if not name.startswith("share/") or path.as_posix() != name or len(path.parts) < 2 or ".." in path.parts:
        return False
    key = Path(path.parts[1]).stem
    if key not in parts:
        return False
    if key == "lean":
        return (
            name.startswith("share/lean/")
            and path.suffix == ".lean"
            and _entry("runs/x/project/" + name.removeprefix("share/lean/"), "x")
        )
    if key == "references":
        return bool(re.fullmatch(r"share/references/\d+-[\w -]+\.(?:txt|tex|pdf)", name))
    return name in ("share/request.txt", "share/chat.txt", "share/log.jsonl", "share/results.json")


class _ArchiveReader:
    """Cap the central directory read that ZipFile performs before listing entries."""

    def __init__(self, stream):
        self.stream = stream
        self.seek = stream.seek
        self.tell = stream.tell
        self.seekable = stream.seekable

    def read(self, size=-1):
        if size < 0:
            position = self.tell()
            size = self.seek(0, 2) - position
            self.seek(position)
        if size > 32 * 1024**2:
            raise RunError(_UNTRUSTED)
        return self.stream.read(size)


def _versions(archive, items):
    """Disambiguate repeated public originals without consulting private shelf data."""
    from .documents import _TEXT_LIMIT
    from .references import _page_lines

    docs = {i.filename.removeprefix("share/"): i for i in items if i.filename.startswith("share/references/")}
    names = {
        key: re.sub(r"_pdf\.pdf$", ".pdf", key.partition("-")[2]).casefold()
        for key in docs
        if not (key.endswith(".txt") and key[:-4] + ".pdf" in docs)
    }
    counts = Counter(names.values())
    sizes = Counter((name, docs[key].file_size) for key, name in names.items())
    versions = {}
    for key, name in names.items():
        if counts[name] < 2:
            continue
        item = docs[key]
        info = versions[key] = {"bytes": item.file_size}
        if sizes[name, item.file_size] > 1:
            # Display only. Authentication uses the full package digest.
            info["tag"] = f"{item.CRC:08x}"
        if key.endswith(".pdf") and (text := docs.get(key[:-4] + ".txt")) and text.file_size <= _TEXT_LIMIT:
            content = archive.read(text).decode("utf-8", errors="replace")
            pages = content.count("【PDF 第 ")
            if 0 < pages <= 9999 and _page_lines(content.splitlines(), pages):
                info["pages"] = pages
    return versions


def _manifest(archive, readonly):
    from tenon.plan import unique_keys

    if len(archive.filelist) > _MAX_FILES or "tenon.json" not in archive.namelist():
        raise RunError(_UNTRUSTED)
    names = set()
    total = 0
    for item in archive.filelist:
        total += item.file_size
        mode = item.external_attr >> 16
        if (
            total > _MAX_EXPANDED
            or item.filename != item.orig_filename
            or item.filename.casefold() in names
            or item.flag_bits & 1
            or stat.S_IFMT(mode) not in (0, stat.S_IFREG)
            or mode & 0o111
            or item.compress_type not in (ZIP_DEFLATED, 0)
        ):
            raise RunError(_UNTRUSTED)
        names.add(item.filename.casefold())
    if archive.getinfo("tenon.json").file_size > 512:
        raise RunError(_UNTRUSTED)
    meta = json.loads(archive.read("tenon.json"), object_pairs_hook=unique_keys)
    if not isinstance(meta, dict) or type(meta.get("version")) is not int:
        raise RunError(_UNTRUSTED)
    items = [item for item in archive.filelist if item.filename != "tenon.json"]
    if meta.get("version") == 2 and set(meta) == {"parts", "version"}:
        parts = _parts(meta["parts"])
        sections = {
            Path(Path(item.filename).parts[1]).stem
            for item in items
            if item.file_size and _shared_entry(item.filename, parts)
        }
        if (
            any(not _shared_entry(item.filename, parts) for item in items)
            or sections != set(parts)
            or archive.testzip() is not None
        ):
            raise RunError(_UNTRUSTED)
        # Return only the validated public directory, never ZIP metadata or project paths.
        result = dict(
            shared=parts,
            files=len(items),
            bytes=sum(i.file_size for i in items),
            entries=sorted(i.filename.removeprefix("share/") for i in items),
        )
        if versions := _versions(archive, items):
            result["versions"] = versions
        return result
    run_id = meta.get("id")
    if (
        readonly
        or not isinstance(run_id, str)
        or not RUN_ID.fullmatch(run_id)
        or meta != {"version": 1, "id": run_id}
        or any(not _entry(item.filename, run_id) for item in items)
    ):
        raise RunError(_UNTRUSTED)
    prefix = f"runs/{run_id}/"
    if not any(i.filename == prefix + "runtime.sqlite3" for i in items) or not any(
        i.filename.startswith(prefix + "project/") for i in items
    ):
        raise RunError("项目包缺少运行记录或工程")
    return meta


_TITLE_PREFIX = b"tenon-title="


def _title(value):
    return value if isinstance(value, str) and 0 < len(value) <= 80 and value.isprintable() else ""


def _legacy_title(archive, root, run_id):
    # Older backups only have a title in their journal. Bound the work of a
    # preview and leave large legacy packages importable by file name.
    entry = archive.getinfo(f"runs/{run_id}/runtime.sqlite3")
    if entry.file_size > 64 * 1024 * 1024:
        return ""
    path = root / "preview.sqlite3"
    with archive.open(entry) as src, path.open("xb") as dst:
        shutil.copyfileobj(src, dst, 1024 * 1024)
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro&immutable=1", uri=True)) as db:
        db.execute("PRAGMA trusted_schema=OFF")
        schema = db.execute("SELECT sql FROM sqlite_master WHERE name='run' AND type='table'").fetchone()
        if not schema or not schema[0].upper().startswith("CREATE TABLE "):
            raise RunError(_UNTRUSTED)
        db.set_progress_handler(lambda: 1, 100000)
        rows = db.execute("SELECT id, substr(config,1,1048577) FROM run LIMIT 2").fetchall()
        if len(rows) != 1 or rows[0][0] != run_id:
            raise RunError(_UNTRUSTED)
        if len(rows[0][1]) > 1048576:
            return ""
        config = json.loads(rows[0][1])
        if not isinstance(config, dict):
            raise RunError(_UNTRUSTED)
        return _title(config.get("title"))


def package(home, run_id, *, parts=None, out=None):
    """Stream to a seekable output and return its digest. Small legacy callers can ask for bytes."""
    if out is None:
        with TemporaryFile() as stream:
            package(home, run_id, parts=parts, out=stream)
            if stream.seek(0, 2) > 128 * 1024**2:
                raise RunError("大型项目请使用文件流导出")
            stream.seek(0)
            return stream.read()
    out.seek(0)
    out.truncate()
    if parts is not None:
        _parts(parts)
    from .checkpoints import _files

    if os.environ.get("TENON_TOKEN_FILE"):
        raise RunError("仅本机项目所有者可操作")
    home = home_path(home)
    folder, row, _ = commission._owner(home, run_id)
    if row["state"] in LIVE + UNPREPARED:
        raise RunError("请先暂停项目或等待准备完成")
    source = Transfer(home, folder, _stamp(folder), None)
    with source.lock(), private_stage(home, ".export-") as root:
        stage = root / "runs" / run_id
        private_dir(stage, parents=True)
        source.snapshot(stage)
        config = _check_journal(stage)
        if parts is not None:
            bundle = root / "share"
            private_dir(bundle)
            _share(home, folder, stage, config, bundle, parts)
            meta = dict(version=2, parts=parts)
        else:
            bundle = root
            meta = dict(version=1, id=run_id)
            _chat(home, folder, stage, stage / _CHAT)
            for name in ("input", "project"):
                tree = folder / name
                if tree.is_symlink():
                    raise RunError("工程目录包含外部链接")
                if tree.is_dir():
                    for src in _files(tree):
                        if src.name in (".proof.lock", ".DS_Store", "Thumbs.db"):
                            continue
                        dst = stage / src.relative_to(folder)
                        if not _entry(dst.relative_to(root).as_posix(), run_id):
                            raise RunError("项目包含不支持的文件，请检查工程目录")
                        private_dir(dst.parent, parents=True)
                        shutil.copyfile(_regular(src), dst)
                        if file_digest(dst) != file_digest(src):
                            raise RunError(_CHANGED)
            source.revisions(stage, config)
            for name in _RESULTS:
                if (folder / name).exists():
                    shutil.copyfile(_regular(folder / name), stage / name)
            _copy_papers(home, root, stage, config)
            with closing(sqlite3.connect(stage / "runtime.sqlite3")) as db:
                db.row_factory = sqlite3.Row
                db.execute("PRAGMA trusted_schema=OFF")
                tables = {r[0] for r in db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
                source.rebind(None, config, db, tables)
                db.execute("UPDATE run SET config=?,pid=NULL,source='input'", (encode(config),))
                db.execute("UPDATE agents SET status='idle',task=NULL,thread_id=NULL")
                for name in ("prover_threads", "role_actors", "role_grants"):
                    if name in tables:
                        db.execute("DELETE FROM " + name)
                db.commit()
                db.execute("VACUUM")
        source.guard()
        total = 0
        with ZipFile(out, "w", ZIP_DEFLATED, compresslevel=1) as archive:
            archive.writestr("tenon.json", encode(meta))
            # Keep the strict v1 manifest readable by older clients. Never add
            # private project metadata to a selection, even for a full share.
            if parts is None and (title := _title(config.get("title"))):
                archive.getinfo("tenon.json").comment = _TITLE_PREFIX + title.encode()
            for path in _files(bundle):
                total += path.stat().st_size
                if total > _MAX_EXPANDED or out.tell() > PACKAGE_LIMIT:
                    raise RunError(_TOO_BIG)
                name = path.relative_to(root).as_posix()
                if (
                    not (_entry(name, run_id) if parts is None else _shared_entry(name, parts))
                    or len(archive.filelist) >= _MAX_FILES
                ):
                    raise RunError("项目包含不支持的文件，请检查工程目录")
                archive.write(path, name)
        receipt = _receipt(out)
        private_dir(receipt.parent, parents=True)
        if receipt.parent.resolve() != receipt.parent or not private(receipt.parent):
            raise RunError("无法保存本机项目包记录")
        write_private(receipt, run_id.encode())
        return receipt.name


def unpack(
    home, data, *, expected="", collection="", title=None, progress=None, readonly=False, inspect_only=False
):
    """Authenticate before any ZIP, SQLite or project parsing. Never start Lean."""
    from .roles import Roles
    from .state import Journal

    home = home_path(home)
    if os.environ.get("TENON_TOKEN_FILE"):
        raise RunError("仅本机项目所有者可操作")
    if collection:
        collections.group(home, collection)
    if isinstance(data, bytes):
        data = BytesIO(data)
    receipt = _receipt(data)
    if expected:
        if not isinstance(expected, str) or expected.lower() != receipt.name:
            raise RunError("项目包与所提供的 SHA-256 摘要不符")
    elif (
        not receipt.is_file()
        or receipt.resolve() != receipt
        or not private(receipt.parent)
        or not private(receipt)
        or receipt.stat().st_nlink != 1
    ):
        raise RunError(_UNTRUSTED)
    private_dir(home, parents=True)
    with private_stage(home, ".import-") as root:
        try:
            with ZipFile(_ArchiveReader(data)) as archive:
                meta = _manifest(archive, readonly and not inspect_only)
                if "shared" in meta:
                    return meta
                run_id = meta["id"]
                comment = archive.getinfo("tenon.json").comment
                hint = ""
                if comment.startswith(_TITLE_PREFIX):
                    hint = _title(comment[len(_TITLE_PREFIX) :].decode())
                if inspect_only:
                    name = hint or _legacy_title(archive, root, run_id)
                    return {"confirm": True, **({"source_title": name} if name else {})}
                for item in archive.filelist:
                    if item.filename == "tenon.json":
                        continue
                    rel = Path(item.filename)
                    dest = root / rel
                    private_dir(dest.parent, parents=True)
                    with archive.open(item) as src, dest.open("xb") as out:
                        shutil.copyfileobj(src, out, 1024 * 1024)
        except (
            BadZipFile,
            ValueError,
            KeyError,
            TypeError,
            FileExistsError,
            sqlite3.DatabaseError,
            RecursionError,
        ):
            raise RunError(_UNTRUSTED) from None
        folder = root / "runs" / run_id
        if not (folder / "runtime.sqlite3").is_file() or not (folder / "project").is_dir():
            raise RunError("项目包缺少运行记录或工程")
        for db_path in folder.glob("*.sqlite3"):
            with closing(sqlite3.connect(db_path)) as db:
                db.execute("PRAGMA trusted_schema=OFF")
                if db.execute(
                    "SELECT 1 FROM sqlite_master WHERE type NOT IN ('table','index') OR upper(sql) LIKE '%VIRTUAL TABLE%'"
                ).fetchone():
                    raise RunError(_UNTRUSTED)
                if db_path.name == "runtime.sqlite3":
                    if db.execute("SELECT id FROM run").fetchall() != [(run_id,)]:
                        raise RunError(_UNTRUSTED)
                    if hint:
                        config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
                        if not isinstance(config, dict) or hint != config.get("title"):
                            raise RunError("备份名称与项目记录不一致，请重新导出")
                    for table in ("role_grants", "role_actors", "prover_threads", "budget_threads"):
                        if (
                            db.execute("SELECT 1 FROM sqlite_master WHERE name=?", (table,)).fetchone()
                            and db.execute("SELECT 1 FROM " + table).fetchone()
                        ):
                            raise RunError(_UNTRUSTED)
        Roles(Journal(folder, home=root))
        transfer = Transfer(root, folder, _stamp(folder), progress, collection, packaged=True)
        result = commission.duplicate(home, run_id, title=title, _transfer=transfer)
        if (folder / _CHAT).is_file():
            result["transcript"] = True
        return result
