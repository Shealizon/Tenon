"""Run checkpoints. The caller owns the run lock at a quiescent boundary.

Each manifest owns its objects. Equal objects in neighbouring checkpoints
share storage, but live runs never share a writable file with a checkpoint.
"""

from contextlib import closing, contextmanager
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import tempfile

from tenon.portable import file_lock, open_local, relative_path
from tenon.plan import unique_keys
from tenon.store import digest, file_digest
from .proof import META, PENDING, ProofError, ProofProject, inside, _proof_lock
from .report import save_review, usage_segments
from .roles import Roles, builtin_prover
from .state import Journal, RUN_ID, RunError, encode, now, record


_KEY = re.compile(r"[0-9a-f]{64}")
_KEEP_AUTO = 3
_DB = "runtime.sqlite3"
_CACHES = {".lake", ".git"}
_ARCHIVE = re.compile(r"revisions/v[1-9][0-9]*(?:-[a-f0-9]{64})?/(?:history|delivery|scope)\.json")


def _repository(home, run_id):
    if not isinstance(run_id, str) or not RUN_ID.fullmatch(run_id):
        raise RunError("无效的来源运行 ID")
    return inside(Path(home).resolve(), Path("checkpoints") / run_id)


@contextmanager
def _locked(folder):
    # The source may have disappeared. Restoration only needs the checkpoint
    # lock so retention cannot remove files while they are being copied.
    with inside(folder, ".lock").open("a") as handle:
        file_lock(handle)
        yield


def _hash(path):
    if path.is_symlink() or not path.is_file():
        raise RunError(f"检查点文件缺失或类型不符 {path.name}")
    return file_digest(path)


def _manifest(folder):
    file = inside(folder, "manifest.json")
    raw = file.read_bytes() if file.is_file() else b""
    if not raw or digest(raw) != folder.name:
        raise RunError(f"检查点清单缺失或校验失败 {folder.name}")
    data = json.loads(raw, object_pairs_hook=unique_keys)
    if (
        not isinstance(data, dict)
        or data.get("version") != 1
        or data.get("id") != folder.parent.name
        or not isinstance(data.get("entries"), dict)
        or not isinstance(data.get("created"), str)
        or type(data.get("automatic")) is not bool
        or not isinstance(data.get("origin"), str)
        or not isinstance(data.get("state"), str)
        or type(data.get("bytes")) is not int
        or _DB not in data["entries"]
        or "project/" + META not in data["entries"]
    ):
        raise RunError("检查点格式无效或来源不符")
    return data


def _summary(folder, data):
    return dict(
        id=data["id"],
        checkpoint=folder.name,
        created=data["created"],
        state=data["state"],
        automatic=data["automatic"],
        files=len(data["entries"]),
        bytes=data["bytes"],
    )


def _catalog(root):
    summaries = []
    for folder in root.iterdir():
        if _KEY.fullmatch(folder.name) and not folder.is_symlink() and folder.is_dir():
            try:
                summaries.append(_summary(folder, _manifest(folder)))
            except (RunError, ProofError, ValueError, OSError) as exc:
                # A broken checkpoint must not hide the other recovery points.
                summaries.append(dict(id=root.name, checkpoint=folder.name, created="", error=str(exc)))
    return sorted(summaries, key=lambda row: row["created"], reverse=True)


def list_checkpoints(home, run_id):
    root = _repository(home, run_id)
    if not root.exists():
        return []
    with _locked(root):
        return _catalog(root)


def _files(folder):
    # Preserve Lake sources, lock files, Tenon evidence and the original input.
    # Build trees, downloaded packages and git metadata are not run state.
    for file in sorted(folder.iterdir()):
        if file.is_symlink() or "\\" in file.name:
            raise RunError(f"无法备份符号链接或不受支持的路径 {file}")
        if file.is_dir():
            if file.name not in _CACHES:
                yield from _files(file)
        elif file.is_file():
            yield file
        else:
            raise RunError(f"无法备份非常规文件 {file}")


def _capture(journal, stage, previous, automatic):
    database = stage / _DB
    inside(journal.path, _DB)
    with journal.connect() as src, closing(sqlite3.connect(database)) as backup:
        src.backup(backup)
        if backup.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
            raise RunError("数据库备份校验失败")
        rows = backup.execute("SELECT id,state,config FROM run").fetchall()
        if len(rows) != 1 or rows[0][0] != journal.id:
            raise RunError("来源数据库与目录不一致")
    data = dict(
        version=1,
        id=journal.id,
        created=now(),
        automatic=automatic,
        state=rows[0][1],
        entries={},
        bytes=0,
        origin=str(journal.path),
    )

    def save(path, name):
        key = _hash(path)
        data["entries"][name] = key
        data["bytes"] += path.stat().st_size
        obj = stage / key
        if obj.exists():
            return
        if previous:
            old = previous / key
            if old.is_file() and not old.is_symlink() and _hash(old) == key:
                try:
                    os.link(old, obj)
                    return
                except OSError:
                    pass  # The filesystem might not support hard links.
        if path == database:
            database.rename(obj)
            return
        shutil.copyfile(path, obj)
        if _hash(obj) != key:
            raise RunError(f"生成检查点时文件已变化 {name}")

    save(database, _DB)
    database.unlink(missing_ok=True)
    for name in ("project", "input"):
        folder = inside(journal.path, name)
        if name == "input" and not folder.exists():
            continue
        for path in _files(folder):
            if path != journal.project / ".proof.lock":
                save(path, path.relative_to(journal.path).as_posix())
    # Follow only committed revisions. Old sessions and credentials are never portable.
    for entry in json.loads(rows[0][2]).get("revisions", []):
        for kind in ("history", "scope", "delivery"):
            name = f"revisions/v{entry['version']}{entry.get('archive', '')}/{kind}.json"
            if not _ARCHIVE.fullmatch(name):
                raise RunError("历史委托路径无效")
            path = inside(journal.path, name)
            if path.exists():
                save(path, name)
    return data


def checkpoint(journal, *, automatic=False):
    """Publish only after the complete backup and manifest have been written."""
    root = _repository(journal.home, journal.id)
    root.mkdir(parents=True, exist_ok=True, mode=0o700)
    project = inside(journal.path, "project")
    with _locked(root), _proof_lock(project), tempfile.TemporaryDirectory(dir=root) as tmp:
        p = ProofProject.open(project, recover=False)
        for path in [p.plan, *(p._workspace(w) for w in p.workspaces)]:
            if not path.exists() or _CACHES.intersection(path.relative_to(project).parts):
                raise RunError(f"核心工程路径缺失或位于缓存中 {path}")
        earlier = [row for row in _catalog(root) if "error" not in row]
        stage = Path(tmp) / "snapshot"
        stage.mkdir(mode=0o700)
        previous = root / earlier[0]["checkpoint"] if earlier else None
        data = _capture(journal, stage, previous, automatic)
        raw = encode(data).encode()
        (stage / "manifest.json").write_bytes(raw)
        dest = root / digest(raw)
        if dest.is_symlink():
            raise RunError("检查点目录不能是符号链接")
        if not dest.exists():
            stage.rename(dest)
        elif _manifest(dest) != data:
            raise RunError("检查点目录冲突")
        if automatic:
            older = [r for r in earlier if r["automatic"] and r["checkpoint"] != dest.name]
            for row in older[_KEEP_AUTO - 1 :]:
                shutil.rmtree(root / row["checkpoint"])
        return _summary(dest, data)


def _create_database(path, _flags):
    # Windows SSH can otherwise assign a group owner, which Roles must reject.
    return open_local(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)


def _extract(folder, data, journal):
    size = 0
    for name, key in data["entries"].items():
        path = Path(name)
        if (
            not isinstance(key, str)
            or not _KEY.fullmatch(key)
            or "\\" in name
            or "\0" in name
            or not relative_path(path)
            or path.as_posix() != name
            or ".." in path.parts
            or name != _DB
            and not _ARCHIVE.fullmatch(name)
            and (len(path.parts) < 2 or path.parts[0] not in ("input", "project"))
        ):
            raise RunError("检查点包含无效路径或内容标识")
        target = inside(journal.path, path)
        obj = inside(folder, key)
        if not obj.is_file():
            raise RunError(f"检查点缺少文件 {name}")
        target.parent.mkdir(parents=True, exist_ok=True)
        opener = _create_database if name == _DB else None
        with obj.open("rb") as source, open(target, "xb", opener=opener) as output:
            shutil.copyfileobj(source, output)
        if _hash(target) != key:
            raise RunError(f"检查点文件校验失败 {name}")
        size += target.stat().st_size
    if size != data["bytes"]:
        raise RunError("检查点文件总大小不符")
    if (journal.project / PENDING).exists():
        raise RunError("检查点仍含未完成的工程事务")
    # A new continuation workspace can have empty logs and no blobs yet.
    project = ProofProject.open(journal.project, recover=False)
    for name in project.workspaces:
        state = project._workspace(name) / ".tenon"
        if state.is_dir():
            (state / "snapshots").mkdir(exist_ok=True)


def _rebind(db, dest, data, checkpoint_id):
    """Retain historical evidence and charges, discard all live identities."""
    from .budget import reset

    old = data["id"]
    message = f"从 {old} 的检查点恢复，等待继续"
    with db.connect(write=True) as conn:
        row = conn.execute("SELECT id,source,config,state FROM run").fetchone()
        if not row or row["id"] != old or row["state"] != data["state"]:
            raise RunError("检查点数据库与来源不一致")
        config = json.loads(row["config"])
        history = [
            json.loads(r[0])["source_run"]
            for r in conn.execute("SELECT data FROM events WHERE kind='restored' ORDER BY id")
        ]
        if (
            history != config.get("restored_ancestors", [])
            or any(not RUN_ID.fullmatch(key) for key in history)
            or old in history
        ):
            raise RunError("检查点来源与运行历史不符")
        config["usage_prefix"] = usage_segments(conn, old, config)[1]
        config.update(restored_from=old, restored_ancestors=history + [old])
        # Preserve the old commission's CLI policy before dropping its submission identity.
        if config.get("request_id") and config.get("request_hash"):
            config.setdefault("codex_auto", True)
        # A restored copy can never satisfy a retry of the original upload.
        config.pop("request_id", None)
        config.pop("request_hash", None)
        reset(config)
        source = Path(row["source"])
        origin = Path(data["origin"])
        if source.is_relative_to(origin):
            source = dest / source.relative_to(origin)
        if config.get("environment"):
            project = ProofProject.open(db.project, recover=False)
            if project.environment:
                config["environment"] = str(
                    dest / "project" / Path(config["plan"]).parent / project.environment
                )
        conn.execute(
            """UPDATE run SET id=?, source=?, config=?, state='paused', request='pause',
                        pid=NULL, created=?, updated=?, detail=?""",
            (db.id, str(source), encode(config), now(), now(), message),
        )
        db._reset_threads(conn)
        conn.execute("UPDATE agents SET status='idle', task=NULL")
        tables = {t[0] for t in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        for table in ("role_actors", "role_grants"):
            if table in tables:
                conn.execute("DELETE FROM " + table)
        record(conn, "restored", source_run=old, checkpoint=checkpoint_id)
    Roles(db)  # Only the local owner has authority in this copy.
    for job in db.pending() + db.conditions():
        if not builtin_prover(job["agent"], job["goal"], config):
            db.job(job, "released", "恢复副本未继承外部授权，需重新指派")
    db.state("paused", message)


def restore(home, run_id, checkpoint_id=None):
    """Restore to a fresh run, even if the original database no longer exists."""
    from .recovery import inspect_run

    home = Path(home).resolve()
    root = _repository(home, run_id)
    if not root.is_dir():
        raise RunError("找不到本轮检查点")
    runs = inside(home, "runs")
    runs.mkdir(exist_ok=True, mode=0o700)
    with _locked(root), tempfile.TemporaryDirectory(dir=runs) as tmp:
        if checkpoint_id is None:
            available = [s for s in _catalog(root) if "error" not in s]
            if not available:
                raise RunError("没有清单可用的检查点")
            checkpoint_id = available[0]["checkpoint"]
        if not isinstance(checkpoint_id, str) or not _KEY.fullmatch(checkpoint_id):
            raise RunError("无效的检查点 ID")
        folder = inside(root, checkpoint_id)
        data = _manifest(folder)
        db = Journal.new(Path(tmp))
        dest = runs / db.id
        _extract(folder, data, db)
        _rebind(db, dest, data, checkpoint_id)
        # Older checkpoints may carry verified workspace bindings without the
        # declaration events that originally published them. Rebuild only
        # those verified bindings before the read-only health check.
        from .recovery import restore_declaration_events

        restore_declaration_events(db)
        health = inspect_run(db)
        if not health["ok"]:
            raise RunError("检查点未通过恢复检查 " + "、".join(i["message"] for i in health["issues"]))
        save_review(db, project_path=dest / "project")
        if dest.exists() or dest.is_symlink():
            raise RunError("恢复目录已存在")
        db.path.rename(dest)
    return dict(id=db.id, state="paused", checkpoint=checkpoint_id, source_run=run_id)
