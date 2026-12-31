"""One run, one SQLite journal and one advisory lock.

The owner may be a detached supervisor or a local user command. The journal
records the conversation and work in flight. Proof status belongs to Tenon.
"""

from contextlib import ExitStack, contextmanager
from contextvars import ContextVar
from datetime import datetime, timezone
import hashlib
import json
import logging
import os
from pathlib import Path
import re
import secrets
import sqlite3
import stat
import threading
import time
from tenon.portable import lease_fd, open_local, owned, private_dir


_LOG = logging.getLogger(__name__)


LIVE = ("starting", "running", "pausing", "stopping")
FINISHED = ("completed", "stopped")
UNPREPARED = ("preparing", "setup_failed")
RUN_ID = re.compile(r"\d{8}-\d{6}-[a-f0-9]{10}")


PROVER_THREADS = """
CREATE TABLE prover_threads (
    task TEXT PRIMARY KEY, thread_id TEXT NOT NULL UNIQUE, legacy_slot TEXT
);
"""


def proof_slot(task):
    return "task-" + hashlib.sha256(task.encode()).hexdigest()


def proposes_modules(result):
    """A handoff can retain draft helpers, but the writer cannot publish an empty proof."""
    return bool(result.get("modules") and result.get("proof", "").strip())


SCHEMA = (
    """
CREATE TABLE run (
    id TEXT PRIMARY KEY, goal TEXT NOT NULL, source TEXT NOT NULL, config TEXT NOT NULL,
    state TEXT NOT NULL, request TEXT NOT NULL DEFAULT 'run', detail TEXT NOT NULL DEFAULT '',
    pid INTEGER, created TEXT NOT NULL, updated TEXT NOT NULL, progress TEXT NOT NULL DEFAULT '{}'
);
CREATE TABLE agents (
    name TEXT PRIMARY KEY, thread_id TEXT UNIQUE, status TEXT NOT NULL, task TEXT,
    turns INTEGER NOT NULL DEFAULT 0, updated TEXT NOT NULL
);
CREATE TABLE events (
    id INTEGER PRIMARY KEY, time TEXT NOT NULL, kind TEXT NOT NULL, agent TEXT,
    data TEXT NOT NULL
);
-- The delivery report looks up the latest turn of every participating agent.
CREATE INDEX events_agent_turn ON events(agent,id DESC) WHERE kind IN ('model_request','chat_request');
CREATE TABLE jobs (
    id INTEGER PRIMARY KEY, agent TEXT NOT NULL, goal TEXT NOT NULL, workspace TEXT NOT NULL,
    instruction TEXT NOT NULL, state TEXT NOT NULL, result TEXT, detail TEXT, updated TEXT NOT NULL,
    batch INTEGER, wait_for_job INTEGER, first_attempt INTEGER
);
CREATE INDEX jobs_goal ON jobs(goal);
CREATE INDEX jobs_pending ON jobs(id) WHERE state IN ('assigned','delivered','applying');
CREATE TABLE messages (
    id INTEGER PRIMARY KEY, time TEXT NOT NULL, text TEXT NOT NULL, reply TEXT
);
CREATE TABLE decisions (
    id INTEGER PRIMARY KEY, time TEXT NOT NULL, question TEXT NOT NULL,
    state TEXT NOT NULL DEFAULT 'pending', note TEXT
);
"""
    + PROVER_THREADS
)


class Halt(Exception):
    def __init__(self, state, detail):
        super().__init__(detail)
        self.state = state

    @classmethod
    def check(cls, request, *, boundary):
        if request == "stop":
            raise cls("stopped", "已按请求停止")
        if request == "pause" or (boundary and request == "drain"):
            raise cls("paused", "已保存本轮进度")


class RunError(RuntimeError):
    """An invalid request or a run needing operator attention."""


class BudgetExhausted(RunError):
    """A new turn cannot start. Already admitted turns may still finish."""


class JournalBusy(sqlite3.OperationalError):
    """A known busy timeout at an identified journal boundary."""

    def __init__(self, phase):
        self.phase = phase
        super().__init__("运行数据库正被占用。请稍后重试。")


def _write_boundary(db, *, begin):
    # Only repeat the boundary statement. Python's connection context rolls
    # back a failed implicit commit, so retry *inside* it, before __exit__.
    for attempt in range(2):
        try:
            if begin:
                db.execute("BEGIN IMMEDIATE")
            else:
                db.commit()
            return
        except sqlite3.OperationalError as exc:
            code = getattr(exc, "sqlite_errorcode", None)
            busy = (
                code == getattr(sqlite3, "SQLITE_BUSY", 5)
                if code is not None
                else str(exc) == "database is locked"
            )
            # A failed BEGIN must not own a transaction. A failed COMMIT must
            # still own it. Never repeat a write with an uncertain outcome.
            if not busy or db.in_transaction != (not begin):
                raise
            # Each statement already has SQLite's bounded busy wait.
            if attempt:
                _LOG.warning("journal timeout phase=%s", "begin" if begin else "commit")
                raise JournalBusy("begin" if begin else "commit") from exc
            time.sleep(0.05)


class JournalOpenError(sqlite3.OperationalError):
    """Transient I/O persisted before control reached the transaction body."""

    def __init__(self, phase, attempts, cause):
        self.phase = phase
        self.attempts = attempts
        self.sqlite_errorcode = getattr(cause, "sqlite_errorcode", None)
        self.sqlite_errorname = getattr(cause, "sqlite_errorname", None)
        detail = self.sqlite_errorname or str(cause)
        action = "连接运行数据库" if phase == "connect" else "启动运行数据库写事务"
        super().__init__(f"{action}失败，已尝试 {attempts} 次（{detail}）")


def transient_io(error):
    # Python 3.9 and 3.10 expose only the message. With richer diagnostics
    # use an allowlist: even IOERR can mean corrupt data or denied access.
    if isinstance(error, JournalOpenError):
        return True
    name = getattr(error, "sqlite_errorname", None)
    if name is not None:
        return name in (
            "SQLITE_IOERR",
            "SQLITE_IOERR_READ",
            "SQLITE_IOERR_WRITE",
            "SQLITE_IOERR_FSTAT",
            "SQLITE_IOERR_RDLOCK",
            "SQLITE_IOERR_LOCK",
            "SQLITE_IOERR_CHECKRESERVEDLOCK",
            "SQLITE_IOERR_SHMLOCK",
        )
    code = getattr(error, "sqlite_errorcode", None)
    return code == 10 if code is not None else str(error) == "disk I/O error"


JOURNAL_IO_DETAIL = "SQLite 读写磁盘失败。可重试，若再次失败请检查磁盘空间和权限。"


def journal_diagnostic(error):
    """A public, path-free description. Keep raw exceptions in supervisor.log."""
    if transient_io(error):
        return JOURNAL_IO_DETAIL
    if isinstance(error, JournalBusy) and error.phase == "has_messages":
        return "读取待办消息超时，运行数据库正被占用。请在占用解除后继续。"
    if isinstance(error, JournalBusy) or str(error) == "database is locked":
        return "运行数据库正被占用。请稍后重试。"
    if str(error) == "database or disk is full":
        return "运行数据库或磁盘已满。请释放空间后重试。"
    if str(error) == "attempt to write a readonly database":
        return "运行数据库不可写。请检查项目目录的写入权限。"
    return "运行数据库异常。请先检查本轮数据和 supervisor.log。"


def now():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds")


def encode(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def archive_handoff(db, version, task, revision, source, *, legacy=False):
    """Append inside the draft transaction. Only a verified legacy import can be idempotent."""
    if type(version) is not int or version < 1:
        raise RunError("草稿交接的委托版本无效")
    db.execute("""CREATE TABLE IF NOT EXISTS draft_handoff_history(
        commission_revision INTEGER NOT NULL, task TEXT NOT NULL, revision INTEGER NOT NULL,
        source TEXT NOT NULL, source_hash TEXT NOT NULL,
        PRIMARY KEY(commission_revision, task, revision))""")
    key = (version, task, revision)
    digest = hashlib.sha256(source.encode()).hexdigest()
    previous = db.execute(
        "SELECT source,source_hash FROM draft_handoff_history "
        "WHERE commission_revision=? AND task=? AND revision=?",
        key,
    ).fetchone()
    if previous:
        if legacy and tuple(previous) == (source, digest):
            return digest
        raise RunError("本委托的该版草稿已有交接记录，拒绝重复接手")
    db.execute(
        "INSERT INTO draft_handoff_history(commission_revision,task,revision,source,source_hash) "
        "VALUES(?,?,?,?,?)",
        (*key, source, digest),
    )
    return digest


def preserve_legacy_handoffs(db, version):
    """The old table spans commissions, but its audit events only span the current one."""
    if not db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='draft_handoffs'").fetchone():
        return
    # Leave all original rows intact for downgrade. Never guess the version of an older orphan.
    for (data,) in db.execute("SELECT data FROM events WHERE kind='draft_handoff'"):
        try:
            event = json.loads(data)
            if "commission_revision" in event:
                continue
            task, revision = event["task"], event["source_revision"]
            row = db.execute(
                "SELECT source FROM draft_handoffs WHERE task=? AND revision=?", (task, revision)
            ).fetchone()
            if not row or hashlib.sha256(row[0].encode()).hexdigest() != event["source_hash"]:
                raise RunError("旧稿交接来源与审计记录不符")
            old = json.loads(row[0])
            if (
                old["task"] != task
                or old["revision"] != revision
                or event["revision"] != revision + 1
                or old["author"] != event["source_author"]
                or old["base"] != event["source_base"]
            ):
                raise RunError("旧稿交接身份与审计记录不符")
        except (KeyError, TypeError, ValueError) as exc:
            raise RunError("无法核对旧稿交接记录") from exc
        archive_handoff(db, version, task, revision, row[0], legacy=True)


def check_database(path, error, *, create=True):
    """Check the database and any live SQLite sidecars before opening."""
    if create and not path.exists():
        try:
            os.close(open_local(path, os.O_CREAT | os.O_EXCL | os.O_RDWR))
        except FileExistsError:
            pass  # Validate the concurrent creator's file below.
    for suffix in ("", "-journal", "-wal", "-shm"):
        file = Path(str(path) + suffix)
        try:
            # SQLite creates rollback journals itself. An elevated Windows
            # session can give them a group owner. Wait briefly for removal
            # before opening the DB, never trust that owner or replay writes.
            delays = (0, 0.01, 0.04, 0.1) if os.name == "nt" and suffix == "-journal" else (0,)
            for delay in delays:
                if delay:
                    time.sleep(delay)
                info = file.lstat()
                if suffix and info.st_nlink == 0:
                    # A concurrent SQLite commit can unlink a sidecar during
                    # lstat on macOS. Validate any replacement from scratch.
                    info = file.lstat()
                if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                    raise RunError(error)
                if owned(file, info):
                    break
            else:
                raise RunError(error)
        except FileNotFoundError:
            if suffix:
                # A rollback journal can disappear at any commit.
                continue
            if create:
                raise RunError(error) from None
            return False
    return True


def default_home():
    return Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state") / "tenon"


def home_path(value=None):
    return Path(value or os.environ.get("TENON_HOME") or default_home()).expanduser().resolve()


def run_path(home, run_id):
    """Resolve only an explicitly registered directory, never follow a run symlink."""
    if not isinstance(run_id, str) or not RUN_ID.fullmatch(run_id):
        raise RunError("无效的运行 ID")
    directory = home / "runs" / run_id
    entry = directory.with_suffix(".location")
    if not entry.exists() and not entry.is_symlink():
        return directory
    try:
        if (
            entry.is_symlink()
            or entry.parent.is_symlink()
            or not entry.is_file()
            or directory.exists()
            or entry.stat().st_nlink != 1
            or not owned(entry)
            or entry.stat().st_size > 8192
        ):
            raise ValueError
        location = json.loads(entry.read_bytes())
        target = Path(location["parent"]) / run_id
        # A replaced or unmounted external volume must never redirect the Owner.
        meta = target.stat()
        if (
            target.resolve() != target
            or not target.is_dir()
            or not owned(target, meta)
            or [meta.st_dev, meta.st_ino] != location["identity"]
        ):
            raise ValueError
        return target
    except (KeyError, TypeError, OSError, ValueError, RuntimeError):
        raise RunError("项目保存位置已变更或不可用，请检查原目录") from None


def run_ids(home):
    folder = home / "runs"
    if not folder.is_dir() or folder.is_symlink():
        return []
    result = set()
    for p in folder.iterdir():
        key = p.name.removesuffix(".location")
        if RUN_ID.fullmatch(key) and not p.is_symlink():
            try:
                if (run_path(home, key) / "runtime.sqlite3").is_file():
                    result.add(key)
            except RunError:
                continue
    return sorted(result, reverse=True)


_attribution = ContextVar("tenon_event_attribution", default={})
_task_id = ContextVar("tenon_task_id", default=None)
_attempt = ContextVar("tenon_model_attempt", default=None)
_completed = ContextVar("tenon_model_completed", default=None)
_MODEL_EVENTS = frozenset({
    "model_request", "chat_request", "model_result", "turn_started", "token_usage",
    "model_retry", "request_rejected", "turn_interrupted", "turn_failed", "context_compacted",
})


@contextmanager
def model_attempt(run, agent, task, *, attempt=0, trigger=None):
    """A fresh opaque link per transport attempt. No prompt or result content."""
    scope = (run, agent, _task_id.get(), task)
    previous = _completed.get()
    attrs = dict(model_request_id=secrets.token_hex(12), attempt=attempt)
    if previous and previous[0] == scope and scope[2]:
        attrs["previous_request_id"] = previous[1]
    attrs["trigger"] = trigger or ("continued" if "previous_request_id" in attrs else "initial")
    # A broken transport that never records its result must not leave the
    # previous successful response available for a subsequent tool call.
    _completed.set(None)
    token = _attempt.set((scope, attrs))
    try:
        yield
    finally:
        _attempt.reset(token)


def model_receipt(run, agent):
    """Do not infer attribution from a nearby event or another task on the same thread."""
    last = _completed.get()
    if (last and last[2] and _task_id.get() and not _attempt.get()
            and last[0][:3] == (run, agent, _task_id.get())):
        return {"model_request_id": last[1]}
    return {}


@contextmanager
def task_scope(task_id):
    """Bind tools, model turns and verification to the same unit of work."""
    token = _task_id.set(task_id)
    previous = _completed.set(None)
    try:
        yield
    finally:
        _completed.reset(previous)
        _task_id.reset(token)


@contextmanager
def attributed(**identity):
    """Propagate the authenticated caller across synchronous journal writes."""
    previous = _attribution.set(identity)
    try:
        yield
    finally:
        _attribution.reset(previous)


def record(db, kind, agent=None, **data):
    data = {**_attribution.get(), **data}
    active = _attempt.get() if kind in _MODEL_EVENTS else None
    if (active and active[0][1:3] == (agent, _task_id.get())
            and data.get("run_id", active[0][0]) == active[0][0]):
        scope, attrs = active
        if kind in ("model_request", "chat_request"):
            data.update(attrs)
        else:
            data["model_request_id"] = attrs["model_request_id"]
        if kind == "model_result" and scope[2]:
            _completed.set((scope, attrs["model_request_id"], data.get("success") is True))
    if _task_id.get():
        data.setdefault("task_id", _task_id.get())
    if "role" not in data:
        if agent == "user" or kind in ("prepared", "start", "control", "threads_reset"):
            data.update(actor="local", actor_type="human", role="owner")
        elif agent in ("director", "manager", "owner") and kind in (
            "reply",
            "decision",
            "invalid_action",
            "split",
            "declare",
            "declare_bundle",
            "brief",
            "delivery_note",
        ):
            data.update(actor=agent, actor_type="llm", role=agent)
        else:
            data.update(actor="system:runtime", actor_type="system", role="runtime")
    db.execute("INSERT INTO events(time,kind,agent,data) VALUES(?,?,?,?)", (now(), kind, agent, encode(data)))


def set_mode(db, row, mode, *, channel):
    """Change only the scheduling objective inside an Owner write transaction."""
    from .scheduling import MODES, effective_mode

    if mode not in MODES:
        raise RunError("请选择有效的运行模式")
    if row["state"] in FINISHED:
        raise RunError("已结束的项目无法更改运行模式")
    if row["state"] in UNPREPARED:
        raise RunError("工程尚未准备就绪")
    config = json.loads(row["config"])
    previous, version = effective_mode(config.get("mode")), config.get("mode_version", 0)
    if mode != previous:
        version += 1
        config.update(mode=mode, mode_version=version)
        db.execute("UPDATE run SET config=?,updated=?", (encode(config), now()))
        record(db, "mode_changed", "user", channel=channel, previous=previous, mode=mode, version=version)
    return dict(mode=mode, version=version)


class InboxWindow:
    """One supervisor generation. Hold admissions, never a connection, during a read outage."""

    LIMIT = 30.0  # total, including the normal two-second poll
    IDENTITY = "id,created,pid,(SELECT max(id) FROM events WHERE kind='start')"

    def __init__(self, journal, control):
        with journal.connect() as db:
            self.identity = tuple(db.execute(f"SELECT {self.IDENTITY} FROM run").fetchone())
        if self.identity[0] != journal.id or self.identity[2] != os.getpid():
            raise RunError("运行归属已变化，不能继续调度")
        self.control = control
        self.condition = threading.Condition()
        self.readers = 0
        self.windows = self.wait_ms = 0
        self.deadline = None
        self.failure = None

    def _check(self):
        if self.control.signal.is_set() or self.control.cancel_workers.is_set():
            raise Halt("paused", "已保存本轮进度")
        if self.failure is not None:
            raise Halt(*self.failure)
        if self.deadline is not None and time.monotonic() >= self.deadline:
            raise JournalBusy("has_messages")

    def admit(self):
        # No DB or scheduler lock is needed by the reader that wakes us.
        with self.condition:
            if not self.readers and not self.failure:
                return
            while self.readers:
                self._check()
                self.condition.wait(0.1)
            self._check()

    @contextmanager
    def waiting(self, start, phase):
        with self.condition:
            self._check()
            if not self.readers:
                self.deadline = start + self.LIMIT
                _LOG.warning("journal waiting phase=%s limit_s=%s", phase, self.LIMIT)
            self.readers += 1
            deadline = self.deadline
        try:
            yield deadline
        except BaseException as exc:
            with self.condition:
                if isinstance(exc, Halt):
                    self.failure = (exc.state, str(exc))
                else:
                    self.failure = ("paused", journal_diagnostic(exc))
            raise
        finally:
            with self.condition:
                self.readers -= 1
                if not self.readers:
                    elapsed = round(1000 * (time.monotonic() - deadline + self.LIMIT))
                    self.windows += 1
                    self.wait_ms += elapsed
                    _LOG.warning("journal %s wait_ms=%d", "paused" if self.failure else "readable", elapsed)
                    self.deadline = None
                self.condition.notify_all()

    def pending(self, db):
        # One fresh snapshot, including the stop request. Never revive a previous owner.
        row = db.execute(
            f"SELECT {self.IDENTITY},state,request,"
            "EXISTS(SELECT 1 FROM messages WHERE reply IS NULL) FROM run"
        ).fetchone()
        if row is None or tuple(row[:4]) != self.identity:
            raise Halt("paused", "运行归属已变化，已停止派工")
        status, request, pending = row[4:]
        Halt.check(request, boundary=False)
        if (status, request) not in (("running", "run"), ("pausing", "drain")):
            raise Halt("paused", "运行状态已变化，已停止派工")
        with self.condition:
            self._check()
        self.control.until = 0
        return bool(pending)


class Journal:
    inbox_window = None

    def _admit_work(self):
        if self.inbox_window is not None:
            self.inbox_window.admit()

    def __init__(self, path, *, home=None):
        self.path = path
        self.home = home or path.parent.parent
        self.id = path.name
        self.project = path / "project"
        self.database = path / "runtime.sqlite3"
        self.background_cache = (
            None if os.environ.get("TENON_BACKGROUND_CACHE") == "0" else self.home / "cache" / "background"
        )

    @classmethod
    def new(cls, home, *, location=None):
        base = home / "runs"
        private_dir(base, parents=True)
        if base.is_symlink():
            raise RunError("运行目录异常，请检查本机设置")
        name = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S-") + secrets.token_hex(5)
        directory = (location or base) / name
        private_dir(directory, exist_ok=False)
        return cls(directory, home=home)

    def register_location(self):
        if self.path.parent == self.home / "runs":
            return
        entry = self.home / "runs" / (self.id + ".location")
        meta = self.path.stat()
        if not owned(self.path, meta) or self.path.resolve() != self.path:
            raise RunError("项目保存位置不可用，请检查目录权限")
        with os.fdopen(open_local(entry, os.O_EXCL | os.O_CREAT | os.O_WRONLY), "w", encoding="utf-8") as f:
            f.write(encode(dict(parent=str(self.path.parent), identity=[meta.st_dev, meta.st_ino])))

    @classmethod
    def select(cls, home, name=None, *, recover=True):
        if not name:
            choices = run_ids(home)
            if len(choices) != 1:
                raise RunError("请用 --run 指定运行 ID。可用 tenon list 查看。")
            name = choices[0]
        journal = cls(run_path(home, name), home=home)
        if (
            not journal.database.is_file()
            or journal.database.is_symlink()
            or journal.path.is_symlink()
            or journal.path.parent.is_symlink()
        ):
            raise RunError(f"找不到运行 {name}")
        if recover and (journal.path / "revision.pending").exists():
            from .commission import _owner
            from .revisions import recover_pending

            _owner(home, name)
            recover_pending(journal)
        return journal

    def init(self, project, source, config):
        # A Pilot submission can already have readers. Publish the prepared
        # intake in one transaction, keeping the same DB and event IDs.
        if project is not None and self.database.exists():
            with self.connect(write=True) as db:
                changed = db.execute(
                    """UPDATE run SET goal=?,source=?,config=?,state='paused',updated=?
                                       WHERE id=? AND state='preparing' AND request='run'""",
                    (project.goal, str(source), encode(config), now(), self.id),
                )
                if not changed.rowcount:
                    raise RunError("项目已取消或已完成准备")
                record(db, "prepared", goal=project.goal, source=str(source))
            return
        stamp = now()
        temp = self.path / "initializing.sqlite3"
        os.close(open_local(temp, os.O_EXCL | os.O_CREAT | os.O_RDWR))
        with sqlite3.connect(temp) as db:
            db.executescript(SCHEMA)
            db.execute(
                """INSERT INTO run(id,goal,source,config,state,created,updated)
                          VALUES(?,?,?,?,?,?,?)""",
                (
                    self.id,
                    project.goal if project else config["input"],
                    str(source),
                    encode(config),
                    "paused" if project else "preparing",
                    stamp,
                    stamp,
                ),
            )
            if project:
                record(db, "prepared", goal=project.goal, source=str(source))
            else:
                record(db, "setup", task="files")
        db.close()
        temp.replace(self.database)

    @contextmanager
    def connect(self, *, write=False, timeout=15, read_only=False):
        if write and read_only:
            raise ValueError("read-only connection cannot request write access")
        uri = self.database.as_uri() + ("?mode=ro" if read_only else "?mode=rw")
        for attempt, delay in enumerate((0.05, 0.2, None), 1):
            db = None
            try:
                db = sqlite3.connect(uri, uri=True, timeout=timeout)
                if write:
                    _write_boundary(db, begin=True)
            except sqlite3.OperationalError as exc:
                if not transient_io(exc):
                    raise
                if delay is None:
                    phase = "connect" if db is None else "begin"
                    raise JournalOpenError(phase, attempt, exc) from exc
            else:
                # The transaction body runs exactly once, even after a busy commit.
                db.row_factory = sqlite3.Row
                with db:
                    yield db
                    if write and db.in_transaction:
                        _write_boundary(db, begin=False)
                return
            finally:
                if db is not None:
                    db.close()
            time.sleep(delay)

    @contextmanager
    def lock(self):
        # The launcher passes this single locked file description to the
        # supervisor. No PID heuristics and no unlock gap on process handoff.
        try:
            fd = lease_fd(self.path / "owner.lock")
        except BlockingIOError:
            raise RunError(f"运行 {self.id} 已有操作者") from None
        try:
            yield fd
        finally:
            os.close(fd)

    def owned(self):
        try:
            with self.lock():
                return False
        except RunError:
            return True

    def rows(self, sql, params=()):
        with self.connect() as db:
            return [dict(row) for row in db.execute(sql, params)]

    def info(self):
        rows = self.rows("SELECT * FROM run")
        if len(rows) != 1 or rows[0]["id"] != self.id:
            raise RunError("运行主记录缺失或与目录不符，请检查本轮备份")
        row = rows[0]
        row["config"] = json.loads(row["config"])
        try:
            progress = json.loads(row["progress"])
        except (TypeError, ValueError):
            progress = None
        # The cached frontier is disposable. Never invent missing run configuration.
        row["progress"] = progress if isinstance(progress, dict) else {}
        row["project"] = str(self.project)
        if row["state"] == "preparing" and not self.owned():
            row.update(state="setup_failed", detail="准备中断，委托与附件已保留")
        if row["state"] in LIVE:
            if not self.owned():
                row.update(state="interrupted", pid=None, detail="监控进程已退出，可用 resume 从本轮记录恢复")
            else:
                active = self.rows("SELECT name,task FROM agents WHERE status='busy' ORDER BY name")
                event = self.rows("""SELECT time,kind,data FROM events
                                     WHERE kind IN ('tenon','model_request','start','tool_started')
                                     OR (kind='tool_call' AND json_extract(data,'$.tool')
                                         IN ('proof.submit','verify.run','lean.check','lean.definition','lean.types','lean.goals'))
                                     ORDER BY id DESC LIMIT 1""")
                event = event[0] if event else {}
                if active:
                    row["activity"] = "、".join(f"{a['name']} / {a['task']}" for a in active)
                elif event.get("kind") == "tenon":
                    row["activity"] = json.loads(event["data"])["text"]
                elif event.get("kind") == "tool_started":
                    data = json.loads(event["data"])
                    row["activity"] = f"{data['actor']} / {data['tool']} / {data.get('task') or row['goal']}"
        return row

    def state(self, state, detail="", pid=None, *, delivery_record=None, resource_sample=None):
        with self.connect(write=True) as db:
            if delivery_record is not None:
                # Publish the export epoch and stop together. No history scan on list refresh.
                try:
                    progress = json.loads(db.execute("SELECT progress FROM run").fetchone()[0])
                except (ValueError, TypeError):
                    progress = {}
                progress = progress if isinstance(progress, dict) else {}
                progress["delivery_epoch"] = delivery_record["epoch"]
                db.execute("UPDATE run SET progress=?", (encode(progress),))
                record(db, "delivery_boundary", "system:runtime", **delivery_record)
            db.execute("UPDATE run SET state=?, detail=?, pid=?, updated=?", (state, detail, pid, now()))
            sample = {"resource_sample": resource_sample} if resource_sample and state not in LIVE else {}
            record(db, "state", state=state, detail=detail, pid=pid, **sample)
            if state not in LIVE:
                db.execute("UPDATE agents SET status='idle', task=NULL WHERE status='busy'")

    def start(self, *, extra_turns=0, fresh=False, fresh_task=None, plan_task=None, recheck=False):
        with self.connect(write=True) as db:
            row = db.execute("SELECT * FROM run").fetchone()
            if row["state"] in UNPREPARED:
                raise RunError("工程尚未准备就绪")
            if row["state"] in FINISHED:
                raise RunError("本轮已结束，启动新一轮请用 start")
            if db.execute("SELECT 1 FROM decisions WHERE state='pending'").fetchone():
                raise RunError("有待确认的决策，请先执行 decisions 并处理")
            if fresh and fresh_task is not None:
                raise RunError("只能选择重建全部会话或指定一个任务")
            if fresh:
                self._reset_threads(db)
            elif fresh_task is not None:
                self._reset_task(db, fresh_task)
            config = json.loads(row["config"])
            from . import budget
            from .scheduling import effective_mode
            from .slots import gateway_version, validate_slots
            from .startup import bind_codex

            if not recheck:
                bind_codex(self, config)
            config["mode"] = effective_mode(config.get("mode"))
            validate_slots("max_agents", config.get("max_agents", 4))
            validate_slots("lean_slots", config.setdefault("lean_slots", 0))
            config["model_gateway"] = gateway_version()
            budget.reset(config)
            if extra_turns:
                config["max_turns"] += extra_turns
                budget.validate({"max_turns": config["max_turns"]})
                config["budget_version"] = config.get("budget_version", 0) + 1
            db.execute(
                """UPDATE run SET state='starting', request='run', pid=NULL,
                          progress=json_remove(progress,'$.delivery_epoch'), detail='', config=?, updated=?""",
                (encode(config), now()),
            )
            db.execute("UPDATE agents SET status='idle',task=NULL WHERE status='busy'")
            record(db, "start", extra_turns=extra_turns, **({"recheck": True} if recheck else {}))
            if plan_task is not None:
                record(
                    db,
                    "issue_opened",
                    "user",
                    goal=plan_task,
                    source=plan_task,
                    reopened=True,
                    isolated=True,
                    detail="单独恢复本项规划。保留原有声明、假设和其他分支的状态。",
                )

    def control(self, request, *, expected_state=None):
        active = self.owned()
        with self.connect(write=True) as db:
            row = db.execute("SELECT state,request FROM run").fetchone()
            if expected_state and row["state"] != expected_state:
                raise RunError("运行状态已变化，请刷新后重试")
            if row["state"] in FINISHED:
                raise RunError("本轮已结束")
            if row["state"] in UNPREPARED:
                if request != "stop":
                    raise RunError("工程尚未准备就绪")
                db.execute("UPDATE run SET request='stop',state='stopped',updated=?", (now(),))
                record(db, "control", request="stop")
                return "stopped"
            if active and row["state"] not in LIVE:
                raise RunError("本轮正在交接，请稍后再控制运行")
            if row["request"] == "stop" and request != "stop":
                raise RunError("停止请求已登记")
            if active and row["state"] in LIVE:
                state = {"stop": "stopping", "pause": "pausing", "drain": "pausing"}[request]
            else:
                state = "stopped" if request == "stop" else "paused"
            db.execute("UPDATE run SET request=?,state=?,updated=?", (request, state, now()))
            record(db, "control", request=request)
        return state

    def requested(self):
        return self.rows("SELECT request FROM run")[0]["request"]

    @staticmethod
    def progress_record(report):
        fields = ("id", "action", "reason")
        data = {k: report[k] for k in ("goal", "state", "statement", "validation")}
        for key in ("ready", "blocked"):
            data[key] = [{k: item[k] for k in fields if k in item} for item in report[key]]
        return data

    def frontier(self, report):
        data = self.progress_record(report)
        with self.connect(write=True) as db:
            db.execute("UPDATE run SET updated=?,progress=?", (now(), encode(data)))
            return tuple(
                db.execute(
                    "SELECT json_extract(config,'$.mode'),"
                    " json_extract(config,'$.max_agents'),"
                    " coalesce(json_extract(config,'$.lean_slots'),0) FROM run"
                ).fetchone()
            )

    def event(self, kind, agent=None, **data):
        with self.connect(write=True) as db:
            if kind in ("turn_started", "token_usage", "rate_limits", "request_rejected"):
                from .budget import observe

                observe(db, agent, kind, data, home=self.home)
            record(db, kind, agent, **data)

    def events(self, after=0, limit=200):
        rows = self.rows("SELECT * FROM events WHERE id>? ORDER BY id LIMIT ?", (after, limit))
        for row in rows:
            row["data"] = json.loads(row["data"])
        return rows

    def agents(self):
        rows = self.rows("""SELECT *, (SELECT data FROM events WHERE agent=agents.name
                            AND kind IN ('model_request','chat_request') ORDER BY id DESC LIMIT 1)
                            AS last_turn FROM agents ORDER BY name""")
        proofs = None
        if self.rows("SELECT 1 FROM sqlite_master WHERE type='table' AND name='prover_threads'"):
            proofs = {r["task"]: r["thread_id"] for r in self.rows("SELECT * FROM prover_threads")}
        for row in rows:
            data = json.loads(row.pop("last_turn") or "{}")
            row["actor_type"] = "llm"
            row["role"] = data.get("role")
            if row["role"] == "prover" and proofs is not None:
                row["thread_id"] = proofs.get(data.get("task"))
        return rows

    @staticmethod
    def _prepare_threads(db):
        """Upgrade old journals on first write. Never continue a mixed-task conversation."""
        if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='prover_threads'").fetchone():
            return
        db.execute(PROVER_THREADS)
        for name, tid in db.execute(
            "SELECT name, thread_id FROM agents WHERE thread_id IS NOT NULL"
        ).fetchall():
            turns = db.execute(
                """SELECT DISTINCT json_extract(data,'$.role'), json_extract(data,'$.task')
                FROM events WHERE agent=? AND kind IN ('model_request','chat_request')
                AND id>(SELECT coalesce(max(id),0) FROM events WHERE kind='threads_reset')""",
                (name,),
            ).fetchall()
            if name in ("owner", "director", "manager") and not any(role == "prover" for role, _ in turns):
                continue
            db.execute("UPDATE agents SET thread_id=NULL WHERE name=?", (name,))
            if len(turns) == 1 and turns[0][0] == "prover" and re.fullmatch(r"worker-\d+", name):
                task = turns[0][1]
                db.execute(
                    """INSERT OR IGNORE INTO prover_threads(task,thread_id,legacy_slot)
                    SELECT ?,?,? WHERE NOT EXISTS (SELECT 1 FROM jobs WHERE goal=?
                        AND state IN ('accepted','awaiting_review'))""",
                    (task, tid, name, task),
                )

    def reset_threads(self):
        with self.connect(write=True) as db:
            self._reset_threads(db)

    def _reset_threads(self, db):
        self._prepare_threads(db)
        db.execute("UPDATE agents SET thread_id=NULL")
        db.execute("DELETE FROM prover_threads")
        record(db, "threads_reset")

    def reset_task(self, name, *, if_present=False):
        with self.connect(write=True) as db:
            self._reset_task(db, name, if_present=if_present)

    def _reset_task(self, db, name, *, if_present=False):
        """A prover and its planner may share a goal, never a thread."""
        from .roles import planner

        self._prepare_threads(db)
        config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
        kind, sep, key = name.partition(":")
        if kind in ("plan", "compose", "manager", "director") and sep:
            name = planner(config) + ":" + key
        elif kind == "prove" and sep:
            name = "prover:" + key
        elif not sep and name not in ("owner", "manager", "director"):
            possible = []
            if db.execute("SELECT 1 FROM prover_threads WHERE task=?", (name,)).fetchone():
                possible.append("prover:" + name)
            branch = planner(config) + ":" + name
            if db.execute(
                "SELECT 1 FROM agents WHERE name=? AND thread_id IS NOT NULL", (branch,)
            ).fetchone():
                possible.append(branch)
            if len(possible) != 1:
                raise RunError("请指定已有会话，如 manager:目标 或 prover:目标")
            name = possible[0]
        if name.startswith("prover:"):
            changed = db.execute("DELETE FROM prover_threads WHERE task=?", (name.partition(":")[2],))
        else:
            changed = db.execute(
                "UPDATE agents SET thread_id=NULL WHERE name=? AND thread_id IS NOT NULL", (name,)
            )
        if not changed.rowcount and if_present:
            return
        if changed.rowcount != 1:
            raise RunError(f"找不到可重建的任务会话 {name}")
        record(db, "thread_reset", name, target=name)

    def continue_prover(self, job, related, preferred=()):
        """Move an idle conversation to one related task. No drafts or grants move."""
        with self.connect(write=True) as db:
            self._prepare_threads(db)
            config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            if config.get("context_scope") == "branch":
                return self._continue_prover(db, job, related, preferred)

    def _continue_prover(self, db, job, related, preferred=()):
        goal, name = job["goal"], job["agent"]
        if not related or name != "prover:" + goal or job.get("run_id", self.id) != self.id:
            return
        # Only the first turn of the original assignment can inherit context.
        # Older runs could hand off and then reset before recording a first turn.
        if not db.execute(
            """SELECT 1 FROM jobs j WHERE id=? AND agent=? AND goal=? AND workspace=?
                AND state='assigned' AND NOT EXISTS (SELECT 1 FROM jobs WHERE goal=j.goal AND id!=j.id)
                AND NOT EXISTS (SELECT 1 FROM agents WHERE name=j.agent)
                AND NOT EXISTS (SELECT 1 FROM prover_threads WHERE task=j.goal)
                AND NOT EXISTS (SELECT 1 FROM events WHERE kind='context_reused' AND agent=j.agent)""",
            (job.get("id"), name, goal, job["workspace"]),
        ).fetchone():
            return
        row = db.execute(
            """SELECT p.task,p.legacy_slot FROM prover_threads p
            JOIN jobs j ON j.goal=p.task JOIN agents a ON a.name=j.agent
            WHERE j.workspace=? AND j.state='accepted' AND a.status='idle'
            AND j.agent='prover:'||p.task AND j.id IN (SELECT max(id) FROM jobs GROUP BY goal)
            AND p.task IN (SELECT value FROM json_each(?))
            ORDER BY p.task IN (SELECT value FROM json_each(?)) DESC, j.updated DESC, j.id DESC LIMIT 1""",
            (job["workspace"], encode(sorted(related)), encode(sorted(preferred))),
        ).fetchone()
        if row is None:
            return
        previous, slot = row
        db.execute(
            "UPDATE prover_threads SET task=?,legacy_slot=? WHERE task=?",
            (goal, slot or proof_slot(previous), previous),
        )
        record(
            db,
            "context_reused",
            name,
            goal=goal,
            previous=previous,
            actor="system:scheduler",
            actor_type="system",
            role="prover",
            task_id="prove:" + goal,
            task=goal,
            workspace=job["workspace"],
            channel="runtime",
        )
        return previous

    def begin_turn(
        self,
        name,
        task,
        *,
        limited=True,
        proving=False,
        role=None,
        complex_plan=False,
        queue_ms=None,
        prompt_chars=None,
        reuse=None,
        alternative=None,
        spare=False,
        slot_index=None,
        route=None,
        pricing=None,
    ):
        """Reserve a thread and slot. Role calls also receive the model and effort
        chosen in the same transaction as the debit and request log."""
        self._admit_work()
        with self.connect(write=True) as db:
            self._prepare_threads(db)
            if limited:
                from .budget import admit

                # A control request can arrive while waiting for a shared slot.
                # Serialize the last admission check with the debit and log.
                request, raw = db.execute("SELECT request,config FROM run").fetchone()
                Halt.check(request, boundary=True)
                if slot_index is not None:
                    from .slots import SlotsChanged

                    current = json.loads(raw)
                    limit = current.get("max_agents", 4)
                    if slot_index >= limit or len(current.get("meter", {}).get("active", {})) >= limit:
                        raise SlotsChanged(limit)
                if route is not None:
                    from .role_models import selected
                    from .slots import SlotsChanged

                    current = json.loads(raw)
                    if selected(current, role) != route:
                        raise SlotsChanged(current.get("max_agents", 4))
                config = admit(db, name, pricing=pricing, home=self.home)
                if spare:
                    # A concurrent review may never consume the last ordinary
                    # turn/response. Refusal rolls back the tentative debit.
                    from .budget import AwaitResponse
                    meter = config["meter"]
                    if (
                        config.get("mode") != "fast" or config.get("max_agents", 4) < 2
                        or config.get("max_turns") and config["charged_turns"] >= config["max_turns"]
                        or config.get("max_responses") and
                        meter["responses"] + len(meter["active"]) >= config["max_responses"]
                    ):
                        raise AwaitResponse()
                if alternative:
                    # Refusal rolls the admission back, including its debit.
                    active = config["meter"]["active"]
                    responses = config["meter"]["responses"] + len(active)
                    if (
                        config.get("mode") != "fast"
                        or config.get("strategy") != "auto"
                        or config.get("max_turns")
                        and config["charged_turns"] >= config["max_turns"]
                        or config.get("max_responses")
                        and responses >= config["max_responses"]
                        or not db.execute(
                            """SELECT 1 FROM jobs WHERE id=? AND state='assigned'
                                AND 'manager:'||goal=? AND agent='prover:'||goal""",
                            (alternative, name),
                        ).fetchone()
                        or db.execute(
                            """SELECT 1 FROM events WHERE kind='model_request' AND agent=?
                                AND json_extract(data,'$.alternative_job')=?""",
                            (name, alternative),
                        ).fetchone()
                    ):
                        raise RunError("本次不分配备选路线")
            else:
                # A manual chat owns the idle run lock. It may be the first
                # command after an abrupt exit, before a supervisor restart.
                from .budget import reset

                config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
                if config.get("meter", {}).get("active"):
                    reset(config)
                    db.execute("UPDATE run SET config=?", (encode(config),))
            from . import flash
            from .role_models import policy
            from .scheduling import effective_mode

            settings = policy(db, config, role, task, complex_plan, connection=pricing) if role else ()
            model, effort = settings or (None, None)
            # Recheck availability after both queueing and budget admission.
            # Claim the thread and record its first request in one transaction.
            if (
                proving
                and limited
                and reuse
                and config.get("context_scope") == "branch"
                and (name, task) == (reuse[0]["agent"], reuse[0]["goal"])
            ):
                self._continue_prover(db, *reuse)
            db.execute(
                """INSERT INTO agents(name,status,task,turns,updated) VALUES(?, 'busy', ?, 1, ?)
                          ON CONFLICT(name) DO UPDATE SET status='busy', task=excluded.task,
                          turns=turns+1, updated=excluded.updated""",
                (name, task, now()),
            )
            if role == "doctor":
                # Old diagnostic thread IDs remain in events for usage reconciliation.
                # Each new incident gets a clean conversation, even on the same goal.
                db.execute("UPDATE agents SET thread_id=NULL WHERE name=?", (name,))
            record(
                db,
                "model_request" if limited else "chat_request",
                name,
                task=task,
                model=model,
                effort=effort,
                queue_ms=queue_ms,
                prompt_chars=prompt_chars,
                mode=effective_mode(config.get("mode")),
                **(
                    {"read_warn": flash.ProofReads.FLASH[0]}
                    if proving and pricing and flash.enabled(pricing)
                    else {}
                ),
                **({"alternative_job": alternative} if alternative else {}),
                **({"spare_review": True} if spare else {}),
            )
            if proving:
                row = db.execute(
                    "SELECT thread_id,legacy_slot FROM prover_threads WHERE task=?", (task,)
                ).fetchone()
                thread = tuple(row) if row else (None, None)
            else:
                thread = db.execute("SELECT thread_id FROM agents WHERE name=?", (name,)).fetchone()[0], name
            return thread + settings

    def thread_total(self, thread):
        with self.connect() as db:
            if not db.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='budget_threads'"
            ).fetchone():
                return 0
            row = db.execute("SELECT total FROM budget_threads WHERE thread=?", (thread,)).fetchone()
            return row[0] if row else 0

    def thread(self, name, thread_id, *, proof=None):
        with self.connect(write=True) as db:
            if proof is not None:
                db.execute(
                    "INSERT OR IGNORE INTO prover_threads(task,thread_id) VALUES(?,?)", (proof, thread_id)
                )
                old = db.execute("SELECT thread_id FROM prover_threads WHERE task=?", (proof,)).fetchone()
                if not old or old[0] != thread_id:
                    raise RunError(f"{proof} 证明线程不匹配")
            else:
                updated = db.execute(
                    """UPDATE agents SET thread_id=?,updated=? WHERE name=?
                                        AND (thread_id IS NULL OR thread_id=?)""",
                    (thread_id, now(), name, thread_id),
                )
                if not updated.rowcount:
                    raise RunError(f"{name} 线程不匹配")

    def end_turn(self, name, duration_ms, success):
        with self.connect(write=True) as db:
            db.execute(
                "UPDATE agents SET status=?,task=NULL,updated=? WHERE name=?",
                ("idle" if success else "error", now(), name),
            )
            from .budget import settle

            settle(db, name, success)
            record(db, "model_result", name, duration_ms=duration_ms, success=success)

    def assign(self, jobs, *, traces=None, replace=None, decision=None, hints=None):
        """Publish a dispatch or a conflict verdict and its retries atomically."""
        self._admit_work()
        created = []
        with self.connect(write=True) as db:
            columns = {c["name"] for c in db.execute("PRAGMA table_info(jobs)")}
            for column in ("batch", "wait_for_job", "first_attempt"):
                if column not in columns:
                    db.execute(f"ALTER TABLE jobs ADD COLUMN {column} INTEGER")
            if "wait_for_job" not in columns:
                db.execute("CREATE INDEX IF NOT EXISTS jobs_goal ON jobs(goal)")
                db.execute("""CREATE INDEX IF NOT EXISTS jobs_pending ON jobs(id)
                              WHERE state IN ('assigned','delivered','applying')""")
            if hints:
                actor = traces[0]["actor"]
                record(
                    db, "branch_instructions", actor, actor=actor, actor_type="llm", role="manager", **hints
                )
            # NULL on pre-upgrade jobs means the original decision is unknown.
            # Zero explicitly releases retries when the manager rejected everyone.
            winner = 0
            if decision:
                from .roles import planner

                if decision["keep"]:
                    kept = db.execute(
                        "SELECT id FROM jobs WHERE goal=? AND state='delivered'", (decision["keep"],)
                    ).fetchall()
                    if len(kept) != 1:
                        raise RunError("裁决保留的候选已变化，请重新读取")
                    winner = kept[0]["id"]
                if decision.get("winner_job", winner) != winner:
                    raise RunError("裁决保留的候选已变化，请重新读取")
                actor = planner(json.loads(db.execute("SELECT config FROM run").fetchone()[0]))
                record(
                    db,
                    "conflict_resolved",
                    actor,
                    actor=actor,
                    actor_type="llm",
                    role="manager",
                    **dict(decision, winner_job=winner),
                )
            for old, reason in replace or ():
                if old["id"] == winner:
                    raise RunError("不能重派裁决保留的候选")
                changed = db.execute(
                    """UPDATE jobs SET state='superseded',detail=?,updated=?
                                        WHERE id=? AND state IN ('delivered','applying')""",
                    (reason, now(), old["id"]),
                )
                if changed.rowcount != 1:
                    raise RunError("候选已经交接，不能再次派发")
                if decision and any(c["name"] == "blocks" for c in db.execute("PRAGMA table_info(drafts)")):
                    # The old candidate remains in jobs.result for the retry. Release
                    # contested names atomically so they cannot leak into the next draft.
                    db.execute(
                        """UPDATE drafts SET blocks=NULL,parts=NULL,proof='',base=NULL,
                                  diagnostics=NULL,revision=revision+1,updated=? WHERE task=? AND blocks IS NOT NULL""",
                        (now(), old["goal"]),
                    )
                record(
                    db,
                    "superseded",
                    old["agent"],
                    goal=old["goal"],
                    job=old["id"],
                    task_id="prove:" + old["goal"],
                    workspace=old["workspace"],
                    detail=reason,
                )
            batch = None
            for i, job in enumerate(jobs):
                first = not db.execute("SELECT 1 FROM jobs WHERE goal=? LIMIT 1", (job["goal"],)).fetchone()
                cursor = db.execute(
                    """INSERT INTO jobs(agent,goal,workspace,instruction,state,updated,
                                       wait_for_job,first_attempt) VALUES(?,?,?,?, 'assigned', ?,?,?)""",
                    (job["agent"], job["goal"], job["workspace"], job["instruction"], now(), winner, first),
                )
                if len(jobs) > 1:
                    batch = batch or cursor.lastrowid
                    db.execute("UPDATE jobs SET batch=? WHERE id=?", (batch, cursor.lastrowid))
                trace = traces[i] if traces else {}
                task_id = "prove:" + job["goal"]
                parent = _task_id.get()
                record(
                    db,
                    "assigned",
                    job["agent"],
                    goal=job["goal"],
                    workspace=job["workspace"],
                    instruction=job["instruction"],
                    job=cursor.lastrowid,
                    batch=batch,
                    task_id=task_id,
                    parent_task_id=parent if parent != task_id else None,
                    **trace,
                )
                if traces:
                    record(
                        db,
                        "tool_call",
                        trace["actor"],
                        **trace,
                        workspace=job["workspace"],
                        job_id=cursor.lastrowid,
                        assignee=job["agent"],
                        batch=batch,
                        outcome="success",
                        operations=[],
                    )
                created.append(
                    dict(
                        job,
                        id=cursor.lastrowid,
                        run_id=self.id,
                        state="assigned",
                        batch=batch,
                        wait_for_job=winner,
                        first_attempt=first,
                    )
                )
        return created

    def job(self, job, state, detail="", result=None, **fields):
        with self.connect(write=True) as db:
            self._set_job(db, job, state, detail, result, **fields)

    def deliver_batch(self, jobs, results, detail):
        """Check every assigned task and draft before exposing any candidate to the writer."""
        with self.connect(write=True) as db:
            for job in jobs:
                key = job["goal"]
                candidate = results[key]
                row = db.execute(
                    """SELECT 1 FROM jobs j JOIN drafts d ON d.task=j.goal
                    WHERE j.state='assigned' AND j.id=? AND j.agent=? AND j.workspace=? AND j.goal=?
                    AND d.revision=? AND d.base=? AND d.proof=? AND d.author=j.agent""",
                    (
                        job["id"],
                        job["agent"],
                        job["workspace"],
                        key,
                        candidate["revision"],
                        candidate["base"],
                        candidate["proof"],
                    ),
                ).fetchone()
                if not row or job.get("run_id") != self.id:
                    raise RunError(f"{key} 的分工或草稿已更新，请重新读取")
                self._set_job(
                    db,
                    job,
                    "delivered",
                    detail,
                    candidate,
                    joint=jobs[0]["id"],
                    actor=job["agent"],
                    actor_type="llm",
                    role="prover",
                    channel="codex",
                    workspace=job["workspace"],
                    task=key,
                )

    def _set_job(self, db, job, state, detail, result, **fields):
        if state == "delivered" and result and proposes_modules(result):
            # Only already assigned peers can delay the name check. Capture
            # the boundary atomically so later retries never block the winner.
            result = dict(result, peers=db.execute("SELECT max(id) FROM jobs").fetchone()[0])
        db.execute(
            """UPDATE jobs SET state=?, detail=?, result=coalesce(?,result),
                      updated=? WHERE id=?""",
            (state, detail, encode(result) if result else None, now(), job["id"]),
        )
        if state in ("accepted", "awaiting_review") and not (
            state == "accepted"
            and job["agent"] == "prover:" + job["goal"]
            and json.loads(db.execute("SELECT config FROM run").fetchone()[0]).get("context_scope")
            == "branch"
        ):
            self._prepare_threads(db)
            db.execute("DELETE FROM prover_threads WHERE task=?", (job["goal"],))
        record(
            db,
            state,
            job["agent"],
            task_id="prove:" + job["goal"],
            job=job["id"],
            goal=job["goal"],
            detail=detail,
            **fields,
        )

    def conditions(self):
        """Parked proofs retain their author and thread, never a writer or a model slot."""
        rows = self.rows("SELECT * FROM jobs WHERE state='conditional' ORDER BY id")
        for row in rows:
            row["result"] = json.loads(row["result"])
        return rows

    def pending(self):
        rows = self.rows("""SELECT * FROM jobs WHERE state IN ('assigned','delivered','applying')
                            ORDER BY id""")
        active = {row["id"] for row in rows}
        for row in rows:
            row["run_id"] = self.id
            first = row.pop("first_attempt", None)
            winner = row.pop("wait_for_job", None)
            if row["state"] == "assigned":
                # Recovery can reset an old job in place, retaining its original ID.
                row["first_attempt"] = bool(first and not row["detail"])
                row["wait_for_job"] = winner if winner is None or winner in active else 0
            if row["result"]:
                row["result"] = json.loads(row["result"])
        return rows

    def has_messages(self, control=None):
        """Retry only this read. Never turn a busy inbox into an empty one."""
        with ExitStack() as outage:
            return self._poll_messages(control, outage)

    def _poll_messages(self, control, outage):
        start = time.monotonic()
        deadline = start + 2.0
        last = window = None
        while True:
            # Control.poll() would open a second, potentially blocking database read.
            if last is not None and control and (control.signal.is_set() or control.cancel_workers.is_set()):
                raise Halt("paused", "已保存本轮进度")
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                guard = self.inbox_window
                if window or not last or guard is None or guard.control is not control:
                    raise JournalBusy("has_messages") from last
                window = guard
                phase = getattr(last, "phase", "inbox_select")
                deadline = outage.enter_context(window.waiting(start, phase))
                continue
            with ExitStack() as reader:
                try:
                    db = reader.enter_context(self.connect(timeout=min(0.15, remaining)))
                except JournalBusy as exc:
                    if exc.phase != "local_lock":
                        raise
                    # The local wait already used this slice. Recheck control and deadline.
                    last = exc
                    continue
                try:
                    if window:
                        return window.pending(db)
                    if last is None:
                        row = db.execute("SELECT 1 FROM messages WHERE reply IS NULL LIMIT 1").fetchone()
                        return row is not None
                    request, pending = db.execute(
                        "SELECT request, EXISTS(SELECT 1 FROM messages WHERE reply IS NULL) FROM run"
                    ).fetchone()
                except sqlite3.OperationalError as exc:
                    code = getattr(exc, "sqlite_errorcode", None)
                    busy = (
                        code == getattr(sqlite3, "SQLITE_BUSY", 5)
                        if code is not None
                        else str(exc) == "database is locked"
                    )
                    if not busy:
                        raise
                    last = exc
                else:
                    Halt.check(request, boundary=False)
                    return bool(pending)
            # Close the failed reader before waiting. The next read sees any committed pause.
            time.sleep(min(0.2 if window else 0.05, max(0, deadline - time.monotonic())))

    def messages(self, pending=True):
        clause = " WHERE reply IS NULL" if pending else ""
        messages = self.rows("SELECT * FROM messages" + clause + " ORDER BY id")
        for row in messages:
            data = row.pop("files", None)
            if data:
                files = json.loads(data)
                row["files"] = files if pending else [f["name"] for f in files]
        return messages

    def send(self, text, *, require_active=False, files=None):
        if not text.strip() and not files:
            raise RunError("消息不能为空")
        with self.connect(write=True) as db:
            if require_active and db.execute("SELECT state FROM run").fetchone()[0] not in (
                "starting",
                "running",
            ):
                raise RunError("运行状态已变化，请重新发送")
            if files:
                # Only journals that actually receive attachments need an upgrade.
                # Preserve files in the same transaction and checkpoint as the text.
                if not any(r["name"] == "files" for r in db.execute("PRAGMA table_info(messages)")):
                    db.execute("ALTER TABLE messages ADD COLUMN files TEXT")
                row = db.execute(
                    "INSERT INTO messages(time,text,files) VALUES(?,?,?)", (now(), text, encode(files))
                )
            else:
                row = db.execute("INSERT INTO messages(time,text) VALUES(?,?)", (now(), text))
            record(db, "message", "user", message_id=row.lastrowid)
            return row.lastrowid

    def reply(self, messages, text, *, agent="director"):
        with self.connect(write=True) as db:
            for msg in messages:
                db.execute("UPDATE messages SET reply=? WHERE id=? AND reply IS NULL", (text, msg["id"]))
            record(
                db,
                "reply",
                agent,
                ids=[m["id"] for m in messages],
                text=text,
                actor=agent,
                role=agent.partition(":")[0],
                actor_type="llm",
            )

    def decide(self, question, *, agent="director"):
        with self.connect(write=True) as db:
            row = db.execute("INSERT INTO decisions(time,question) VALUES(?,?)", (now(), question))
            record(db, "decision", agent, number=row.lastrowid, question=question)
            return row.lastrowid

    def decisions(self):
        return self.rows("SELECT * FROM decisions ORDER BY id")

    def resolve(self, number, state, note):
        with self.connect(write=True) as db:
            if db.execute("SELECT state FROM run").fetchone()[0] in FINISHED:
                raise RunError("本轮已结束，不能再更改决定")
            cur = db.execute(
                "UPDATE decisions SET state=?, note=? WHERE id=? AND state='pending'", (state, note, number)
            )
            if not cur.rowcount:
                raise RunError("没有这项待确认的决策")
            record(db, "decision_resolved", "user", number=number, state=state, note=note)
