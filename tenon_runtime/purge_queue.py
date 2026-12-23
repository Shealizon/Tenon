"""Durable, local cleanup for an already reviewed deletion.

Each rename is logged before it happens. A digest of that log commits in the
same transaction as the Pilot rows. After interruption, only a matching commit
authorizes removing the quarantined paths. Otherwise the renames roll back.
"""

from collections import deque
from contextlib import contextmanager
from hashlib import sha256
import json
import os
import re
import secrets
import shutil
import sqlite3
import stat
import threading

from tenon.portable import file_lock, open_local, owned, private_dir, relative_path
from . import pilot
from .state import RUN_ID, RunError, encode


_CHANGED = "项目或对话已更改，请重新确认"
_JOB = re.compile("[0-9a-f]{32}")
_ERRORS = (OSError, RunError, sqlite3.Error, ValueError, TypeError, RuntimeError)


def identity(path):
    info = path.lstat()
    return info.st_dev, info.st_ino


def _exists(path):
    # A permissions error must stay queued. Only ENOENT means already removed.
    try:
        path.lstat()
    except FileNotFoundError:
        return False
    return True


def _parent(home, name):
    if isinstance(name, str):
        if RUN_ID.fullmatch(name.removesuffix(".location")):
            return home / "runs"
        if re.fullmatch(r"[0-9a-f]{64}\.png", name):
            return home / "pilot" / "images"
    raise RunError(_CHANGED)


def _check(path, expected):
    if path.is_symlink() or path.resolve() != path or identity(path) != expected:
        raise RunError(_CHANGED)
    if path.is_dir() and (path.is_mount() or (os.name != "nt" and not shutil.rmtree.avoids_symlink_attacks)):
        raise RunError(_CHANGED)


def _remove_tree(path, expected):
    if os.name == "nt":
        _windows_tree(path, expected)
    else:
        shutil.rmtree(path)


def _windows_tree(path, expected):
    from tenon._win32 import pinned_directory

    # Windows lacks fd-relative rmtree. Keep every ancestor pinned until its
    # children are gone. Lake mounts are junctions: remove only the link.
    with pinned_directory(path):
        if identity(path) != expected:
            raise RunError(_CHANGED)
        with os.scandir(path) as entries:
            for entry in entries:
                if not relative_path(entry.name):
                    raise RunError(_CHANGED)
                child = path / entry.name
                attrs = entry.stat(follow_symlinks=False).st_file_attributes
                if not attrs & stat.FILE_ATTRIBUTE_DIRECTORY:
                    child.unlink()
                elif attrs & stat.FILE_ATTRIBUTE_REPARSE_POINT:
                    child.rmdir()
                else:
                    _windows_tree(child, identity(child))
    path.rmdir()


class _Moves:
    def __init__(self, home, job, log):
        self.home, self.job, self.log = home, job, log
        self.paths = []
        self.digest = sha256()

    def record(self, row):
        name, dev, ino = json.loads(row)
        path = _parent(self.home, name) / name
        hidden = path.with_name(f".tenon-delete-{self.job}-{len(self.paths)}")
        self.paths.append((path, hidden, (dev, ino)))
        self.digest.update(row)
        return path, hidden

    def stage(self, path, expected):
        _check(path, expected)
        row = (encode([path.name, *expected]) + "\n").encode()
        source, hidden = self.record(row)
        if source != path or _exists(hidden):
            self.paths.pop()
            raise RunError(_CHANGED)
        self.log.write(row)
        self.log.flush()
        os.fsync(self.log.fileno())
        path.rename(hidden)
        _check(hidden, expected)
        return hidden

    def rollback(self):
        for path, hidden, expected in reversed(self.paths):
            if _exists(hidden):
                _check(hidden, expected)
                if _exists(path):
                    raise RunError(_CHANGED)
                hidden.rename(path)

    def clean(self, report):
        projects = [
            path.name.removesuffix(".location")
            for path, _, _ in self.paths
            if path.parent == self.home / "runs"
        ]
        membership_pending = False
        if projects:
            from .collections import forget

            # If the collection index needs repair, release the files anyway
            # and keep just the stale membership removal queued for a retry.
            try:
                root = self.home / "runs"
                forget(
                    self.home,
                    [
                        key
                        for key in projects
                        if not _exists(root / key) and not _exists(root / (key + ".location"))
                    ],
                )
            except _ERRORS:
                membership_pending = True
        done = 0
        unit = "project" if len(projects) == len(self.paths) else "file"
        report("cleaning", done, len(self.paths), unit)
        for _, hidden, expected in self.paths:
            try:
                if _exists(hidden):
                    _check(hidden, expected)
                    if hidden.is_dir():
                        _remove_tree(hidden, expected)
                    else:
                        hidden.unlink()
            except _ERRORS:
                # A single permission problem must not hold back unrelated files.
                continue
            done += 1
            report("cleaning", done, len(self.paths), unit)
        if membership_pending or done != len(self.paths):
            raise RunError(_CHANGED)


@contextmanager
def _journal(home, job, *, create=False):
    """One writer per job, even across simultaneous interactive listeners."""
    area = pilot._area(home) / "cleanup"
    private_dir(area)
    if area.is_symlink() or not owned(area) or not _JOB.fullmatch(job):
        raise RunError(_CHANGED)
    path = area / job
    flags = os.O_RDWR
    if create:
        flags |= os.O_CREAT | os.O_EXCL
    with os.fdopen(open_local(path, flags), "r+b") as log:
        file_lock(log)
        info = os.fstat(log.fileno())
        if identity(path) != (info.st_dev, info.st_ino):
            raise RunError(_CHANGED)
        if not stat.S_ISREG(info.st_mode) or not owned(log.fileno(), info) or info.st_nlink != 1:
            raise RunError(_CHANGED)
        moves = _Moves(home, job, log)
        if not create:
            for row in log:
                # A torn final line precedes its rename. Committed logs must
                # still match their digest before a single file is removed.
                if row.endswith(b"\n"):
                    moves.record(row)
        yield path, moves


class Cleanup:
    """Short transactions detach items. No Pilot or project lock during rmtree."""

    def __init__(self, home, background):
        self.home, self.background = home, background
        self.jobs = {}
        self.guard = threading.Lock()
        self.pending = deque()
        self.worker = None
        folder = home / "pilot" / "cleanup"
        if folder.is_dir() and folder.resolve() == folder:
            for path in folder.glob("*"):
                if _JOB.fullmatch(path.name):
                    self._schedule(path.name)

    def status(self):
        with self.guard:
            return {"jobs": [dict(value) for value in self.jobs.values()]}

    def _progress(self, job, phase, done=0, total=0, unit="file"):
        with self.guard:
            self.jobs[job] = dict(id=job, phase=phase, done=done, total=total, unit=unit)

    def _end(self, job, failed=False):
        with self.guard:
            if failed:
                self.jobs[job]["phase"] = "failed"
            else:
                self.jobs.pop(job, None)

    @contextmanager
    def transaction(self, kind, total):
        job = secrets.token_hex(16)
        self._progress(job, "checking", 0, total, kind)
        try:
            with _journal(self.home, job, create=True) as (path, moves):
                try:
                    with pilot._store(self.home) as db:
                        db.execute("PRAGMA secure_delete=ON")
                        db.execute(
                            "CREATE TABLE IF NOT EXISTS purge_queue (job TEXT PRIMARY KEY, digest BLOB)"
                        )
                        yield db, moves, lambda n: self._progress(job, "checking", n, total, kind)
                        if moves.paths:
                            db.execute("INSERT INTO purge_queue VALUES(?,?)", (job, moves.digest.digest()))
                except BaseException:
                    moves.rollback()
                    path.unlink()
                    raise
                if not moves.paths:
                    path.unlink()
        except BaseException:
            self._end(job, failed=(self.home / "pilot" / "cleanup" / job).is_file())
            raise
        if moves.paths:
            self._schedule(job)
        else:
            self._end(job)

    def retry(self, job):
        with self.guard:
            if not isinstance(job, str) or self.jobs.get(job, {}).get("phase") != "failed":
                raise RunError(_CHANGED)
            self.jobs[job]["phase"] = "queued"
        self._schedule(job)
        return self.status()

    def _schedule(self, job):
        self._progress(job, "queued")
        if not self.background:
            return self._resume(job)
        with self.guard:
            self.pending.append(job)
            if self.worker is None:
                self.worker = threading.Thread(target=self._drain, daemon=True, name="tenon-cleanup")
                self.worker.start()

    def _drain(self):
        while True:
            with self.guard:
                if not self.pending:
                    self.worker = None
                    return
                job = self.pending.popleft()
            self._resume(job)

    def _resume(self, job):
        try:
            with _journal(self.home, job) as (path, moves):
                self._finish(job, moves)
                path.unlink()
        except FileNotFoundError:
            # A second listener may have already finished this job.
            self._end(job, failed=(self.home / "pilot" / "cleanup" / job).exists())
        except _ERRORS:
            self._end(job, failed=True)
        else:
            self._end(job)

    def _finish(self, job, moves):
        with pilot._store(self.home) as db:
            committed = None
            if db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='purge_queue'").fetchone():
                committed = db.execute("SELECT digest FROM purge_queue WHERE job=?", (job,)).fetchone()
        if not committed:
            moves.rollback()
            return
        if committed[0] != moves.digest.digest():
            raise RunError(_CHANGED)
        moves.clean(lambda *args: self._progress(job, *args))
        with pilot._store(self.home) as db:
            db.execute("DELETE FROM purge_queue WHERE job=?", (job,))
