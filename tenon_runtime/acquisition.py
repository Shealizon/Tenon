"""Project-scoped paper retrieval. No proof or plan writes."""

from concurrent.futures import Future
import sqlite3
import threading
import time

from . import reference_fetch
from .state import BudgetExhausted, RunError


def request(journal, query, *, actor, goal="", defer=False):
    """A supervisor authorizes under the project gate, then resolves outside it."""
    if defer:
        return dict(status="queued", query=query)
    return Acquisitions(journal).resolve(query, actor, goal)


class Acquisitions:
    """Share only in-flight downloads. The existing project catalog is the positive cache."""

    def __init__(self, journal, *, search=None, changed=None):
        self.db = journal
        self.search = search
        self.changed = changed
        self._lock = threading.Lock()
        self._pending = {}
        self._failed = {}
        self._waiting = 0

    @property
    def waiting(self):
        with self._lock:
            return self._waiting

    def _download(self, item, actor, goal):
        key = item["key"]
        with self._lock:
            failure = self._failed.get(key)
            if failure and time.monotonic() < failure[0]:
                return dict(failure[1], cached=True)
            leader = key not in self._pending
            if leader:
                self._pending[key] = Future()
            future = self._pending[key]
        if not leader:
            return dict(future.result(), shared=True)
        try:
            search = (lambda title: self.search(actor, goal, title)) if self.search else None
            result = reference_fetch.fetch(self.db, item, search)
            if result["status"] != "ready":
                with self._lock:
                    if len(self._failed) >= 128:
                        self._failed.pop(next(iter(self._failed)))
                    self._failed[key] = time.monotonic() + 60, result
            future.set_result(result)
            return result
        except BaseException as error:
            future.set_exception(error)
            raise
        finally:
            with self._lock:
                del self._pending[key]

    def resolve(self, query, actor, goal=""):
        start = time.monotonic()
        self.db.event("reference_requested", actor, goal=goal)
        try:
            item = reference_fetch.prepare(self.db, query)
            if item["status"] == "queued":
                # A waiting planning session retains its dialogue, not a model
                # lease or proof lock. Let the scheduler admit other branches.
                with self._lock:
                    self._waiting += 1
                if self.changed:
                    self.changed.set()
                try:
                    item = self._download(item, actor, goal)
                finally:
                    with self._lock:
                        self._waiting -= 1
        except BudgetExhausted:
            raise
        except (RunError, sqlite3.Error, OSError, ValueError):
            item = dict(status="unavailable", reason="资料暂不可用，请核对书目或稍后重试")
        result = {
            k: item[k]
            for k in (
                "status",
                "id",
                "title",
                "arxiv",
                "doi",
                "digest",
                "mathCount",
                "refCount",
                "existing",
                "shared",
                "cached",
                "reason",
            )
            if k in item
        }
        self.db.event(
            "reference_result",
            actor,
            goal=goal,
            duration_ms=round((time.monotonic() - start) * 1000),
            **result,
        )
        return result
