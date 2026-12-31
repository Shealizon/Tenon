"""Coalesce in-flight editor requests. Never keep proof text or completed diagnostics."""

from collections import OrderedDict
from copy import deepcopy
from threading import Event, Lock
from time import monotonic

from .declarations import ProofError


class LeanError(ProofError):
    """A Lean query failed or crossed the project's scope."""


class DiagnosticUnavailable(LeanError):
    """Infrastructure failure, not a Lean diagnostic or a failed proof."""

    def __init__(self, phase, timing=None, *, retry=0):
        self.phase = phase
        self.timing = dict(timing or {})
        self.retry = retry
        msg = f"Lean 诊断服务超时（{phase}），未取得核验结论。"
        if retry:
            msg += f"相同输入请在 {retry} 秒后重试。"
        super().__init__(msg)


class Phases:
    def __init__(self):
        self.times = {}
        self.current = None
        self.start = monotonic()

    def mark(self, phase):
        now = monotonic()
        if self.current:
            key = self.current
            self.times[key] = self.times.get(key, 0) + round((now - self.start) * 1000)
        self.current, self.start = phase, now


class _Flight:
    def __init__(self):
        self.done = Event()
        self.result = None
        self.failure = None


class EditorRequests:
    """One admission per exact document and query. A diagnostic outage spans check and goals."""

    def __init__(self):
        self.lock = Lock()
        self.active = {}
        self.failures = OrderedDict()

    def run(self, document, query, execute, remaining, revalidate):
        key = document, query
        while True:
            remaining()
            with self.lock:
                now = monotonic()
                # A timeout *after* successful diagnostics (e.g. plainGoal)
                # must not suppress an ordinary diagnostic request.
                failure = self.failures.get(document) or self.failures.get(key)
                if failure:
                    old, phase, count = failure
                    delay = min(120, 15 * 2 ** min(count, 3)) - (now - old)
                    if delay > 0:
                        raise DiagnosticUnavailable(phase, retry=int(delay) + 1)
                    if now - old > 600:
                        failure = None
                existing = self.active.get(document)
                if not existing:
                    flight = _Flight()
                    self.active[document] = query, flight
                    break
                leading, flight = existing
            while not flight.done.wait(min(0.1, remaining())):
                pass
            remaining()
            revalidate()
            if flight.failure and (leading == query or flight.failure.phase != "goals"):
                raise DiagnosticUnavailable(flight.failure.phase, flight.failure.timing)
            if flight.result is not None and (leading == query or not query[0]):
                data, result = deepcopy(flight.result)
                data["coalesced"] = True
                return data, result if leading == query else None
            # The first reader cancelled or lost its authority. Re-admit independently.
        try:
            result = execute(30 if failure else None)
            flight.result = deepcopy(result)
            with self.lock:
                self.failures.pop(document, None)
                self.failures.pop(key, None)
            return result
        except DiagnosticUnavailable as exc:
            flight.failure = exc
            failed = key if exc.phase == "goals" else document
            with self.lock:
                self.failures[failed] = monotonic(), exc.phase, failure[2] + 1 if failure else 0
                self.failures.move_to_end(failed)
                while len(self.failures) > 128:
                    self.failures.popitem(last=False)
            raise
        finally:
            with self.lock:
                self.active.pop(document)
                flight.done.set()


requests = EditorRequests()
