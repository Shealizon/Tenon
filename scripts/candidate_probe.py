"""Optional in-process instrumentation for an isolated fixed-input driver.

Wrap only the measured candidate stage in 'with phases() as rows'. No
files, identifiers, arguments, return values or proof content are recorded.
Use this in a separate diagnostic run. Nested times are inclusive.
"""

from contextlib import ExitStack, contextmanager
from functools import wraps
from threading import Lock
from time import perf_counter_ns, thread_time_ns
from unittest.mock import patch


@contextmanager
def phases():
    from tenon_runtime.proof import ProofProject
    from tenon_runtime.runtime import Supervisor
    from tenon_runtime.state import Journal

    counts, lock = {}, Lock()

    def instrument(method):
        @wraps(method)
        def timed(*args, **kwargs):
            wall, cpu = perf_counter_ns(), thread_time_ns()
            try:
                return method(*args, **kwargs)
            finally:
                elapsed = perf_counter_ns() - wall
                used = thread_time_ns() - cpu
                with lock:
                    row = counts.setdefault(method.__qualname__, dict(calls=0, wall_ns=0, thread_cpu_ns=0))
                    row["calls"] += 1
                    row["wall_ns"] += elapsed
                    row["thread_cpu_ns"] += used
        return timed

    with ExitStack() as stack:
        for cls, names in (
            (Supervisor, ("_frontier", "_dispatch_known", "_integrate_ready", "_integrate_batch")),
            (Journal, ("assign", "job", "deliver_batch")),
            (ProofProject, ("base",)),
        ):
            for name in names:
                stack.enter_context(patch.object(cls, name, instrument(getattr(cls, name))))
        yield counts
