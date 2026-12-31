"""Read-only Linux v2 pressure signals for optional Lean parallelism.

Do not infer spare capacity from the host's CPU count, or from memory.max
alone. A service may be constrained by its ancestors or an affinity mask.
"""

from math import isfinite
import os
from pathlib import Path
import threading
from time import monotonic

_MIB = 1 << 20


def _number(value):
    if not value.isascii() or not value.isdecimal():
        raise ValueError("invalid counter")
    return int(value)


def _fields(file):
    rows = [row.split() for row in file.read_text().splitlines()]
    result = {key: items for key, *items in rows}
    if len(result) != len(rows):
        raise ValueError("duplicate key")
    return result


def _psi(file):
    rows = _fields(file)

    def avg(key):
        (raw,) = [item[6:] for item in rows[key] if item.startswith("avg10=")]
        value = float(raw)
        if not isfinite(value) or not 0 <= value <= 100:
            raise ValueError("invalid pressure")
        return value

    some, full = avg("some"), avg("full")
    if full >= 1 or some >= 5:
        return 4
    return 2 if some >= 0.5 or full >= 0.1 else 1


def _headroom(available, total):
    if total <= 0 or available <= min(2 * 1024 * _MIB, total // 8) or 10 * available <= total:
        return 4
    if available < 6 * 1024 * _MIB or 4 * available < total:
        return 2
    return 1


def _groups(proc, root):
    (scope,) = [
        line[3:] for line in (proc / "self/cgroup").read_text().splitlines() if line.startswith("0::")
    ]
    path = Path(scope)
    if path.anchor != "/" or ".." in path.parts or len(path.parts) > 64:
        raise ValueError("unusable cgroup")
    group = root / path.relative_to("/")
    while True:
        # The host root has no memory.max. A mounted namespace root can
        # instead expose a real limit and must then be included.
        if group == root and not (group / "memory.max").exists() and path != Path("/"):
            return
        yield group
        if group == root:
            return
        group = group.parent


class Tracker:
    def __init__(self):
        self.lock = threading.Lock()
        self.previous = None
        self.cooldown = 0
        self.peak = 0

    def read(self, details, *, proc=Path("/proc"), root=Path("/sys/fs/cgroup")):
        try:
            with self.lock:
                return self._read(proc, root, details)
        except (OSError, AttributeError, TypeError, ValueError, KeyError, IndexError, OverflowError):
            # No valid sample means no new loan, even when the host is idle.
            return None, None

    def _read(self, proc, root, details):
        mem = _fields(proc / "meminfo")
        total, free = (mem[k] for k in ("MemTotal:", "MemAvailable:"))
        if total[1:] != ["kB"] or free[1:] != ["kB"]:
            raise ValueError("unknown memory units")
        total, free = _number(total[0]) * 1024, _number(free[0]) * 1024
        if not 0 <= free <= total or not total:
            raise ValueError("inconsistent memory sizes")
        level = max(_psi(proc / "pressure/memory"), _headroom(free, total))
        swap = _number(_fields(proc / "vmstat")["pswpout"][0])
        cpus = len(os.sched_getaffinity(0))
        if not cpus:
            raise ValueError("unknown affinity")
        counters = []
        used = None
        for group in _groups(proc, root):
            quota, period = (group / "cpu.max").read_text().split()
            period = _number(period)
            if not period:
                raise ValueError("invalid quota period")
            if quota != "max":
                cpus = min(cpus, max(1, _number(quota) // period))
            current = _number((group / "memory.current").read_text().strip())
            if used is None:
                used = current
            for field in ("memory.max", "memory.high"):
                bound = (group / field).read_text().strip()
                if bound != "max":
                    limit = _number(bound)
                    free = min(free, max(0, limit - current))
                    level = max(level, _headroom(limit - current, limit))
            level = max(level, _psi(group / "memory.pressure"))
            events = _fields(group / "memory.events")
            signal = [_number(events[key][0]) for key in ("high", "max", "oom", "oom_kill")]
            swapped = _number((group / "memory.swap.current").read_text().strip())
            counters.append((group, signal, swapped))
        now = monotonic()
        if self.previous:
            old_swap, previous = self.previous
            if old_swap != swap:
                self.cooldown = max(self.cooldown, now + 15)
            if [v[0] for v in counters] != [v[0] for v in previous]:
                self.cooldown = max(self.cooldown, now + 15)
            for (_, new, sw), (_, old, before) in zip(counters, previous):
                if new != old or sw > before:
                    self.cooldown = max(self.cooldown, now + 30)
                    if new[1:] != old[1:]:
                        level = 4
        elif any(any(row[1]) for row in counters):
            self.cooldown = now + 30
        self.previous = swap, counters
        if now < self.cooldown:
            level = max(level, 2)
        self.peak = max(self.peak, used)
        if details is not None:
            details.update(
                cpu_capacity=cpus,
                headroom_mib=free // _MIB,
                observed_peak_mib=self.peak // _MIB,
                auto_cap=min(4, 1 if cpus < 2 else max(2, cpus // 2), max(1, free // (4 * 1024 * _MIB))),
            )
        return level, swap


sample = Tracker().read
