"""Per-user admission for macOS. All workspaces of this build share one queue.

The OS owns liveness. Only anonymous tickets, their file locks and two limits
are shared. A supervisor never holds the mutex across a wait, a callback, a
project transaction or the work itself.
"""

from contextlib import contextmanager, suppress
import ctypes
import errno
import json
import os
from pathlib import Path
import re
import secrets
import stat
import sys
import threading
import time

from .portable import file_lock, open_local, private, private_dir, write_private


ENABLED = sys.platform == "darwin"
MAX_MODELS = 16
_LEGACY_MODELS = 8
_DEFAULT = {"lean": 0, "model": 4, "revision": "initial"}
_TICKET = re.compile(r"[0-9]{20}-[0-9a-f]{16}\.(setup|lean|model)\.(wait|busy)")
_HOLD = threading.local()
_GIB = 1 << 30
_RAMP = 2.0


class Unavailable(OSError):
    """Resource failure, never proof evidence."""


def resource_error(exc):
    """Treat local exhaustion as an infrastructure failure, never a verdict."""
    return isinstance(exc, (Unavailable, MemoryError)) or (
        isinstance(exc, OSError) and exc.errno in (errno.EMFILE, errno.ENFILE, errno.ENOMEM)
    )


def _root():
    return Path.home() / ".local" / "state" / "tenon-host-v1"


def _read_counter(key):
    value = ctypes.c_uint64()
    length = ctypes.c_size_t(ctypes.sizeof(value))
    try:
        sysctl = ctypes.CDLL(None).sysctlbyname
        if sysctl(key.encode("ascii"), ctypes.byref(value), ctypes.byref(length), None, 0) == 0:
            if length.value in (4, 8):
                return value.value
    except (AttributeError, OSError):
        pass
    return None


def _process_files():
    """Observe this process, without changing soft or kernel limits."""
    try:
        import resource

        soft = resource.getrlimit(resource.RLIMIT_NOFILE)[0]
        system = _read_counter("kern.maxfilesperproc")
        ceiling = min(n for n in (soft, system) if n and n > 0)
        return max(0, ceiling - len(os.listdir("/dev/fd"))), ceiling
    except OSError as exc:
        if exc.errno in (errno.EMFILE, errno.ENFILE):
            return 0, 1
    except (ImportError, ValueError):
        pass
    return None, None


def _swap():
    # xsw_usage in sys/sysctl.h. No shell or extra sampler process.
    values = (ctypes.c_uint64 * 4)()
    size = ctypes.c_size_t(ctypes.sizeof(values))
    try:
        if not ctypes.CDLL(None).sysctlbyname(b"vm.swapusage", values, ctypes.byref(size), None, 0):
            if size.value == ctypes.sizeof(values) and values[2] <= values[0]:
                return values[2], values[0]
    except (OSError, AttributeError):
        pass
    return None, None


def _headroom():
    # Approximation only. File-backed pages may be reclaimed, speculative
    # pages can occur in both counts. Pressure always takes precedence.
    pages = _read_counter("vm.page_free_count")
    external = _read_counter("vm.page_pageable_external_count")
    overlap = _read_counter("vm.page_speculative_count")
    size = _read_counter("hw.pagesize")
    if size and None not in (pages, external, overlap):
        return max(0, pages + external - overlap) * size


def _sample():
    # An allocated vnode may be idle and reusable. Never infer exhaustion
    # from num_vnodes == maxvnodes. Include dead and unallocated nodes.
    total, used = _read_counter("kern.maxfiles"), _read_counter("kern.num_files")
    nodes, allocated = _read_counter("kern.maxvnodes"), _read_counter("kern.num_vnodes")
    free, dead = _read_counter("kern.free_vnodes"), _read_counter("vfs.vnstats.num_dead_vnodes")
    available = None
    if nodes and allocated is not None and free is not None:
        available = max(0, nodes - allocated) + free + (dead or 0)
    swap_used, swap_total = _swap()
    return dict(
        headroom=_headroom(),
        swap_used=swap_used,
        swap_total=swap_total,
        memory=_read_counter("hw.memsize"),
        pressure=_read_counter("kern.memorystatus_vm_pressure_level"),
        files=total - used if total and used is not None else None,
        total=total,
        nodes=available,
        node_total=nodes,
    )


def limits(config, sample):
    # Reserve room for the desktop and Lake children. The cap is an upper
    # bound on independent Tenon jobs, not a hard RAM or OS process limit.
    gib = (sample["memory"] or 0) // _GIB
    lean = min(config["lean"] or 8, max(1, (gib - 8) // 6))
    model = config["model"]
    reason = "normal" if gib else "unknown"
    if not gib:
        model = min(2, model)
    for field, maximum, reserve in (("files", "total", 8192), ("nodes", "node_total", 32768)):
        free, total = sample[field], sample[maximum]
        if free is None or not total:
            lean, model, reason = 1, min(2, model), "unknown"
            continue
        floor = min(total // 4, max(total // 10, reserve))
        if free < floor:
            return 0, 0, field
        if free < 2 * floor:
            lean, model, reason = 1, min(2, model), field
    # macOS grows its swap files on demand. High historical swap usage
    # alone is not a reason to stall a machine with room to run.
    if "headroom" in sample:
        headroom, swap, total = (sample.get(k) for k in ("headroom", "swap_used", "swap_total"))
        if None in (headroom, swap, total):
            lean, model, reason = 1, min(model, 2), "unknown"
        else:
            reserve = min(2 * _GIB, max(_GIB // 2, (sample["memory"] or 0) // 16))
            tight = swap >= _GIB and total and swap * 10 >= total * 9
            if headroom < reserve and (sample["pressure"] == 2 or tight):
                return 0, 0, "memory"
            if headroom < reserve * 2 or (tight and headroom < reserve * 3):
                lean, model, reason = 1, min(model, 2), "memory"
    if sample["pressure"] == 4:
        return 0, 0, "memory"
    if sample["pressure"] != 1:
        return 1, min(2, model), "memory" if sample["pressure"] == 2 else "unknown"
    return lean, model, reason


def _checked(path, flags):
    fd = open_local(path, flags)
    try:
        info = os.fstat(fd)
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or not private(fd, info):
            raise Unavailable("本机资源队列文件不可用")
        return fd
    except BaseException:
        os.close(fd)
        raise


@contextmanager
def _guard():
    folder = _root()
    private_dir(folder, parents=True)
    if folder.is_symlink() or not private(folder) or folder.resolve() != folder:
        raise Unavailable("本机资源队列目录不可用")
    fd = _checked(folder / ".lock", os.O_CREAT | os.O_RDWR)
    try:
        end = time.monotonic() + 3
        while True:
            try:
                file_lock(fd, blocking=False)
                break
            except BlockingIOError:
                if time.monotonic() >= end:
                    raise Unavailable("本机资源队列忙，请稍后重试") from None
                time.sleep(0.015)
        yield folder, fd
    finally:
        os.close(fd)


def _validate(data, *, max_models=MAX_MODELS):
    if (
        not isinstance(data, dict)
        or data.keys() != {"lean", "model", "revision"}
        or type(data["lean"]) is not int
        or not 0 <= data["lean"] <= 8
        or type(data["model"]) is not int
        or not 1 <= data["model"] <= max_models
        or not isinstance(data["revision"], str)
        or not re.fullmatch(r"initial|[0-9a-f]{32}", data["revision"])
    ):
        raise ValueError("本机资源上限无效")
    return data


def _read_limits(path, max_models):
    fd = _checked(path, os.O_RDONLY)
    try:
        raw = os.read(fd, 1025)
        if len(raw) > 1024:
            raise ValueError("本机资源上限无效")
        return _validate(json.loads(raw), max_models=max_models)
    finally:
        os.close(fd)


def _extension(folder, config):
    # The revision is validated before it is used as a file name.
    return folder / f"models-{config['revision']}.json"


def _settings(folder):
    # Older and rolled-back workers reject the entire record above 8,
    # even for Lean jobs. Keep their view valid and conservative. A save
    # by an older client changes the revision and retires the extension.
    try:
        base = _read_limits(folder / "limits.json", _LEGACY_MODELS)
    except FileNotFoundError:
        return _DEFAULT.copy()
    if base["model"] != _LEGACY_MODELS or base["revision"] == "initial":
        return base
    try:
        full = _read_limits(_extension(folder, base), MAX_MODELS)
    except FileNotFoundError:
        return base
    if full["model"] <= _LEGACY_MODELS or dict(full, model=_LEGACY_MODELS) != base:
        raise ValueError("本机资源上限无效")
    return full


def _save(folder, old, new):
    # Under the same queue lock, publish the compatible view last. A
    # partial update never activates an uncommitted or a stale maximum.
    base = dict(new, model=min(new["model"], _LEGACY_MODELS))
    if new != base:
        write_private(_extension(folder, new), json.dumps(new).encode())
    write_private(folder / "limits.json", json.dumps(base).encode())
    if old["model"] > _LEGACY_MODELS:
        with suppress(OSError):
            _extension(folder, old).unlink()


def _live(folder):
    # Every state transition happens under _guard. A leftover unlocked file
    # is a dead ticket, even after PID recycling or an unclean logout.
    running, waiting = [], []
    for path in sorted(folder.iterdir()):
        match = _TICKET.fullmatch(path.name)
        if not match:
            continue
        try:
            fd = _checked(path, os.O_RDWR)
        except FileNotFoundError:
            continue  # owner just finished
        try:
            try:
                file_lock(fd, blocking=False)
            except BlockingIOError:
                (running if match[2] == "busy" else waiting).append((path, match[1]))
            else:
                path.unlink()
        finally:
            os.close(fd)
    return running, waiting


def _count(rows, pool):
    return sum((kind == "model") == (pool == "model") for _, kind in rows)


def _capacity(fd, config):
    """Share a cooldown with all queue readers, including newly started processes.

    Store only the last constrained caps and the start of recovery in the
    already locked file. A short/torn record can only slow down admission.
    """
    lean, model, reason = limits(config, _sample())
    raw = os.read(fd, 96)
    marker = b""
    if _RAMP and (raw or reason != "normal"):
        now = time.monotonic_ns()
        try:
            a, b, start = map(int, raw.split()) if raw else (lean, model, 0)
            if not (0 <= a <= 1 and 0 <= b <= 2 and 0 <= start <= now):
                raise ValueError
        except ValueError:
            a = b = start = 0
        # Down immediately. One uncertain sample after a hard stop is
        # insufficient to reopen the queue. Sustained partial readings may
        # recover to the conservative cap instead of waiting indefinitely.
        if not (lean or model):
            marker = b"0 0 0"
        else:
            start = start or now
            steps = int((now - start) / (_RAMP * 1e9))
            if a + steps < lean or b + steps < model:
                lean, model = min(lean, a + steps), min(model, b + steps)
                if reason == "normal":
                    reason = "recovering"
                marker = f"{a} {b} {start}".encode()
            elif reason != "normal":
                marker = f"{lean} {model} 0".encode()
    if marker != raw:
        os.lseek(fd, 0, os.SEEK_SET)
        if marker and os.write(fd, marker) != len(marker):
            raise Unavailable("本机资源队列不可用")
        os.ftruncate(fd, len(marker))
    # A local shortage should not freeze every other process on the Mac.
    free, ceiling = _process_files()
    if not lean and not model:
        return lean, model, reason
    if free is None:
        return min(lean, 1), min(model, 2), "unknown"
    floor = min(512, max(32, ceiling // 8))
    if free < floor:
        return 0, 0, "process"
    if free < floor * 2:
        return min(1, lean), min(1, model), "process"
    return lean, model, reason


def status(update=None):
    if not ENABLED:
        return {"supported": False}
    with _guard() as (folder, lock):
        config = _settings(folder)
        running, waiting = _live(folder)
        if update is not None:
            if _validate(update)["revision"] != config["revision"]:
                raise ValueError("本机资源上限已更改，请重新打开设置")
            updated = dict(update, revision=secrets.token_hex(16))
            _save(folder, config, updated)
            config = updated
        lean, model, reason = _capacity(lock, config)
        return dict(
            supported=True,
            model_max=MAX_MODELS,
            **config,
            lean_limit=lean,
            model_limit=model,
            reason=reason,
            active={k: _count(running, k) for k in ("lean", "model")},
            waiting={k: _count(waiting, k) for k in ("lean", "model")},
            preparing=sum(kind == "setup" for _, kind in running),
        )


def _ready(path, kind, running, waiting, cap):
    if not cap or _count(running, kind) >= cap:
        return False
    # Independent model and Lean queues. A pending environment copy can
    # block another copy, but should not waste a free proof slot.
    heavy = any(k == "setup" for _, k in running)
    if kind == "setup" and heavy:
        return False
    for other, k in waiting:
        if other == path:
            break
        if (kind == "model") == (k == "model") and not (k == "setup" and heavy):
            return False
    if kind != "model":
        for other, k in running:
            if k != "model" and time.monotonic_ns() - int(other.name[:20]) < _RAMP * 1e9:
                return False
    return True


class Permit:
    def __init__(self, kind):
        self.kind = kind
        self.fd = self.path = None

    def close(self):
        if self.fd is not None:
            # A crash at either step leaves no live claim. An unlocked stale
            # file is collected by the next queue scan.
            try:
                with suppress(OSError), _guard():
                    if os.path.samestat(os.fstat(self.fd), self.path.lstat()):
                        self.path.unlink()
            finally:
                os.close(self.fd)
                self.fd = None

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


def _name(kind, state):
    return f"{time.monotonic_ns():020d}-{secrets.token_hex(8)}.{kind}.{state}"


def acquire(kind, *, cancelled=None, on_wait=None, timeout=1800, background=False):
    if kind not in ("setup", "lean", "model"):
        raise ValueError("Unknown resource")
    ticket = Permit(kind)
    if not ENABLED:
        return ticket
    end = time.monotonic() + timeout
    try:
        while True:
            if cancelled and cancelled():
                raise Unavailable("已取消等待本机资源")
            with _guard() as (folder, lock):
                if ticket.fd is None:
                    path = folder / _name(kind, "wait")
                    ticket.fd = _checked(path, os.O_CREAT | os.O_EXCL | os.O_RDWR)
                    ticket.path = path
                    file_lock(ticket.fd, blocking=False)
                running, waiting = _live(folder)
                lean, model, reason = _capacity(lock, _settings(folder))
                if background and (running or len(waiting) != 1 or reason != "normal"):
                    raise Unavailable("本机繁忙，暂缓预热")
                if reason == "process" and not lean and not model:
                    # Never head-of-line block other processes on a local limit.
                    raise Unavailable("当前进程文件余量不足，请释放资源后重试")
                if _ready(ticket.path, kind, running, waiting, model if kind == "model" else lean):
                    dest = folder / _name(kind, "busy")
                    ticket.path.rename(dest)
                    ticket.path = dest
                    return ticket
            if on_wait:
                on_wait(reason)
                on_wait = None
            if time.monotonic() >= end:
                raise Unavailable("本机资源仍在占用，请稍后重试")
            time.sleep(0.20)
    except BaseException as exc:
        ticket.close()
        if not isinstance(exc, Unavailable) and resource_error(exc):
            raise Unavailable("系统文件或内存资源不足，请稍后重试") from None
        raise


@contextmanager
def reserve(kind, **options):
    """A synchronous nested import uses its enclosing setup permit."""
    pool = "model" if kind == "model" else "lean"
    if not ENABLED or getattr(_HOLD, pool, False):
        yield
        return
    with acquire(kind, **options):
        setattr(_HOLD, pool, True)
        try:
            yield
        finally:
            setattr(_HOLD, pool, False)
