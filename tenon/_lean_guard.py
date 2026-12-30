"""One dedicated Linux child subreaper per Lean editor.

Lake may start file workers in separate sessions. The outer process group
is not a lifetime boundary. Never enumerate or signal unrelated processes.
"""

import ctypes
import os
import signal
import subprocess
import sys
from time import monotonic, sleep


def _drain():
    # This helper has exactly one job and one thread. After the parent exits
    # orphaned descendants come here, even if they used setsid(). Do not
    # reap between listing and signalling: a child PID cannot be reused.
    sent = set()
    deadline = monotonic() + 0.8
    while True:
        try:
            while os.waitpid(-1, os.WNOHANG)[0]:
                pass
        except ChildProcessError:
            return
        with open("/proc/thread-self/children", encoding="ascii") as f:
            children = [int(p) for p in f.read().split()]
        for child in children:
            sig = signal.SIGKILL if monotonic() >= deadline else signal.SIGTERM
            if (child, sig) in sent:
                continue
            try:
                os.kill(child, sig)
            except ProcessLookupError:
                pass
            sent.add((child, sig))
        sleep(0.015)


def supervise(owner, command):
    # PR_SET_CHILD_SUBREAPER. Fail before starting Lake if the kernel or
    # the /proc mount cannot provide the ownership boundary we require.
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(36, 1, 0, 0, 0):
        err = ctypes.get_errno()
        raise OSError(err, os.strerror(err))
    with open("/proc/thread-self/children", encoding="ascii") as f:
        if f.read().strip():
            raise RuntimeError("unexpected child before editor start")
    stopping = False

    def stop(*_):
        nonlocal stopping
        stopping = True

    for sig in (signal.SIGTERM, signal.SIGHUP, signal.SIGINT):
        signal.signal(sig, stop)
    if stopping or os.getppid() != owner:
        return 1
    child = subprocess.Popen(command)
    try:
        while not stopping and os.getppid() == owner:
            try:
                return child.wait(timeout=0.12)
            except subprocess.TimeoutExpired:
                pass
        return 1
    finally:
        _drain()
        child.poll()


if __name__ == "__main__":
    sys.exit(supervise(int(sys.argv[1]), sys.argv[2:]))

