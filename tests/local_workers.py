"""Run detached workers with local mocks for model and kernel unit tests only."""

import os
import threading


def spawn(entry, payload, *, pass_fds, key_home=None):
    (fd,) = pass_fds
    threading.Thread(target=entry, args=(dict(payload, fd=os.dup(fd)),), daemon=True).start()
    return os.getpid()
