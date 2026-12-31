"""Share Lake's environment discovery, never a Lean process or a proof result."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from .host_resources import reserve

COMMAND = ["lake", "env", "lean", "--stdin"]
DIRECT = COMMAND[2:]
_FIELDS = """ELAN ELAN_HOME ELAN_TOOLCHAIN LAKE LAKE_HOME LAKE_CONFIG LAKE_PKG_URL_MAP
LAKE_NO_CACHE LAKE_CACHE_KEY LAKE_CACHE_ARTIFACT_ENDPOINT LAKE_CACHE_REVISION_ENDPOINT
LAKE_CACHE_SERVICE LEAN LEAN_SYSROOT LEAN_AR LEAN_CC LAKE_CACHE_DIR LAKE_ARTIFACT_CACHE
LAKE_RESTORE_ARTIFACTS LEAN_PATH LEAN_SRC_PATH LEAN_GITHASH PATH DYLD_LIBRARY_PATH
LD_LIBRARY_PATH""".split()
# Unknown changes to the inherited environment disable this optimization. Do not
# transmit the rest of the environment or put environment values in the journal.
_READ = """import os, sys, json, hashlib
fields = set(sys.argv[1:])
rest = {k:v for k,v in os.environ.items() if k not in fields}
print(json.dumps([hashlib.sha256(json.dumps(rest, sort_keys=True).encode()).hexdigest(),
                  {k:v for k,v in os.environ.items() if k in fields}]))
"""


def _stamp(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def _binary(path):
    f = Path(path)
    s = f.stat()
    return [str(f.resolve()), s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns]


class LakeEnv:
    """Per-delivery activation of a plain, pinned Lake workspace."""

    @classmethod
    def capture(cls, root):
        if sys.platform not in ("darwin", "linux"):
            return
        try:
            if (root / "lakefile.lean").exists() or any(
                not f.is_file() or f.is_symlink()
                for f in (root / n for n in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))
            ):
                return
            before = dict(os.environ)
            with reserve("lean"):
                p = subprocess.run(
                    ["lake", "env", sys.executable, "-I", "-S", "-c", _READ, *_FIELDS],
                    cwd=root,
                    env=before,
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    timeout=30,
                )
            if p.returncode or p.stderr or len(p.stdout) > 512 * 1024:
                return
            rest, delta = json.loads(p.stdout)
            env = {k: v for k, v in before.items() if k not in _FIELDS}
            if rest != _stamp(env) or not isinstance(delta, dict) or not delta.keys() <= set(_FIELDS):
                return
            if any(not isinstance(v, str) or "\0" in v for v in delta.values()):
                return
            if not delta.get("LEAN_PATH") or not delta.get("LEAN_GITHASH"):
                return
            env.update(delta)
            system = Path(env["LEAN_SYSROOT"])
            lean = Path(env["LEAN"])
            if (
                not system.is_absolute()
                or lean != system / "bin/lean"
                or str(lean) != shutil.which("lean", path=env["PATH"])
                or not os.access(lean, os.X_OK)
            ):
                return
            return cls(env, _stamp([delta, _binary(lean), _binary(env["LAKE"])]))
        except (OSError, ValueError, KeyError, TypeError, RecursionError, subprocess.TimeoutExpired):
            return

    def __init__(self, env, stamp):
        self.env = env
        self.stamp = stamp

    def matches(self, root):
        other = self.capture(root)
        return other is not None and other.stamp == self.stamp and other.env == self.env

    def evidence(self, source, key):
        stdin = hashlib.sha256(source.encode()).hexdigest()
        return dict(
            version=1, environment=self.stamp, binding=_stamp([COMMAND, DIRECT, self.stamp, stdin, key])
        )


def caller_command(op):
    """Require explicit, input-bound evidence for the split Lake/Lean launch."""
    if op.get("argv") == COMMAND:
        return True
    if op.get("argv") != DIRECT or not isinstance(op.get("caller_plan"), dict):
        return False
    activation = op["caller_plan"].get("activation")
    if not isinstance(activation, dict) or activation.get("version") != 1 or op.get("caller_batch"):
        return False
    env, stdin, key = activation.get("environment"), op.get("stdin_hash"), op.get("caller_key")
    return all(isinstance(x, str) and re.fullmatch("[0-9a-f]{64}", x) for x in (env, stdin, key)) and (
        activation.get("binding") == _stamp([COMMAND, DIRECT, env, stdin, key])
    )
