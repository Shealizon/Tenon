"""Supplement an otherwise opaque Lean failure. Never produce proof evidence."""

import json
import os
from pathlib import Path
import selectors
import shutil
import subprocess
import tempfile
from time import monotonic

from tenon.kernel_gate import (
    HEARTBEAT_FLAG,
    HEARTBEAT_RETRY,
    heartbeat_limit,
    memory_pressure,
    resource_failure,
)
from tenon.portable import kill_tree
from .declarations import ProofError, reject_commands
from .proof import _package_dir, git_packages
from .state import RunError


_LIMIT = 2 * 1024 * 1024
_GIT = Path("/Library/Developer/CommandLineTools/usr/bin/git")


def masked(check):
    if check.get("ok") is not False or check.get("error"):
        return False
    errors = [d for d in check.get("diagnostics", ()) if d.get("severity") == "error"]
    return bool(errors) and all(heartbeat_limit(d.get("message", "")) == 200000 for d in errors)


def _command(root):
    # Use Lake's own import order, without trusting a supplied search path or
    # downloading via an Elan shim. No fallback to an unsandboxed subprocess.
    from .preset_audit import _policy, _toolchain

    tool = _toolchain((root / "lean-toolchain").read_text(encoding="utf-8").strip())
    lake, lean = tool / "bin/lake", tool / "bin/lean"
    active = shutil.which("lake")
    elan = shutil.which("elan")
    if lake.resolve(strict=True) != lake or not active:
        raise ValueError
    if not os.path.samefile(active, lake) and not (elan and os.path.samefile(active, elan)):
        raise ValueError
    cache, packages = git_packages(root)
    mounts = [_package_dir(cache, name, mounted=True) for name in packages]
    if any(not (m / ".git").is_dir() for m in mounts):
        raise ValueError
    paths = [tool, root, *(m for m in mounts if not m.is_relative_to(root))]
    policy = _policy(paths, lake, None)
    policy += f'(allow process-fork)(allow process-exec (literal "{lean}"))'
    policy += '(allow file-write* (literal "/dev/null"))'
    env = dict(PATH=str(tool / "bin"), HOME=str(root), LANG="en_US.UTF-8", LEAN_NUM_THREADS="1")
    if packages:
        # Lake inspects pinned checkouts. Neither the sandbox nor Git allows
        # transport, working tree changes, hooks or credential helpers.
        if _GIT.resolve(strict=True) != _GIT:
            raise ValueError
        policy += f'(allow process-exec file-read* file-map-executable (literal "{_GIT}"))'
        policy += '(allow file-read-metadata (subpath "/Library/Developer/CommandLineTools"))'
        env.update(
            PATH=env["PATH"] + os.pathsep + str(_GIT.parent),
            GIT_CONFIG_NOSYSTEM="1",
            GIT_CONFIG_GLOBAL=os.devnull,
            GIT_OPTIONAL_LOCKS="0",
            GIT_ALLOW_PROTOCOL="",
            GIT_TERMINAL_PROMPT="0",
            GIT_NO_LAZY_FETCH="1",
        )
    cmd = ["/usr/bin/sandbox-exec", "-p", policy, str(lake), "--no-cache", "--no-build", "env"]
    return [*cmd, str(lean), "-j1", HEARTBEAT_FLAG, "--json", "--stdin"], env


class _Stop(Exception):
    pass


def _run(root, source, poll):
    cmd, env = _command(root)
    with tempfile.TemporaryFile() as data:
        data.write(source.encode("utf-8"))
        data.seek(0)
        poll()
        from tenon.host_resources import reserve

        with reserve("lean", cancelled=poll), subprocess.Popen(
            cmd,
            cwd=root,
            env=env,
            stdin=data,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            start_new_session=True,
        ) as proc:
            try:
                out, err = bytearray(), bytearray()
                with selectors.DefaultSelector() as pipes:
                    pipes.register(proc.stdout, selectors.EVENT_READ, out)
                    pipes.register(proc.stderr, selectors.EVENT_READ, err)
                    while pipes.get_map():
                        poll()
                        for key, _ in pipes.select(0.15):
                            chunk = os.read(key.fd, 65536)
                            if not chunk:
                                pipes.unregister(key.fd)
                            key.data.extend(chunk)
                            if len(out) + len(err) > _LIMIT:
                                raise _Stop("output_limit")
                while proc.poll() is None:
                    poll()
                    try:
                        proc.wait(timeout=0.1)
                    except subprocess.TimeoutExpired:
                        continue
            finally:
                if proc.poll() is None:
                    kill_tree(proc)
            poll()
            if resource_failure(proc.returncode, err.decode(errors="replace")):
                raise _Stop("resource")
            return proc.returncode, out.decode("utf-8")


def _errors(text, raw):
    lines = text.split("\n")

    def point(pos):
        line, col = pos["line"], pos["column"]
        if type(line) is not int or type(col) is not int or not 1 <= line <= len(lines):
            raise ValueError
        if not 0 <= col <= len(lines[line - 1]):
            raise ValueError
        return line, col + 1

    rows = []
    for record in raw.splitlines():
        item = json.loads(record)
        if not isinstance(item, dict) or item.get("severity") not in ("warning", "information", "error"):
            raise ValueError
        if item["severity"] != "error" or item.get("isSilent"):
            continue
        if item["fileName"] != "<stdin>" or not isinstance(item["data"], str):
            raise ValueError
        line, col = point(item["pos"])
        end, last = point(item.get("endPos") or item["pos"])
        # Import resolution failed, so no statement was diagnosed.
        if lines[line - 1].lstrip().startswith(("import ", "public import ", "private import ")):
            raise ValueError
        if (end, last) < (line, col) or not item["data"].strip():
            raise ValueError
        rows.append(
            dict(severity="error", line=line, column=col, end_line=end, end_column=last, message=item["data"])
        )
    return rows


def diagnose(root, text, deadline, cancelled):
    """Run inside the caller's existing Lean slot and remaining time allowance."""
    start = monotonic()
    deadline = min(deadline, start + 300)
    sample = start

    def poll():
        nonlocal sample
        if monotonic() >= deadline:
            raise _Stop("deadline")
        if cancelled():
            raise _Stop("interrupted")
        if monotonic() >= sample:
            if memory_pressure()[0] in (2, 4):
                raise _Stop("resource")
            sample = monotonic() + 3

    report = dict(diagnostic_only=True, limit=HEARTBEAT_RETRY)
    try:
        reject_commands(text)
        poll()
        code, raw = _run(root, text, poll)
        poll()
        if code not in (0, 1):
            raise _Stop("unavailable")
        rows = _errors(text, raw)
        if bool(code) != bool(rows):
            raise _Stop("unavailable")
        timeouts = sum(heartbeat_limit(d["message"]) is not None for d in rows)
        report.update(
            status="errors" if rows else "no_errors",
            diagnostics=rows,
            other_errors=len(rows) - timeouts,
            timeouts=timeouts,
        )
    except _Stop as exc:
        report["status"] = str(exc)
    except (OSError, ValueError, TypeError, KeyError, ProofError, RunError, subprocess.SubprocessError):
        report["status"] = "unavailable"
    report["duration_ms"] = round(1000 * (monotonic() - start))
    return report
