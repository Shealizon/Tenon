"""Permanent API secrets. The connection store contains opaque references only."""

import atexit
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import socket
import select
import struct
import subprocess
import sys
import tempfile
import threading
import time

from .codex import CredentialError
from .state import RunError

_DENIED, _MISSING, _UNAVAILABLE, _TIMEOUT = CredentialError.MESSAGES
_NAME = "Tenon Credentials"
_ID = "io.github.shealizon.tenon.credentials"
_ROOT = Path(__file__).resolve().parent
_ENV = {"PATH": "/usr/bin:/bin:/usr/sbin:/sbin", "HOME": str(Path.home())}
_lock = threading.Lock()
_sessions = {}
_denials = {}


def _run(*argv):
    subprocess.run(
        argv,
        env=_ENV,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        check=True,
        timeout=60,
    )


def build(target, *, identity="-"):
    """Used both by the desktop packager and by standalone CLI installations."""
    if identity != "-" and not re.fullmatch(r"[A-Fa-f0-9]{40}", identity):
        raise ValueError("Expected the Developer ID Application certificate fingerprint")
    target = Path(target)
    target.parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        binary = Path(tmp) / _NAME
        _run(
            "/usr/bin/clang",
            "-mmacosx-version-min=11.0",
            "-Os",
            "-fobjc-arc",
            "-Wno-deprecated-declarations",
            "-framework",
            "Foundation",
            "-framework",
            "Security",
            "-lcurl",
            "-o",
            binary,
            _ROOT / "credential_service.m",
        )
        _run(
            "/usr/bin/codesign",
            "--force",
            "--sign",
            identity,
            "--options",
            "runtime",
            "--identifier",
            _ID,
            "--timestamp=none" if identity == "-" else "--timestamp",
            binary,
        )
        if identity != "-":
            _run(
                "/usr/bin/codesign",
                "--verify",
                "--strict",
                "-R",
                f'=identifier "{_ID}" and anchor apple generic and certificate leaf[field.1.2.840.113635.100.6.1.13] exists',
                binary,
            )
        binary.chmod(0o700)
        binary.replace(target)


def _binary():
    import fcntl

    runtime = Path(sys.executable).resolve().parent.parent
    if runtime.parts[-3:] == ("Contents", "Resources", "runtime"):
        binary = runtime.parents[1] / "Helpers" / _NAME
    else:
        digest = hashlib.sha256()
        for name in ("credential_service.m", "credential_http.inc"):
            digest.update((_ROOT / name).read_bytes())
        folder = Path.home() / "Library/Caches/Tenon" / digest.hexdigest()
        folder.mkdir(parents=True, mode=0o700, exist_ok=True)
        stat = folder.lstat()
        if folder.is_symlink() or stat.st_uid != os.getuid() or stat.st_mode & 0o077:
            raise RunError(_UNAVAILABLE)
        binary = folder / _NAME
        with (folder / ".build.lock").open("ab") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            if not binary.exists():
                build(binary)
    if binary.is_symlink() or not binary.is_file() or binary.stat().st_mode & 0o022:
        raise RunError(_UNAVAILABLE)
    _run("/usr/bin/codesign", "--verify", "--strict", "-R", f'=identifier "{_ID}"', binary)
    return binary


class Handle:
    def __init__(self, process, channel, version):
        self.process, self.channel, self.version = process, channel, version
        self.expires = time.monotonic() + 300
        # Reap on idle expiry even when this parent remains open for days.
        threading.Thread(target=process.wait, daemon=True).start()

    def valid(self, meta):
        return (
            self.version == os.fstat(meta.fileno()).st_ino
            and time.monotonic() < self.expires
            and not select.select([self.channel], [], [], 0)[0]
        )

    def connect(self, path, timeout, session):
        if path not in ("/models", "/usage", "/chat/completions"):
            raise ValueError()
        local, remote = socket.socketpair()
        try:
            with remote:
                socket.send_fds(self.channel, [b"+"], [remote.fileno()])
            local.settimeout(timeout)
            local.sendall(
                json.dumps(dict(path=path, timeout=timeout, session=session or "")).encode() + b"\n"
            )
            return local
        except OSError:
            local.close()
            raise CredentialError() from None

    def close(self):
        self.channel.close()


def invalidate(ref=None):
    with _lock:
        for name in list(_denials):
            if ref is None or name[0] == ref:
                _denials.pop(name)
        for name in list(_sessions):
            if ref is None or name[0] == ref:
                _sessions.pop(name).close()


atexit.register(invalidate)


def _start(req, meta):
    options = {}
    if meta:
        req["lease"] = meta.fileno()
        options["pass_fds"] = (meta.fileno(),)
    payload = json.dumps(req).encode()
    binary = _binary()
    channel, child = socket.socketpair()
    proc = None
    try:
        with child:
            proc = subprocess.Popen(
                [binary],
                stdin=child,
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                env=_ENV,
                **options,
            )
        channel.settimeout(135 if req["op"] == "authorize" else 10)
        channel.sendall(struct.pack("!I", len(payload)) + payload)
        status = channel.recv(1)
        if status == b"Y" and meta:
            handle = Handle(proc, channel, os.fstat(meta.fileno()).st_ino)
            proc = channel = None
            return handle
        if status == b"Y" or (status == b"M" and req["op"] == "delete"):
            return None
        if status == b"M":
            raise RunError(_MISSING)
        if status != b"N":
            raise RunError(_UNAVAILABLE)
        raise RunError(
            {"set": "无法保存 API 密钥，请检查钥匙串", "delete": "无法删除旧密钥，请重新授权后重试"}.get(
                req["op"], _DENIED
            )
        )
    finally:
        if channel:
            channel.close()
        if proc:
            try:
                proc.wait(timeout=0.3)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def _check_current(meta, ref, config):
    if not any(
        row.get("storage", "system") == "system"
        and not row.get("revoked")
        and row.get("key_id") == ref
        and all(row.get(k) == config[k] for k in ("id", "base_url", "provider"))
        for row in json.load(meta)["connections"]
    ):
        raise RunError(_MISSING)


def _keychain(ref, op, key, config, home):
    req = dict(ref=ref, op=op, base=config["base_url"], go=config["provider"] == "opencode-go")
    if key:
        req["key"] = key
    try:
        if op != "get":
            return _start(req, None)
        name = (ref, config["id"], req["base"], config["provider"], Path(home).resolve())
        with _lock, (Path(home) / "connections.json").open("rb") as meta:
            old = _sessions.get(name)
            if old and old.valid(meta):
                return old
            if old:
                _sessions.pop(name).close()
            _check_current(meta, ref, config)
            # Coalesce a burst of failed acquisitions too. An explicit authorization
            # or a new key bypasses this guard immediately.
            denial = _denials.get(name)
            if denial and time.monotonic() < denial[0]:
                raise RunError(denial[1])
            try:
                handle = _start(req, meta)
            except RunError as exc:
                if str(exc) in (_DENIED, _MISSING):
                    _denials[name] = (time.monotonic() + 2, str(exc))
                raise
            _denials.pop(name, None)
            _sessions[name] = handle
            return handle
    except (TimeoutError, socket.timeout):
        raise RunError(_TIMEOUT) from None
    except (OSError, subprocess.SubprocessError, KeyError, ValueError, TypeError, AttributeError):
        raise RunError(_UNAVAILABLE) from None


def _linux(ref, op, key, binding):
    # search never asks Secret Service to unlock items unless explicitly requested.
    executable = shutil.which("secret-tool", path="/usr/bin:/bin:/usr/local/bin")
    if not executable:
        raise RunError("未安装 secret-tool，请安装 libsecret-tools 或改用仅本次使用")
    attrs = ["application", "tenon", "connection", ref]
    prefix = f"Tenon/1 {binding} "

    def run(*args, value=None):
        return subprocess.run(
            [executable, *args, *attrs],
            input=value,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            encoding="utf-8",
            timeout=30,
            check=True,
        ).stdout

    try:
        if op == "delete":
            try:
                run("clear")
            except subprocess.CalledProcessError as exc:
                # clear also exits 1 if the user already erased the item. A
                # locked item still has attributes, so only accept an empty search.
                if exc.returncode != 1 or run("search", "--all").strip():
                    raise
            return
        if op == "set":
            run("store", "--label=Tenon API", value=prefix + key)
            return
        output = run("search", "--unlock") if op == "authorize" else run("search")
        if not output.strip():
            raise RunError(_MISSING)
        values = re.findall(r"^secret = (.+)$", output, re.M)
        if len(values) != 1:
            raise RunError(_DENIED)
        value = values[0]
        if value.startswith(prefix):
            return value[len(prefix) :]
        # Previously stored keys were a single printable token with no binding.
        # Bind them only at explicit authorization, never from a background job.
        if op == "authorize" and re.fullmatch(r"[!-~]{1,4096}", value):
            run("store", "--label=Tenon API", value=prefix + value)
            return value
        raise RunError(_DENIED)
    except subprocess.CalledProcessError:
        raise RunError("无法访问 Secret Service，请解锁密钥环或改用仅本次使用") from None


def access(ref, op, key, config, home):
    if not isinstance(ref, str) or not re.fullmatch("[0-9a-f]{32}", ref):
        raise RunError("凭据请求无效")
    if op == "set" and (not isinstance(key, str) or not re.fullmatch(r"[!-~]{1,4096}", key)):
        raise RunError("API Key 格式无效")
    if op not in {"set", "get", "check", "authorize", "delete"}:
        raise RunError("凭据请求无效")
    if sys.platform == "darwin":
        return _keychain(ref, op, key, config, home)
    try:
        # Destination comes from validated config. Never dispatch a saved key to a
        # new destination just because someone edited the local connection file.
        if op == "get":
            with (Path(home) / "connections.json").open("rb") as meta:
                _check_current(meta, ref, config)
        destination = [config["id"], config["provider"], config["base_url"]]
        binding = hashlib.sha256(json.dumps(destination).encode()).hexdigest()
        if sys.platform == "win32":
            from . import wincred

            value = wincred.access(f"Tenon/API/{ref}/{binding}", op, key)
        elif sys.platform.startswith("linux"):
            value = _linux(ref, op, key, binding)
        else:
            raise RunError(_UNAVAILABLE)
        if op in {"get", "authorize", "check"}:
            if not isinstance(value, str) or not re.fullmatch(r"[!-~]{1,4096}", value):
                raise RunError(_MISSING)
            if op == "get":
                return value
    except subprocess.TimeoutExpired:
        raise RunError(_TIMEOUT) from None
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        raise RunError(_UNAVAILABLE) from None
