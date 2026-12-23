"""Interactive loopback login. Codex alone talks to the identity provider."""

import hashlib
import os
from pathlib import Path
import re
import tempfile
import threading
import time
from urllib.parse import urlsplit
from uuid import uuid4

from tenon.portable import file_lock, private_dir, private_stage
from tenon.store import write
from .codex import Codex, CodexError, CodexTimeout, checked_profile, profile_path
from .connections import _read, is_api, public, route_guard
from .state import RunError


_lock = threading.Lock()
_pending = {}


def _check(home, version):
    state = _read(home)
    if type(version) is not int or state["version"] != version:
        raise RunError("模型设置已更新，请重新打开设置")
    return state


def _account_key(client, *, expected=()):
    """Keep only a digest of the ChatGPT identity reported by the login RPC."""
    info = client._rpc("account/read", dict(refreshToken=False))
    account = info.get("account") or {}
    if account.get("type") != "chatgpt":
        raise CodexError("授权未完成", "authentication")
    user = info.get("userId")
    email = account.get("email")
    if not user and not (isinstance(email, str) and email.strip()):
        return None
    workspace = (info.get("workspaceRouting") or {}).get("chatgptAccountId")
    identity = (f"id:{user}" if user else "email:" + email.strip().casefold()) + "\0"
    identity += f"id:{workspace}" if workspace else "name:" + (account.get("workspaceName") or "")
    key = hashlib.sha256(identity.encode()).hexdigest()
    if expected and key not in expected and isinstance(email, str) and email.strip():
        # Older CLIs reported only email and workspace name. Allow that exact
        # match for a catalog read inside the same profile, never to move a login.
        legacy = "email:" + email.strip().casefold() + "\0name:" + (account.get("workspaceName") or "")
        key = hashlib.sha256(legacy.encode()).hexdigest()
    if expected and key not in expected:
        raise CodexError("账号不匹配", "authentication")
    return key


def _legacy_key(home):
    """One-time check before replacing an unmapped managed login. Never read tokens."""
    from .startup import codex_path

    try:
        with (
            tempfile.TemporaryDirectory() as tmp,
            Codex(Path(tmp), executable=codex_path(None), timeout=4, home=home) as client,
        ):
            client._connect()
            return _account_key(client)
    except (CodexError, RunError, OSError, ValueError, AttributeError, TypeError):
        return None


def _install(home, version, source=None, *, account_key=None, models=None):
    # A server completing a stale OAuth flow must not override a new login
    # or switch accounts beneath a running project.
    with (home / ".connections.lock").open("ab") as fd, route_guard(home, switching=True):
        file_lock(fd)
        state = _check(home, version)
        prior = profile_path(home, state=state)
        state.pop("codex_models", None)
        state.pop("codex_recommended", None)
        histories = state.setdefault("codex_histories", {})
        if prior.name != "default" and prior.name not in histories.values():
            old_key = _legacy_key(home)
            if old_key:
                histories[old_key] = prior.name
        if source is None:
            state["codex_profile"] = "signed-out"
        else:
            src = source / "auth.json"
            if src.is_symlink() or not src.is_file() or not src.stat().st_size or src.stat().st_nlink != 1:
                raise RunError("Codex 未保存登录凭证，请重新登录")
            key = histories.setdefault(account_key, uuid4().hex) if account_key else uuid4().hex
            folder = profile_path(home, state={"codex_profile": key})
            private_dir(folder)
            src.chmod(0o600)
            state["codex_profile"] = key
            if models:
                state["codex_models"] = models
                state["codex_recommended"] = getattr(models, "recommended", None)
                # A shared OAuth session must not inherit unavailable role overrides.
                pinned = state["defaults"].get("model", "")
                if pinned and not pinned.startswith("api:"):
                    if pinned not in models:
                        state["defaults"] = {}
                    else:
                        roles = state["defaults"].get("roles", {})
                        state["defaults"]["roles"] = {k: v for k, v in roles.items() if v in models}
                        state["defaults"]["efforts"] = {
                            k: e
                            for k, e in state["defaults"].get("efforts", {}).items()
                            if e in models.get(roles.get(k, pinned), ())
                        }
        state["version"] += 1
        # Move only credentials and catalog. Keep histories in place, including
        # on logout. Restore the active account if persisting the switch fails.
        with private_stage(home, ".swap-") as tmp:
            backups, installed = [], []
            try:
                paths = [prior / "auth.json"]
                if source:
                    if folder != prior:
                        paths.append(folder / "auth.json")
                    paths.append(folder / "models_cache.json")
                for path in paths:
                    if path.is_symlink():
                        raise RunError("Codex 登录文件不可用")
                    if path.is_file():
                        backup = tmp / str(len(backups))
                        os.replace(path, backup)
                        backups.append((backup, path))
                if source:
                    for item in (source / "models_cache.json", src):
                        if item.is_file() and not item.is_symlink() and item.stat().st_nlink == 1:
                            os.replace(item, folder / item.name)
                            installed.append(folder / item.name)
                write(home / "connections.json", state)
            except Exception:
                for path in installed:
                    path.unlink(missing_ok=True)
                for backup, path in backups:
                    os.replace(backup, path)
                raise


def _challenge(result, method):
    device = method == "chatgptDeviceCode"
    url = result.get("verificationUrl" if device else "authUrl")
    if (
        result.get("type") != method
        or not result.get("loginId")
        or not isinstance(url, str)
        or not url.isascii()
        or not url.isprintable()
        or "\\" in url
        or len(url) > 8192
        or urlsplit(url).scheme != "https"
        or urlsplit(url).netloc != "auth.openai.com"
    ):
        raise RunError("Codex 未返回有效授权地址")
    result_view = dict(status="waiting", url=url)
    if device:
        code = result.get("userCode")
        if not isinstance(code, str) or not re.fullmatch("[A-Za-z0-9-]{4,32}", code):
            raise RunError("无效的设备码")
        result_view["code"] = code
    return result_view


class ModelList(dict):
    recommended = None


def _models(client):
    """Only publish a complete catalog. A failed lookup cannot invalidate OAuth."""
    from .role_models import CODEX_EFFORTS, _name

    client._deadline = min(client._deadline, time.monotonic() + 4)
    try:
        rows, seen = [], set()
        params = dict(limit=100, includeHidden=False)
        for _ in range(8):
            page = client._rpc("model/list", params)
            if not isinstance(page, dict) or not isinstance(page.get("data"), list):
                return {}
            rows.extend(page["data"])
            cursor = page.get("nextCursor")
            if cursor is None or cursor == "":
                break
            if not isinstance(cursor, str) or cursor in seen:
                return {}
            seen.add(cursor)
            params["cursor"] = cursor
        else:
            return {}
    except (CodexError, OSError, ValueError):
        return {}
    models = ModelList()
    if len(rows) > 800:
        return {}
    for row in rows:
        if not isinstance(row, dict) or row.get("hidden") or not _name(row.get("model")):
            continue
        if row.get("isDefault") is True:
            models.recommended = row["model"]
        options = row.get("supportedReasoningEfforts", [])
        if isinstance(options, list):
            models[row["model"]] = [
                x["reasoningEffort"]
                for x in options
                if isinstance(x, dict) and x.get("reasoningEffort") in CODEX_EFFORTS
            ]
    return models


def refresh_models(home, *, version=None, tool=None, background=False):
    """Refresh the selected Codex profile without modifying model assignments."""
    from .startup import codex_path

    state = _read(home) if version is None else _check(home, version)
    if background and is_api(state["defaults"].get("model")):
        return
    try:
        profile = checked_profile(home, state=state)
        if not (profile / "auth.json").is_file():
            raise RunError("请先登录 Codex")
    except CodexError:
        raise RunError("请先登录 Codex") from None
    expected = {k for k, v in state.get("codex_histories", {}).items() if v == profile.name}
    failure = "未能刷新 Codex 模型，已保留原列表"
    try:
        with (
            tempfile.TemporaryDirectory() as tmp,
            Codex(Path(tmp), executable=tool or codex_path(None), timeout=10, home=home) as client,
        ):
            client._connect()
            if not _account_key(client, expected=expected):
                raise RunError(failure)
            models = _models(client)
    except (CodexError, RunError, OSError, ValueError, TypeError, AttributeError):
        raise RunError(failure) from None
    if not models:
        raise RunError(failure)
    # Never hold the writer lock across an RPC. A concurrent login or save wins.
    with (home / ".connections.lock").open("ab") as fd:
        file_lock(fd)
        current = _check(home, state["version"])
        if current.get("codex_profile") != state.get("codex_profile"):
            raise RunError("模型设置已更新，请重新打开设置")
        recommended = getattr(models, "recommended", None)
        if current.get("codex_models") == models and current.get("codex_recommended") == recommended:
            return
        # A late lookup must not replace a newer result. Metadata alone does
        # not invalidate a draft confirmed against explicit model settings.
        if current != state:
            raise RunError("模型设置已更新，请重新打开设置")
        current.update(codex_models=models, codex_recommended=recommended)
        if not current["defaults"].get("model"):
            current["version"] += 1
        try:
            write(home / "connections.json", current)
        except OSError:
            raise RunError(failure) from None


def _login(home, session, method, version, executable):
    outcome = dict(status="failed", error="授权未完成，请重试或换用另一种登录方式")
    try:
        with private_stage(home / "codex", ".login-") as folder:
            with Codex(folder, executable=executable, timeout=300, login_profile=folder) as client:
                client._connect(session["cancel"])
                early = []
                pending = client._rpc("account/login/start", dict(type=method), early=early)
                challenge = _challenge(pending, method)
                with _lock:
                    session["view"] = challenge
                while True:
                    event = early.pop(0) if early else client._receive()
                    if not event or event.get("method") != "account/login/completed":
                        continue
                    params = event["params"]
                    if params.get("loginId") != pending["loginId"]:
                        continue
                    if params.get("success") is not True:
                        return
                    account_key = _account_key(client)
                    models = _models(client)
                    break
            with _lock:
                if not session["cancel"].is_set():
                    _install(home, version, folder, account_key=account_key, models=models)
                    outcome = dict(status="complete")
    except CodexTimeout:
        outcome["error"] = "授权超时，请重新登录"
    except RunError as exc:
        outcome["error"] = str(exc)
    except (CodexError, OSError, KeyError, ValueError, TypeError, AttributeError):
        pass  # Never surface URLs, account identity, tokens or server diagnostics.
    finally:
        with _lock:
            if not session["cancel"].is_set():
                session["view"] = outcome


def account(home, data):
    action, version = data["action"], data.get("version")
    home = Path(home).resolve()
    with _lock:
        active = _pending.get(home)
        if action in ("codex_status", "codex_cancel"):
            if not active or data.get("ticket") != active["ticket"]:
                raise RunError("登录已失效，请重新登录")
            if action == "codex_cancel":
                active["cancel"].set()
                _pending.pop(home)
                return dict(status="cancelled")
            return dict(active["view"])
        _check(home, version)
        if active:
            active["cancel"].set()
            _pending.pop(home)
        if action == "codex_login":
            from .startup import codex_path

            executable = codex_path(None)
            method = "chatgptDeviceCode" if data.get("device") is True else "chatgpt"
            with route_guard(home, switching=True):
                try:
                    folder = profile_path(home).parent
                except CodexError:
                    raise RunError("登录目录不可用") from None
                private_dir(folder)
            session = dict(ticket=uuid4().hex, cancel=threading.Event(), view=dict(status="starting"))
            _pending[home] = session
            threading.Thread(
                target=_login,
                args=(home, session, method, version, executable),
                daemon=True,
                name="tenon-codex-login",
            ).start()
            return dict(status="starting", ticket=session["ticket"])
        if action != "codex_logout":
            raise RunError("未知的 Codex 登录操作")
        _install(home, version)
    return public(home)
