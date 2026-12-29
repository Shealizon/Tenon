"""Local model connections. Projects store immutable destination IDs, never secrets."""

from contextlib import contextmanager, nullcontext
from contextvars import ContextVar
from copy import deepcopy
from datetime import datetime
from hashlib import sha256
import ipaddress
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit
from uuid import uuid4

from tenon.portable import file_lock, private_dir
from tenon.store import write
from . import credentials, session_keys
from .codex import DEFAULT_MODEL as DEFAULT_MODEL, CodexError, CredentialError
from .slots import model_slot, validate_slots
from .state import RunError, run_ids, run_path

ROLES = {"owner", "manager", "prover", "doctor", "pilot", "curator"}
EFFORTS = ("none", "minimal", "low", "medium", "high", "xhigh", "max")
MODEL = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9._:/+-]{0,127}")
API = re.compile(r"api:([0-9a-f]{16}):(.+)")
PRICES = ("input_price", "cache_price", "output_price")
GO_URL = "https://opencode.ai/inference/go/openai/v1"
GO_CATALOG = "https://opencode.ai/inference/go/v1"


def is_api(model):
    return isinstance(model, str) and model.startswith("api:")


def connection_id(model):
    if not is_api(model):
        return "codex"
    match = API.fullmatch(model)
    if not match:
        raise RunError("模型连接标识无效")
    return match[1]


def active_id(home):
    return connection_id(_read(home)["defaults"].get("model")) if home else "codex"


def account_ref(home, *, state=None, admitted=False):
    """Opaque local label, never an email, profile path or keychain reference."""
    slot = _ADMITTED.get() if admitted else None
    if slot and slot[0] == home:
        row = slot[2]
    else:
        state = _read(home) if state is None else state
        active = connection_id(state["defaults"].get("model"))
        if active == "codex":
            from .codex import checked_profile

            try:
                profile = checked_profile(home, state=state)
            except CodexError:
                return "codex:out"
            if profile.name == "default":
                return "codex:local"
            return "codex:" + sha256(profile.name.encode()).hexdigest()[:20]
        row = next((c for c in state["connections"] if c["id"] == active), None)
    if not row or row.get("revoked"):
        return "api:out"
    provider = row["provider"] if row["provider"] in ("deepseek", "opencode-go") else "api"
    token = sha256(f"{row['id']}:{row.get('key_id')}".encode()).hexdigest()
    return provider + ":" + token[:20]


def compatible(active, model, roles=None):
    # A missing project default means legacy Codex. Null role overrides inherit it.
    return connection_id(model) == active and all(
        connection_id(m) == active for m in (roles or {}).values() if m
    )


def require_active(home, model, roles=None, *, ready=False):
    state = _read(home) if home else None
    active = connection_id(state["defaults"].get("model")) if state else "codex"
    if not compatible(active, model, roles):
        raise RunError("项目或会话使用了其他模型连接。请切回原连接，或在项目设置确认切换后再继续。")
    if ready and active != "codex":
        row = next((c for c in state["connections"] if c["id"] == active), {})
        if row.get("revoked"):
            raise CredentialError(CredentialError.MESSAGES[1])
        if row.get("storage") == "session" and not session_keys.available(home, row):
            raise CredentialError(session_keys.MISSING)
    if ready and active == "codex":
        from .codex import checked_profile

        try:
            checked_profile(home, state=state)
        except CodexError:
            raise RunError("请在设置中登录 Codex") from None


@contextmanager
def route_guard(home, *, switching=False):
    """Pin the destination for a request, independently of key and price edits.

    No lock contention between normal turns. A switch must also respect
    projects launched by an older supervisor that only owns owner.lock.
    """
    home = Path(home)
    private_dir(home, parents=True)
    with (home / ".model-route.lock").open("ab") as fd:
        if switching:
            from .monitor_data import _alive

            try:
                file_lock(fd, blocking=False)
            except BlockingIOError:
                raise RunError("模型正在使用中，请稍后切换连接") from None
            if any(_alive(run_path(home, key)) for key in run_ids(home)):
                raise RunError("有项目正在运行，请暂停后再切换连接或账号")
        else:
            file_lock(fd, shared=True)
        yield


def validate_url(url):
    if (
        not isinstance(url, str)
        or len(url) > 512
        or not url.isascii()
        or re.search(r"[\s\\@?#%\x00-\x1f\x7f]", url)
    ):
        raise RunError("请填写完整 API 地址，不含凭据、参数或片段")
    try:
        parts = urlsplit(url)
        host = parts.hostname
        if not host or not parts.netloc or parts.port == 0:
            raise ValueError()
        try:
            loopback = ipaddress.ip_address(host).is_loopback
        except ValueError:
            loopback = host == "localhost"
        if parts.scheme != "https" and not (loopback and parts.scheme == "http"):
            raise RunError("仅本机回环地址可使用 HTTP，其他连接请使用 HTTPS")
        if not re.fullmatch(r"[a-zA-Z0-9./_~-]*", parts.path) or ".." in parts.path.split("/"):
            raise ValueError()
    except ValueError:
        raise RunError("API 地址无效") from None
    return url.rstrip("/")


def _vault(ref, op, key=None, *, config, home):
    """No secrets in argv, inherited environments, project files or events."""
    if not isinstance(ref, str) or not re.fullmatch("[0-9a-f]{32}", ref):
        raise RunError("凭据引用无效")
    if config.get("storage") != "session":
        return credentials.access(ref, op, key, config, home)
    if op == "set":
        return session_keys.put(home, config, key)
    if op == "delete":
        return session_keys.forget(home, config)
    if op == "get":
        return session_keys.get(home, config)
    raise RunError("临时密钥无需系统授权，请重新输入密钥")


def _read(home):
    path = Path(home) / "connections.json"
    if path.is_symlink():
        raise RunError("模型连接文件无效")
    if not path.exists():
        return dict(version=0, connections=[], defaults={})
    try:
        state = json.loads(path.read_text(encoding="utf-8"))
        if (
            not isinstance(state.get("connections"), list)
            or type(state.get("version")) is not int
            or (
                "codex_profile" in state
                and (
                    not isinstance(state["codex_profile"], str)
                    or not re.fullmatch("[0-9a-f]{32}|signed-out", state["codex_profile"])
                )
            )
            or not isinstance(state.get("codex_histories", {}), dict)
            or any(
                not re.fullmatch("[0-9a-f]{64}", key)
                or not isinstance(profile, str)
                or not re.fullmatch("[0-9a-f]{32}", profile)
                for key, profile in state.get("codex_histories", {}).items()
            )
            or not isinstance(state.get("defaults"), dict)
            or any(not isinstance(state["defaults"].get(k, {}), dict) for k in ("roles", "efforts"))
            or any(
                not isinstance(c, dict)
                or "key" in c
                or not {"id", "name", "models", "provider", "base_url", "limit"} <= c.keys()
                or c.get("storage", "system") not in ("system", "session")
                or c.get("storage") == "session"
                and "key_id" not in c
                or not isinstance(c["models"], list)
                or any(not isinstance(m, dict) or not isinstance(m.get("model"), str) for m in c["models"])
                for c in state["connections"]
            )
        ):
            raise ValueError()
        return state
    except (ValueError, OSError, AttributeError):
        raise RunError("无法读取本机模型连接") from None


def defaults(home, *, version=None, state=None):
    if state is None:
        state = _read(home)
    if version is not None and (type(version) is not int or version != state["version"]):
        raise RunError("模型设置已更新，请重新确认委托")
    value = state["defaults"]
    from .role_models import codex_options

    return dict(
        version=state["version"],
        model=value.get("model") or codex_options(home, state)[0][0],
        roles=value.get("roles", {}),
        efforts=value.get("efforts", {}),
    )


def catalog(home, *, active=None, state=None):
    if not home or active == "codex":
        return {}
    if state is None:
        state = _read(home)
    return {
        f"api:{c['id']}:{m['model']}": dict(name=c["name"], base_url=c["base_url"], **m)
        for c in state["connections"]
        if active is None or c["id"] == active
        for m in c["models"]
    }


# Freeze non-secret terms (including token limits and prices) for exactly one RPC.
_ADMITTED = ContextVar("tenon_connection", default=None)


def resolve(home, model):
    current = _ADMITTED.get()
    if current and current[:2] == (home, model):
        return current[2]
    match = API.fullmatch(model or "")
    if match:
        for c in _read(home)["connections"]:
            if c["id"] == match[1]:
                for m in c["models"]:
                    if m["model"] == match[2]:
                        return {**c, **m}
    raise RunError("所选模型连接不可用，请检查设置或重新选择模型")


@contextmanager
def session_key(home, read_key):
    """One command, its explicitly selected API destination and its trusted children."""
    state = _read(home)
    active = connection_id(state["defaults"].get("model"))
    row = next((c for c in state["connections"] if c["id"] == active), None)
    if not row or row.get("storage") != "session" or not row.get("key_id"):
        raise RunError("请先选择使用临时密钥的模型连接")
    key = read_key(validate_url(row["base_url"]))
    if not isinstance(key, str) or not re.fullmatch(r"[!-~]{1,4096}", key):
        raise RunError("API Key 格式无效")
    session_keys.put(home, row, key)
    try:
        yield
    finally:
        session_keys.forget(home, row)


def secret(home, config):
    if config.get("revoked"):
        raise RunError(CredentialError.MESSAGES[1])
    if config.get("storage") == "session" and not config.get("key_id"):
        raise RunError(session_keys.MISSING)
    return _vault(config["key_id"], "get", config=config, home=home) if config.get("key_id") else ""


def go_windows(home, connection):
    """Go reports used percentages, with all three limits shared across its models."""
    from .api_client import get_json

    if connection["provider"] != "opencode-go" or connection["base_url"] != GO_URL:
        raise RunError("OpenCode Go 仅支持官方订阅地址")
    token = secret(home, connection)
    usage = get_json(dict(connection, base_url=GO_CATALOG), token, "/usage", timeout=8).get("usage")
    windows = []
    for name, minutes in (("rolling", 300), ("weekly", 10080), ("monthly", None)):
        item = usage.get(name) if isinstance(usage, dict) else None
        if not isinstance(item, dict) or item.get("status") not in ("ok", "rate-limited"):
            return []
        used, reset = item.get("percent"), item.get("resetsAt")
        if type(used) is not int or not 0 <= used <= 100 or not isinstance(reset, str):
            return []
        try:
            end = datetime.fromisoformat(reset[:-1] + "+00:00" if reset.endswith("Z") else reset)
            if end.tzinfo is None:
                return []
            stamp = int(end.timestamp())
            if stamp <= 0:
                return []
        except (ValueError, OverflowError, OSError):
            return []
        left = 0 if item["status"] == "rate-limited" else 100 - used
        windows.append(dict(name=name, remaining=left, minutes=minutes, resets_at=stamp))
    return windows


def client(cwd, *, home, model, **kwargs):
    from .api_client import ApiClient

    return ApiClient(cwd, home=home, model=model, **kwargs)


def effort(home, model, value, *, state=None):
    if value in (None, "auto", ""):
        return None
    if is_api(model):
        supported = resolve(home, model).get("efforts", [])
    else:
        from .role_models import codex_options

        supported = codex_options(home, state)[1].get(model, EFFORTS)
    if value not in supported:
        raise RunError("模型不支持所选思考强度")
    return value


@contextmanager
def connection_slot(home, model, cancelled=None, *, roles=None):
    with route_guard(home):
        require_active(home, model, roles, ready=True)
        if not is_api(model):
            yield None
            return
        c = resolve(home, model)
        folder = Path(home) / "connections" / c["id"]
        with model_slot(folder, "api", limit=lambda: resolve(home, model)["limit"], cancelled=cancelled):
            c = resolve(home, model)
            token = _ADMITTED.set((home, model, c))
            try:
                yield c
            finally:
                _ADMITTED.reset(token)


def reserve_cents(config):
    """Upper bound for one call given the configured context and output limits."""
    if not {"input_price", "output_price", "context_window", "max_tokens"} <= config.keys():
        return None
    return (
        max(config["input_price"], config.get("cache_price", 0)) * config["context_window"]
        + config["output_price"] * config["max_tokens"]
    ) / 10000


def cost_cents(config, usage_event):
    """CNY fen. Cache tokens are part of input, reasoning tokens part of output."""
    a, b, cached = (usage_event.get(k) for k in ("input_last", "output_last", "cached_last"))
    ip, cp, op = (config.get(k) for k in PRICES)
    if None in (ip, op, a, b) or min(a, b) < 0:
        return None
    if cp is not None and cp != ip and cached is None:
        return None
    cached = cached or 0
    if not 0 <= cached <= a:
        return None
    return ((a - cached) * ip + cached * (cp if cp is not None else ip) + b * op) / 10000


def _model(data):
    if isinstance(data, str):
        data = dict(model=data)
    if not isinstance(data, dict) or not isinstance(data.get("model"), str):
        raise RunError("请填写模型 ID")
    name = data["model"]
    if not MODEL.fullmatch(name) or name.lower().startswith(("sk-", "bearer")) or ".." in name:
        raise RunError("模型 ID 无效")
    efforts = data.get("efforts", [])
    if not isinstance(efforts, list) or any(e not in EFFORTS for e in efforts):
        raise RunError("思考强度无效")
    item = dict(
        model=name,
        efforts=list(dict.fromkeys(efforts)),
        format=data.get("format", "json"),
        images=data.get("images") is True,
    )
    if item["format"] not in ("json", "schema", "text"):
        raise RunError("响应格式无效")
    for k in ("context_window", "max_tokens", *PRICES):
        n = data.get(k)
        if n is None or n == "":
            continue
        if (
            type(n) not in (float, int)
            or not 0 <= n <= 100000000
            or (k not in PRICES and (type(n) is not int or n < 1))
        ):
            raise RunError("请检查上下文、输出上限和价格")
        item[k] = n
    if item.get("max_tokens", 0) > item.get("context_window", 100000000):
        raise RunError("输出上限不能超过上下文窗口")
    return item


def _connection(data, rows):
    if not isinstance(data, dict):
        raise RunError("连接格式错误")
    name, provider = data.get("name"), data.get("provider")
    if not isinstance(name, str) or not name.strip() or len(name) > 64 or not name.isprintable():
        raise RunError("请输入连接名称")
    url = validate_url(data.get("base_url"))
    if provider not in ("openai", "deepseek", "opencode-go"):
        raise RunError("请选择接口类型")
    if provider == "opencode-go" and url != GO_URL:
        raise RunError("OpenCode Go 仅支持官方订阅地址")
    if provider == "deepseek" and url not in ("https://api.deepseek.com", "https://api.deepseek.com/v1"):
        raise RunError("第三方地址请选择自定义连接")
    prior = next((c for c in rows if c["id"] == data.get("id")), {})
    if data.get("id") and (not prior or prior["base_url"] != url or prior["provider"] != provider):
        raise RunError("更换接口地址或协议请新建连接，并重新授权项目")
    models = data.get("models", [])
    if not isinstance(models, list) or len(models) > 256:
        raise RunError("模型列表无效")
    items = [_model(m) for m in models]
    if len({m["model"] for m in items}) != len(items):
        raise RunError("请删除重复的模型 ID")
    c = dict(
        id=prior.get("id") or uuid4().hex[:16],
        name=name.strip(),
        provider=provider,
        base_url=url,
        models=items,
        limit=validate_slots("max_agents", data.get("limit", 4)),
        stream=data.get("stream", True) is not False,
        key_id=prior.get("key_id"),
        storage=data.get("storage", prior.get("storage", "system")),
    )
    if c["storage"] not in ("session", "system"):
        raise RunError("密钥保存方式无效")
    key = data.get("key") or ""
    if not key and prior.get("key_id") and c["storage"] != prior.get("storage", "system"):
        raise RunError("切换保存方式需重新输入密钥")
    if prior.get("revoked") and not key:
        c["revoked"] = True
    if not isinstance(key, str) or (key and not re.fullmatch("[!-~]{1,4096}", key)):
        raise RunError("API Key 格式无效")
    for field in [name, url, *(m["model"] for m in items)]:
        if (len(key) >= 6 and key in field) or re.search(r"(?i)\b(?:sk-|bearer )[-a-z0-9_]{6,}", field):
            raise RunError("请仅在 API Key 字段填写凭据")
    if (
        not key
        and not c["key_id"]
        and c["storage"] == "system"
        and urlsplit(url).hostname not in ("localhost", "127.0.0.1", "::1")
    ):
        raise RunError("请填写 API Key")
    return c, key


def public(home):
    from .codex import checked_profile
    from .role_models import codex_options

    state = _read(home)
    active = connection_id(state["defaults"].get("model"))
    try:
        login = "managed" if (checked_profile(home, state=state) / "auth.json").is_file() else "signed-out"
    except CodexError:
        login = "signed-out"
    native, levels = codex_options(home, state)
    choices = native if active == "codex" else list(catalog(home, active=active, state=state))
    return dict(
        version=state["version"],
        active=active,
        codex_login=login,
        next_account=account_ref(home, state=state),
        key_store={"darwin": "keychain", "win32": "wincred"}.get(sys.platform, "secret-service"),
        codex_efforts=levels,
        choices=choices,
        codex_choices=native,
        defaults=defaults(home, state=state),
        connections=[
            dict(
                {k: v for k, v in c.items() if k != "key_id"},
                has_key=session_keys.available(home, c)
                if c.get("storage") == "session"
                else bool(c.get("key_id")),
            )
            for c in state["connections"]
        ],
    )


def _probe(home, c, key, paid):
    from .api_client import get_json, probe

    key = key or secret(home, c)
    if paid:
        if not c["models"]:
            raise RunError("请选择一个测试模型")
        return probe(home, {**c, **c["models"][0]}, key)
    go = c["provider"] == "opencode-go"
    rows = get_json(dict(c, base_url=GO_CATALOG) if go else c, key).get("data")
    if not isinstance(rows, list):
        raise RunError("未识别模型列表，可手动填写模型 ID")
    models = []
    for row in rows[:256]:
        if not isinstance(row, dict):
            continue
        if go:
            if (
                row.get("type") != "chat"
                or not isinstance(row.get("api"), dict)
                or "chat-completions" not in row["api"]
            ):
                continue
            # Only capabilities, never accept a destination or rate from discovery.
            limits = row.get("limit") or {}
            context, output = limits.get("context"), limits.get("output")
            # Go can advertise the whole window as an output ceiling. The
            # configured generation budget is reserved before loading history.
            if type(context) is int and type(output) is int:
                output = min(output, context // 2)
            reasoning = (row.get("capabilities") or {}).get("reasoning") or {}
            row = dict(
                id=row.get("id"),
                context_window=context,
                max_output_tokens=output,
                input_modalities=(row.get("modalities") or {}).get("input"),
                reasoning_efforts=reasoning.get("effort") if isinstance(reasoning, dict) else None,
            )
        effort_info = row.get("effort")
        levels = (
            effort_info.get("supported_levels")
            if isinstance(effort_info, dict)
            else row.get("reasoning_efforts")
        )
        item = dict(
            model=row.get("id"),
            images="image" in (row.get("input_modalities") or []),
            efforts=[x for x in (levels or []) if x in EFFORTS],
            context_window=row.get("context_window"),
            max_tokens=row.get("max_output_tokens"),
        )
        try:
            models.append(_model(item))
        except RunError:
            continue
    if not models:
        raise RunError("未发现可用模型，可手动填写模型 ID")
    return dict(ok=True, models=models)


def dispatch(home, data, *, observed_codex=None):
    """Local workspace settings. Never echo a key."""
    home = Path(home)
    action = data.get("action")
    if action == "list":
        return public(home)
    if action == "codex_refresh":
        from .codex_login import refresh_models

        refresh_models(home, version=data.get("version"))
        return public(home)
    if action in ("codex_login", "codex_status", "codex_cancel", "codex_logout"):
        from .codex_login import account

        return account(home, data)
    if action in ("test", "probe"):
        c, key = _connection(data.get("connection"), _read(home)["connections"])
        try:
            return _probe(home, c, key, action == "probe")
        except CredentialError as exc:
            raise RunError(exc.message) from None
        except (CodexError, ValueError, OSError, KeyError, TypeError, AttributeError) as exc:
            if getattr(exc, "category", None) == "authentication":
                raise RunError("鉴权失败，请检查 API Key") from None
            raise RunError("模型测试失败，请检查地址、密钥和模型设置") from None
    private_dir(home, parents=True)
    with (home / ".connections.lock").open("ab") as fd:
        try:
            file_lock(fd, blocking=action != "authorize")
        except BlockingIOError:
            raise RunError("模型连接正在更新，请稍后重试") from None
        state = _read(home)
        if data.get("version") != state["version"] or type(data["version"]) is not int:
            raise RunError("模型连接已更新，请重新打开设置")
        rows = state["connections"]
        if action == "authorize":
            item = next((c for c in rows if c["id"] == data.get("id")), None)
            if not item or not item.get("key_id"):
                raise RunError("未找到 API 密钥，请重新保存")
            ref = item["key_id"]
            credentials.invalidate(ref)
            _vault(ref, "authorize", config=item, home=home)
            if sys.platform == "darwin":
                # An Allow Once dialog can succeed even when a new supervisor
                # would be denied. Do not report unattended access in that case.
                credentials.invalidate(ref)
                try:
                    secret(home, item)
                except RunError as exc:
                    if str(exc) == CredentialError.MESSAGES[0]:
                        raise RunError("单次授权已结束，后台任务仍无权访问钥匙串") from None
                    raise
            return public(home)
        original = deepcopy(state)
        retire = added = None
        removed = True
        switching = False
        if action == "defaults":
            value = data.get("defaults")
            if not isinstance(value, dict):
                raise RunError("默认模型设置无效")
            roles, efforts = value.get("roles", {}), value.get("efforts", {})
            if any(not isinstance(x, dict) or x.keys() - ROLES for x in (roles, efforts)):
                raise RunError("角色无效")
            from .role_models import codex_options

            model = value.get("model") or codex_options(home, state)[0][0]

            if not isinstance(model, str) or any(
                v is not None and not isinstance(v, str) for v in roles.values()
            ):
                raise RunError("请选择可用模型")
            target = connection_id(model)
            # Only a server-side account check may supply a fresh catalog. Commit
            # it in the same versioned write as the user's confirmed preferences.
            if observed_codex is not None:
                if target != "codex" or not observed_codex:
                    raise RunError("请重新检测可用模型")
                state["codex_models"] = dict(observed_codex)
                state["codex_recommended"] = getattr(observed_codex, "recommended", None)
            allowed = (
                codex_options(home, state)[0]
                if target == "codex"
                else catalog(home, active=target, state=state)
            )
            if model not in allowed or any(v and v not in allowed for v in roles.values()):
                raise RunError("所有角色须使用同一个连接中的可用模型")
            switching = target != connection_id(state["defaults"].get("model"))
            state["defaults"] = dict(
                model=model,
                roles={k: v for k, v in roles.items() if v},
                efforts={
                    k: effort(home, roles.get(k) or model, v, state=state)
                    for k, v in efforts.items()
                    if v and v != "auto"
                },
            )
        elif action in ("save", "delete", "revoke"):
            if action == "save":
                c, key = _connection(data.get("connection"), rows)
                if not c["models"]:
                    raise RunError("请添加至少一个模型")
                ident = c["id"]
            else:
                ident = data.get("id")
            prior = next((x for x in rows if x["id"] == ident), None)
            if prior is None and action != "save":
                raise RunError("连接不存在")
            if action == "revoke":
                retire = prior.get("key_id")
                if not retire:
                    raise RunError("当前连接没有可撤销的密钥")
                c = dict(prior, key_id=None, revoked=True, storage=prior.get("storage", "system"))
            default = defaults(home, state=state)
            for route in [default["model"], *default["roles"].values()]:
                if route.startswith(f"api:{ident}:") and (
                    action == "delete" or not any(route == f"api:{ident}:" + m["model"] for m in c["models"])
                ):
                    raise RunError("请先更改正在使用此连接的默认模型")
            for role, level in default["efforts"].items():
                target = default["roles"].get(role, default["model"])
                if target.startswith(f"api:{ident}:") and level not in next(
                    m["efforts"] for m in c["models"] if target == f"api:{ident}:" + m["model"]
                ):
                    raise RunError("请先调整使用此模型的默认思考强度")
            if action == "delete":
                retire = prior.get("key_id")
                rows.remove(prior)
            else:
                if action == "save" and key:
                    retire = c["key_id"]
                    added = c["key_id"] = uuid4().hex
                    _vault(added, "set", key, config=c, home=home)
                elif c["storage"] == "session" and not c.get("revoked") and not c["key_id"]:
                    # A CLI can configure a session connection before ever reading a key.
                    c["key_id"] = uuid4().hex
                if prior:
                    rows[rows.index(prior)] = c
                else:
                    rows.append(c)
        else:
            raise RunError("不支持的连接操作")
        state["version"] += 1
        try:
            with route_guard(home, switching=True) if switching else nullcontext():
                write(home / "connections.json", state)
                if retire:
                    try:
                        _vault(retire, "delete", config=prior, home=home)
                    except Exception as exc:
                        # Losing system access must not prevent explicit local revocation.
                        # Replacement and deletion retain the original rollback semantics.
                        if action == "revoke" and isinstance(exc, RunError):
                            removed = False
                        else:
                            write(home / "connections.json", original)
                            raise
                    finally:
                        credentials.invalidate(retire)
        except Exception:
            if added:
                _vault(added, "delete", config=c, home=home)
                credentials.invalidate(added)
            raise
    result = public(home)
    if not removed:
        result["remove_failed"] = True
    return result


def domains(home, model, roles):
    require_active(home, model, roles)
    routes = {roles.get(k) or model for k in ROLES - {"pilot"}}
    return sorted({urlsplit(resolve(home, route)["base_url"]).netloc for route in routes if is_api(route)})


def for_project(default, changes=None, *, home=None, efforts=None, available=None):
    """Resolve one pinned project snapshot for commissioning, preview and live edits."""
    changes = {} if changes is None and not available else changes
    efforts = {} if efforts is None else efforts
    allowed = (available["roles"].keys() if available else ROLES - {"pilot"}) | {"default"}
    if (
        not isinstance(changes, dict)
        or not isinstance(efforts, dict)
        or (changes.keys() | efforts.keys()) - allowed
        or (available and any(m is not None and m not in available["choices"] for m in changes.values()))
    ):
        raise RunError("请选择列表中的角色与模型")
    updates = dict(changes)
    model = updates.pop("default", default["model"])
    if model is None and "default" in changes:
        model = defaults(home)["model"] if home else default["model"]
    roles = {**default["roles"], **updates}
    # Do not transfer a reasoning level when the route it belongs to has changed.
    levels = {
        k: v
        for k, v in default["efforts"].items()
        if k != "pilot"
        and roles.get(k) == default["roles"].get(k)
        and (roles.get(k) or model == default["model"])
    }
    for role, requested in efforts.items():
        level = effort(home, roles.get(role) or model, requested)
        if level:
            levels[role] = level
        else:
            levels.pop(role, None)
    return dict(
        model=model,
        role_models={k: m for k, m in roles.items() if m and k != "pilot"},
        role_efforts=levels,
    )


def api_only(model, roles):
    return all(is_api(roles.get(k) or model) for k in ("owner", "manager", "prover", "doctor"))


def select_model(home, account, model, *, effort="keep", observed_codex=None):
    """Change connection without transferring overrides to an unrelated model."""
    route = next((r for r in account["routes"] if model in r["choices"]), None)
    if route is None:
        raise RunError("请先检查可用模型")
    # Preserve explicit role choices still supported by this account.
    # A removed role override must not transfer its old effort to a different model.
    roles = {k: v for k, v in account["roles"].items() if v in route["choices"]}
    levels = {
        k: v
        for k, v in account["efforts"].items()
        if roles.get(k, model) == account["roles"].get(k, account["saved"])
        and v in route["levels"].get(roles.get(k, model), [])
    }
    if effort not in (None, "keep", "auto") and effort not in route["levels"].get(model, []):
        raise RunError("模型不支持所选思考强度")
    if effort != "keep":
        levels = {k: v for k, v in levels.items() if k in roles}
        if effort and effort in route["levels"].get(model, []):
            levels.update({role: effort for role in ROLES if not roles.get(role)})
    return dispatch(
        home,
        dict(
            action="defaults",
            version=account["version"],
            defaults=dict(model=model, roles=roles, efforts=levels),
        ),
        observed_codex=observed_codex if route["id"] == "codex" else None,
    )


def display_email(client):
    """Read one display field only. Older clients may not provide an email."""
    from .codex import CodexError

    try:
        result = client._rpc("account/read", dict(refreshToken=False))
    except (CodexError, OSError, ValueError):
        return None
    account = result.get("account") if isinstance(result, dict) else None
    if not isinstance(account, dict) or account.get("type") != "chatgpt":
        return None
    email = account.get("email")
    if (
        isinstance(email, str)
        and email.isprintable()
        and len(email) <= 254
        and re.fullmatch(r'[^\s@<>"\\]+@[^\s@<>"\\]+', email)
    ):
        return email
    return None


def identity(home, version, tool):
    from .codex import Codex, CodexError

    if _read(home)["version"] != version:
        return None
    try:
        with (
            tempfile.TemporaryDirectory() as tmp,
            Codex(Path(tmp), executable=tool, timeout=5, home=home) as client,
        ):
            client._connect()
            email = display_email(client)
    except (OSError, ValueError, subprocess.SubprocessError, CodexError):
        return None
    return email if _read(home)["version"] == version else None


def discover(home, tool):
    from . import role_models
    from .codex import Codex, CodexError, checked_profile, client_environment
    from .codex_login import _models
    from .preferences import preferred_model

    # Discovery is read-only. The CLI may have switched subscriptions since
    # the last installation, so its on-disk cache cannot authorize a choice.
    data = _read(home)
    live = None
    models, levels = [], {}
    logged = False
    email = None
    if tool:
        try:
            profile = checked_profile(home, state=data)
            flags = ["-c", 'cli_auth_credentials_store="file"']
            logged = (
                subprocess.run(
                    [tool, *flags, "login", "status"],
                    env=client_environment(profile),
                    creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0),
                    stdin=subprocess.DEVNULL,
                    stdout=subprocess.DEVNULL,
                    stderr=subprocess.DEVNULL,
                    timeout=12,
                ).returncode
                == 0
            )
            if logged:
                with (
                    tempfile.TemporaryDirectory() as tmp,
                    Codex(Path(tmp), executable=tool, timeout=12, home=home) as client,
                ):
                    client._connect()
                    live = _models(client)
                    email = display_email(client)
                if live:
                    models, levels = role_models.detected_options(
                        home,
                        dict(codex_models=live, codex_recommended=getattr(live, "recommended", None)),
                    )
        except (OSError, ValueError, subprocess.SubprocessError, CodexError):
            pass
    routes = []
    if logged:
        routes.append(
            dict(
                name="Codex",
                id="codex",
                choices=models,
                levels=levels,
                preferred=models[0] if models else None,
            )
        )
    for row in data["connections"]:
        names = [m["model"] for m in row["models"]]
        prefix = "api:" + row["id"] + ":"
        routes.append(
            dict(
                name=row["name"],
                id=row["id"],
                choices=[prefix + n for n in names],
                levels={prefix + m["model"]: m["efforts"] for m in row["models"]},
                preferred=prefix + preferred_model(names) if names else None,
            )
        )
    account = dict(
        version=data["version"],
        routes=routes,
        login=logged,
        saved=data["defaults"].get("model"),
        efforts=data["defaults"].get("efforts", {}),
        roles=data["defaults"].get("roles", {}),
    )
    return account, live, email
