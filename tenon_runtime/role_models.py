"""Run-scoped model defaults. Only the local Owner can edit the overrides."""

from functools import lru_cache
import json
import re

from . import connections, flash
from .codex import DEFAULT_MODEL
from .scheduling import prover_effort
from .state import RunError, encode, now, record


CODEX_EFFORTS = (*connections.EFFORTS, "ultra", "persistent")


class ModelConflict(RunError):
    """A concurrent owner saved first."""


def _name(value):
    # No shell switches, paths, opaque credentials or server configuration.
    return (
        isinstance(value, str)
        and len(value) <= 96
        and not value.lower().startswith(("sk-", "bearer"))
        and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*(?:\.[A-Za-z0-9_-]+)*", value)
    )


@lru_cache(maxsize=2)
def _cached(path, mtime, size):
    data = json.loads(path.read_bytes())
    items = data.get("models") if isinstance(data, dict) else None
    if not isinstance(items, list):
        return ()
    return tuple(
        m for m in items if isinstance(m, dict) and m.get("visibility") == "list" and _name(m.get("slug"))
    )


def _catalog(home=None, state=None):
    # Polling a monitor must never launch a model client or refresh credentials.
    from .codex import CodexError, profile_path

    try:
        path = profile_path(home, state=state) / "models_cache.json"
        if path.is_file() and not path.is_symlink():
            stat = path.stat()
            if stat.st_size <= 8 * 1024 * 1024:
                return _cached(path, stat.st_mtime_ns, stat.st_size)
    except (CodexError, OSError, ValueError, RecursionError):
        pass
    return ()


def _choices(models):
    return tuple(m["slug"] for m in models)


def detected_options(home=None, state=None):
    if home and state is None:
        state = connections._read(home)
    # A live, account-scoped list wins over stale CLI metadata. Never merge
    # it with cached entries that could belong to a different subscription.
    fallback = (state or {}).get("codex_models")
    models = () if isinstance(fallback, dict) and fallback else _catalog(home, state)
    levels = {}
    if isinstance(fallback, dict):
        levels = {
            name: [v for v in options if v in CODEX_EFFORTS]
            for name, options in fallback.items()
            if _name(name) and isinstance(options, list)
        }
    choices = list(dict.fromkeys([*_choices(models), *levels]))
    for model in models:
        options = model.get("supported_reasoning_levels")
        if isinstance(options, list):
            levels[model["slug"]] = [
                x["effort"] for x in options if isinstance(x, dict) and x.get("effort") in CODEX_EFFORTS
            ]
    from .preferences import preferred_model

    recommended = next((row["slug"] for row in models if row.get("is_default")), None)
    # The login RPC is scoped to this account, never merge it with another profile.
    recommended = recommended or (state or {}).get("codex_recommended")
    best = preferred_model(choices, recommended)
    if best:
        choices.remove(best)
        choices.insert(0, best)
    return choices, levels


def codex_options(home=None, state=None):
    choices, levels = detected_options(home, state)
    # Offline journals and explicit CLI runs predate account discovery.
    return choices or [DEFAULT_MODEL], levels


def snapshot(config, *, editable, home=None):
    default = config.get("model")
    defaults = config.get("role_models", {})
    if not isinstance(defaults, dict):
        defaults = {}
    state = connections._read(home) if home else None
    active = connections.connection_id(state["defaults"].get("model")) if state else "codex"
    caps = connections.catalog(home, active=active, state=state)
    keys = ("manager", "prover", "doctor")
    if caps or "curator" in defaults or (home and config.get("owner") == "llm"):
        keys += ("curator",)
    if config.get("owner") == "llm":
        keys = ("owner", *keys)

    def valid(m):
        return _name(m) or (connections.is_api(m) and connections.API.fullmatch(m))

    roles = {k: defaults[k] if valid(defaults.get(k)) else None for k in keys}
    choices, supported = codex_options(home, state) if active == "codex" else ([], {})
    if active == "codex":
        choices.extend([default, *roles.values()])
    result = dict(
        version=config.get("models_version", 0),
        editable=editable,
        default=default if valid(default) else None,
        roles=roles,
        efforts={k: v for k, v in config.get("role_efforts", {}).items() if k in roles or k == "default"},
        labels={k: v["name"] + " · " + v["model"] for k, v in caps.items()},
        capabilities=caps,
        choices=list(dict.fromkeys([m for m in choices if _name(m)] + list(caps))),
    )
    if home:
        last = (config.get("meter") or {}).get("last_account")
        if isinstance(last, str) and re.fullmatch(r"(?:codex|opencode-go|deepseek|api):[0-9a-f]{20}", last):
            result["last_account"] = last
        if editable and connections.compatible(active, default, defaults):
            result["next_account"] = connections.account_ref(home, state=state)
    if home and supported:
        result["codex_efforts"] = supported
    if (
        home
        and ("model" in config or "max_agents" in config)
        and not connections.compatible(active, default, defaults)
    ):
        current = connections.defaults(home, state=state)
        result.update(
            mismatch=True,
            connection_version=current["version"],
            active_model=current["model"],
            active_host=caps.get(current["model"], {}).get("base_url") or "Codex",
        )
    elif home and editable:
        system = connections.defaults(home, state=state)
        template = {
            field: {k: v for k, v in system[field].items() if k in roles} for field in ("roles", "efforts")
        }
        if system["model"] != default or any(template.values()):
            result["system"] = dict(model=system["model"], **template)
    if not caps and not result["efforts"]:
        for key in ("efforts", "labels", "capabilities"):
            result.pop(key)
    return result


def save(db, config, current, changes, *, home=None, efforts=None, adopt=None):
    """Apply a partial edit inside the monitor's authorized write transaction."""
    if adopt is not None:
        if not home or not current.get("mismatch") or changes != {} or efforts is not None:
            raise RunError("请单独确认切换项目连接")
        from .state import LIVE

        if db.execute("SELECT state FROM run").fetchone()[0] in LIVE:
            raise RunError("请先暂停项目")
        defaults = connections.defaults(home, version=adopt)
        updated = connections.for_project(defaults)
        connections.require_active(home, defaults["model"], updated["role_models"])
        previous = config.get("model")
        config.update(**updated, models_version=current["version"] + 1)
        if not connections.is_api(defaults["model"]) and config.get("codex_auto") is not False:
            from .startup import codex_path

            config.update(codex=codex_path(None), codex_auto=True)
        db.execute("UPDATE run SET config=?,updated=?", (encode(config), now()))
        record(
            db,
            "models_changed",
            "user",
            role="owner",
            actor_type="human",
            actor="local",
            channel="monitor",
            previous_model=previous,
            model=config["model"],
            changes=updated["role_models"],
            version=config["models_version"],
        )
        return snapshot(config, editable=True, home=home)
    if current.get("mismatch"):
        raise RunError("请先确认项目使用的模型连接")
    if not (changes or efforts):
        raise RunError("请选择列表中的角色与模型")
    updated = connections.for_project(
        dict(
            model=config.get("model"),
            roles=config.get("role_models", {}),
            efforts=config.get("role_efforts", {}),
        ),
        changes,
        home=home,
        efforts=efforts,
        available=current,
    )
    if home:
        connections.require_active(home, updated["model"], updated["role_models"])
    if "default" in changes:
        changes = dict(changes, default=updated["model"])
    prior = dict(default=current["default"], **current["roles"])
    previous = {k: prior[k] for k in changes}
    levels = updated["role_efforts"]
    if previous != changes or levels != config.get("role_efforts", {}):
        config.update(**updated, models_version=current["version"] + 1)
        db.execute("UPDATE run SET config=?,updated=?", (encode(config), now()))
        record(
            db,
            "models_changed",
            "user",
            role="owner",
            actor_type="human",
            actor="local",
            channel="monitor",
            previous=previous,
            changes=changes,
            efforts=levels,
            version=config["models_version"],
        )
    return snapshot(config, editable=True, home=home)


def selected(config, role):
    key = "manager" if role == "director" else role
    overrides = config.get("role_models", {})
    if not isinstance(overrides, dict):
        raise RunError("项目角色模型配置异常，请检查设置")
    value = overrides.get(key, config.get("model"))
    if key in overrides and not (_name(value) or connections.is_api(value)):
        raise RunError("项目角色模型配置异常，请检查设置")
    return value


def policy(db, config, role, task, complex_plan, *, connection=None):
    """Resolve once on admission, including retries and tasks which waited in a queue."""
    model = selected(config, role)
    key = "manager" if role == "director" else role
    efforts = config.get("role_efforts", {})
    level = efforts.get(key)
    if not level and not config.get("role_models", {}).get(key):
        level = efforts.get("default")
    if not level and connection and flash.enabled(connection):
        proposed = flash.effort(db, config, role, task, complex_plan)
        if proposed in connection.get("efforts", ()):
            level = proposed
    if model != DEFAULT_MODEL or level:
        return model, level
    if role == "prover":
        return model, prover_effort(db, config, task)
    if task in ("delivery", "chat") or (task == "intake" and config.get("input") != "paper"):
        return model, "low"
    return model, "high" if task in ("conflict", "diagnose") or complex_plan else "medium"
