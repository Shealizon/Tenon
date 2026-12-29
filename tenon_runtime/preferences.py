"""Local defaults for new commissions. Never change saved run configuration."""

import json
import re
from pathlib import Path


def preferred_model(choices, recommended=None):
    """Rank only observed general purpose models. Unknown families use provider order."""

    def rank(name):
        match = re.fullmatch(r"gpt-(\d+)(?:\.(\d+))?(?:-(astra|pro|codex|mini|nano))?", name.lower())
        if not match:
            return None
        major, minor, variant = match.groups()
        tier = {"astra": 4, "pro": 3, None: 2, "codex": 1, "mini": -1, "nano": -2}[variant]
        return tier > 0, int(major), int(minor or 0), tier

    valid = list(dict.fromkeys(choices))
    known = [n for n in valid if rank(n) is not None]
    if recommended in valid and recommended not in known:
        return recommended
    if known:
        return max(known, key=rank)
    return valid[0] if valid else None


def load(home):
    if not home:
        return {}
    path = Path(home) / "preferences.json"
    try:
        if path.is_symlink() or path.stat().st_size > 4096:
            return {}
        value = json.loads(path.read_text())
        prefs = validated(value)
        if value.get("model_deferred") is True:
            prefs["model_deferred"] = True
        return prefs
    except (OSError, ValueError, TypeError, KeyError):
        return {}


def validated(value):
    if not isinstance(value, dict):
        raise ValueError("Invalid preferences")
    result = {}
    for field, low, high in (("max_agents", 1, 8), ("lean_slots", 0, 8), ("max_turns", 1, 1000000)):
        n = value[field]
        if type(n) is not int or not low <= n <= high:
            raise ValueError("Invalid " + field)
        result[field] = n
    if value["preset"] not in ("economy", "balanced", "performance"):
        raise ValueError("Invalid preset")
    result["preset"] = value["preset"]
    result["mode"] = "fast" if value["preset"] == "performance" else "economy"
    return result


def save(home, value, *, defer_model=False):
    """Persist only validated defaults. Does not modify any existing project."""
    from tenon.portable import private_dir
    from tenon.store import write

    prefs = validated(value)
    if defer_model:
        prefs["model_deferred"] = True
    home = Path(home)
    private_dir(home, parents=True)
    write(home / "preferences.json", prefs)
    return prefs
