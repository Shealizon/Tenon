"""Workspace-local project collections. Membership never moves a proof or edits its journal."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
import re
from uuid import uuid4

from tenon.portable import file_lock, open_local, private_dir
from tenon.store import write

from . import monitor_data as monitor
from .report import usage_segments
from .state import RUN_ID, RunError, run_ids, run_path

COLORS = ("blue", "violet", "teal", "amber", "rose", "slate")
ICONS = ("collection", "folder", "book", "layers", "target", "tree", "star")
STALE = "项目集已更新，请刷新后重试"
INVALID = "项目集设置无效"
MISSING = "项目集不存在，请重新选择"


def read(home):
    path = Path(home) / "collections.json"
    try:
        if path.is_symlink():
            raise ValueError
        if not path.exists():
            return dict(version=0, groups=[], members={})
        if not path.is_file() or path.stat().st_size > 32 * 1024 * 1024:
            raise ValueError
        data = json.loads(path.read_text(encoding="utf-8"))
        if type(data["version"]) is not int or not isinstance(data["groups"], list):
            raise ValueError
        _validate(data["groups"], data["members"])
        return data
    except (KeyError, TypeError, ValueError, AttributeError, OSError):
        raise RunError("无法读取本机项目集") from None


def _name(text):
    # Keep joiners inside names (e.g. emoji and Persian names).
    edge = r"[\s\u200b-\u200d\ufeff]"
    return re.sub(rf"^{edge}+|(?<!{edge}){edge}+$", "", text)


def _clean(fields):
    name, description = fields.get("name"), fields.get("description", "")
    icon, color = fields.get("icon", ICONS[0]), fields.get("color", "blue")
    name = _name(name) if isinstance(name, str) else ""
    if (
        not 1 <= len(name) <= 64
        or not re.sub(r"[\u200c\u200d]", "", name).isprintable()
        or not isinstance(description, str)
        or len(description) > 600
        or any(not line.isprintable() for line in description.split("\n"))
        or icon not in ICONS
        or color not in COLORS
    ):
        raise RunError(INVALID)
    return dict(name=name, description=description.strip(), color=color, icon=icon)


def _validate(groups, members):
    seen, names = set(), set()
    for group in groups:
        if not re.fullmatch(r"[0-9a-f]{32}", group["id"]) or group["id"] in seen:
            raise RunError(INVALID)
        name = _clean(group)["name"].casefold()
        if name in names:
            raise RunError("已有同名项目集")
        names.add(name)
        seen.add(group["id"])
    if not isinstance(members, dict) or any(
        not RUN_ID.fullmatch(k) or v not in seen for k, v in members.items()
    ):
        raise RunError(INVALID)


@contextmanager
def _edit(home):
    home = Path(home)
    private_dir(home, parents=True)
    fd = open_local(home / ".collections.lock", os.O_CREAT | os.O_RDWR)
    try:
        file_lock(fd)
        data = read(home)
        before = data["version"]
        yield data
        if data["version"] != before:
            _validate(data["groups"], data["members"])
            write(home / "collections.json", data)
    finally:
        os.close(fd)


def _bump(data):
    data["version"] += 1
    data.pop("undo", None)


def forget(home, ids):
    """Remove orphaned memberships, including any retained in the last undo batch."""
    if not (Path(home) / "collections.json").exists():
        return
    with _edit(home) as data:
        removed = set(ids)
        if removed.intersection(data["members"]) or removed.intersection(
            data.get("undo", {}).get("members", {})
        ):
            for key in removed:
                data["members"].pop(key, None)
            _bump(data)


def group(home, key):
    for item in read(home)["groups"]:
        if item["id"] == key:
            return item
    raise RunError(MISSING)


def attach(home, key, dest):
    """Bind a newly created run. A concurrently dissolved group leaves the run unassigned."""
    with _edit(home) as data:
        if any(item["id"] == dest for item in data["groups"]) and run_path(home, key).exists():
            data["members"][key] = dest
            _bump(data)


def _item(home, key, *, usage=False):
    with monitor._read(home, key) as (folder, db, row):
        if not monitor._local_owner(folder, db):
            raise RunError("仅项目所有者可操作")
        config = monitor._json(row["config"])
        if usage:
            return dict(id=key, usage=usage_segments(db, key, config))
        request = config.get("request") or row.get("statement") or row["goal"]
        title = monitor._visible(config.get("title") or request, 80, boundary=None)
        return dict(
            id=key,
            title=title,
            summary=monitor._visible(request, 160, boundary=None),
            archived=bool(config.get("archived")),
            state=row["state"],
        )


def _projects(home, ids=None, *, usage=False):
    for key in ids if ids is not None else run_ids(home):
        try:
            yield _item(home, key, usage=usage)
        except (RunError, TypeError, ValueError, KeyError):
            continue


def _rollup(rows):
    # A fork only ever retains a prefix of each ancestor's own work.
    # The longest prefix covers all siblings, even if the ancestor has moved.
    origins = {}
    fields = ("turns", "tokens", "cents")
    result = dict(count=len(rows), partial=False, uncertain=False, shared=False)
    for totals, parts in rows:
        result["partial"] |= totals["partial"] or totals["cost_partial"]
        for part in parts:
            if len(rows) > 1 and part.get("uncertain"):
                result["uncertain"] = True
            previous = origins.get(part["id"])
            if previous:
                result["shared"] = True
                if previous["through"] > part["through"]:
                    previous, part = part, previous
                if previous["through"] == part["through"] and previous != part:
                    result["uncertain"] = True
                if any(previous[k] > part[k] for k in fields):
                    result["uncertain"] = True
            origins[part["id"]] = part
    if not result["uncertain"]:
        for key in fields:
            result[key] = sum(part[key] for part in origins.values())
    return result


def overview(home):
    data = read(home)
    usage, groups = {}, {}
    for p in _projects(home, usage=True):
        key = p["id"]
        usage[key] = p["usage"][0]
        if dest := data["members"].get(key):
            groups.setdefault(dest, []).append(p["usage"])
    return dict(_public(data), usage=usage, group_usage={k: _rollup(v) for k, v in groups.items()})


def example_links(data):
    """Only the original collection can be the shortcut. Never match a user folder by name."""
    imports = data.get("imports", {})
    history = data.get("exampleHistory", [])
    if not isinstance(imports, dict) or not isinstance(history, list):
        raise RunError(INVALID)
    group = next((g for g in data["groups"] if g["id"] == imports.get("group")), None)
    if group:
        # 0.20 did not record the original, localized name.
        original = imports.get("name")
        if original is None:
            if not re.fullmatch(r"(?:Examples|示例项目)(?: [0-9]+)?", group["name"]):
                group = None
        elif group["name"] != original:
            group = None
    ids = sorted({v for v in (*history, *imports.values()) if isinstance(v, str) and RUN_ID.fullmatch(v)})
    return dict(group=group["id"] if group else "", ids=ids)


def _order(data):
    """Keep creation order intact, including when a group is added or dissolved."""
    ids = [g["id"] for g in data["groups"]]
    existing = set(ids)
    ordered = list(dict.fromkeys(k for k in data.get("order", ()) if k in existing))
    seen = set(ordered)
    return ordered + [k for k in ids if k not in seen]


def _public(data):
    result = {k: data[k] for k in ("version", "groups", "members")}
    result["examples"] = example_links(data)
    result["order"] = _order(data)
    # The unassigned section is a view. It must never become a membership ID.
    result["unassigned_at"] = data.get("unassigned_at", len(result["order"]))
    result["sort"] = data.get("sort", "recent")
    if data.get("undo"):
        result["undo"] = data["undo"]["id"]
    return result


def dispatch(home, data):
    """Update a whole batch against one displayed revision. Pilot itself only proposes."""
    if not isinstance(data, dict) or not isinstance(data.get("id", ""), str):
        raise RunError(INVALID)
    action = data.get("action")
    if action == "list":
        return overview(home) if data.get("usage") else _public(read(home))
    if action not in ("save", "dissolve", "move", "undo", "sort") or type(data.get("version")) is not int:
        raise RunError(INVALID)
    moves = data.get("moves", [])
    fresh = data.get("create", [])
    if action == "move":
        if (
            not isinstance(moves, list)
            or not isinstance(fresh, list)
            or not moves
            and not fresh
            or len(fresh) > 100
            or len(moves) > 5000
        ):
            raise RunError(INVALID)
        # Don't acquire journal locks inside the workspace lock.
        selected = set()
        for move in moves:
            key = move.get("id") if isinstance(move, dict) else None
            if not isinstance(key, str) or not RUN_ID.fullmatch(key) or key in selected:
                raise RunError(INVALID)
            if not isinstance(move.get("to"), str):
                raise RunError(INVALID)
            _item(home, key)
            selected.add(key)
    with _edit(home) as state:
        if state["version"] != data["version"]:
            raise RunError(STALE)
        groups, members = state["groups"], state["members"]
        existing = {g["id"]: g for g in groups}
        if action == "sort":
            mode = data.get("sort")
            if mode not in ("recent", "size", "name", "custom"):
                raise RunError(INVALID)
            if "unassigned_at" in data and "order" not in data:
                raise RunError(INVALID)
            if "order" in data:
                ids = data["order"]
                if (
                    mode != "custom"
                    or not isinstance(ids, list)
                    or len(ids) != len(existing)
                    or any(not isinstance(key, str) for key in ids)
                    or set(ids) != set(existing)
                ):
                    raise RunError(INVALID)
                previous = dict(
                    id=uuid4().hex,
                    groups=groups,
                    members=members,
                    order=_order(state),
                    sort=state.get("sort", "recent"),
                )
                position = data.get("unassigned_at", state.get("unassigned_at", len(ids)))
                if type(position) is not int or not 0 <= position <= len(ids):
                    raise RunError(INVALID)
                previous["unassigned_at"] = state.get("unassigned_at", len(ids))
                state.update(order=ids, undo=previous)
                if position == len(ids):
                    state.pop("unassigned_at", None)
                else:
                    state["unassigned_at"] = position
            state["sort"] = mode
            state["version"] += 1
            return _public(state)
        if action == "undo":
            last = state.get("undo", {})
            if not last or last["id"] != data.get("undo"):
                raise RunError(STALE)
            _bump(state)
            state.update(groups=last["groups"], members=last["members"])
            if "order" in last:
                state["order"] = last["order"]
            if "unassigned_at" in last:
                if last["unassigned_at"] == len(last["groups"]):
                    state.pop("unassigned_at", None)
                else:
                    state["unassigned_at"] = last["unassigned_at"]
            if "sort" in last:
                state["sort"] = last["sort"]
            if "imports" in last:
                state["imports"] = last["imports"]
        else:
            links = example_links(state)
            previous = dict(
                id=uuid4().hex,
                groups=groups.copy(),
                members=members.copy(),
                order=_order(state),
                unassigned_at=state.get("unassigned_at", len(groups)),
            )
            _bump(state)
            if action == "save":
                fields = _clean(data)
                key = data.get("id", "")
                if not key:
                    groups.append(dict(id=uuid4().hex, **fields))
                elif key in existing:
                    groups[groups.index(existing[key])] = dict(id=key, **fields)
                else:
                    raise RunError(MISSING)
            elif action == "dissolve":
                key = data.get("id")
                if key not in existing:
                    raise RunError(MISSING)
                groups.remove(existing[key])
                state["members"] = {run: v for run, v in members.items() if v != key}
            else:
                targets = {key: key for key in existing}
                for item in fresh:
                    key = item.get("id") if isinstance(item, dict) else None
                    if not isinstance(key, str) or not re.fullmatch(r"new\d+", key) or key in targets:
                        raise RunError(INVALID)
                    targets[key] = uuid4().hex
                    groups.append(dict(id=targets[key], **_clean(item)))
                for move in moves:
                    key, dest = move["id"], move.get("to")
                    if not run_path(home, key).exists():
                        raise RunError(STALE)
                    if dest == "":
                        members.pop(key, None)
                    elif dest in targets:
                        members[key] = targets[dest]
                    else:
                        raise RunError(MISSING)
            # Rename or dissolve releases the shortcut permanently, even if the
            # same name is used again. Only an explicit Undo restores that link.
            if "imports" in state and (not links["group"] or not example_links(state)["group"]):
                previous["imports"] = state.pop("imports")
                state["exampleHistory"] = links["ids"]
            if "unassigned_at" in state:
                keep = set(_order(state))
                state["unassigned_at"] = sum(
                    key in keep for key in previous["order"][: previous["unassigned_at"]]
                )
            state["undo"] = previous
        if "order" in state:
            state["order"] = _order(state)
    return _public(state)


def context(home, *, organize=False):
    """Bounded collection descriptions and sample titles. Never include files or chats."""
    data = read(home)
    example = example_links(data)["group"]
    groups = [g for g in data["groups"] if organize or g["id"] != example][-40:]
    if not groups and not organize:
        return {}
    rows = []
    samples = {}
    # Routine commission suggestions only read projects already in collections.
    keys = None
    if not organize:
        shown = {g["id"] for g in groups}
        keys = (
            key
            for key, dest in reversed(data["members"].items())
            if dest in shown and len(samples.get(dest, [])) < 2
        )
    for p in _projects(home, keys):
        if p["archived"]:
            continue
        dest = data["members"].get(p["id"], "")
        if dest and len(samples.setdefault(dest, [])) < 2:
            samples[dest].append(p["title"])
        if organize:
            rows.append(
                dict(id=p["id"], title=p["title"], summary=p["summary"], collection=dest, state=p["state"])
            )
            if len(rows) == 60:
                break
    return dict(
        groups=[
            dict(
                id=g["id"],
                name=monitor._visible(g["name"], 64, boundary=None),
                description=monitor._visible(g["description"], 200, boundary=None),
                examples=samples.get(g["id"], []),
            )
            for g in groups
        ],
        projects=rows,
    )


def proposal(home, run, op):
    """Return a reviewable list, with names and source memberships resolved locally."""
    data = read(home)
    if len(op["create"]) > 50 or len(op["moves"]) > 500:
        raise RunError("请分批整理项目集")
    names = {g["name"].casefold(): g["id"] for g in data["groups"]}
    allowed = set(names.values())
    create, rows = [], []
    for item in op["create"]:
        fields = _clean(item)
        if fields["name"].casefold() in names:
            continue
        key = "new" + str(len(create))
        names[fields["name"].casefold()] = key
        fields["color"] = COLORS[len(create) % len(COLORS)]
        create.append(dict(id=key, **fields))
    seen = set()
    for move in op["moves"]:
        key = move["id"]
        dest = _name(move["collection"])
        if not dest and move["collection"]:
            raise RunError(INVALID)
        dest = dest if not dest or dest in allowed else names.get(dest.casefold())
        if dest is None or key in seen:
            raise RunError(INVALID)
        item = _item(home, key)
        if item["archived"]:
            continue
        seen.add(key)
        if data["members"].get(key, "") != dest:
            rows.append(
                dict(
                    id=key,
                    title=item["title"],
                    to=dest,
                    reason=monitor._visible(move["reason"], 160, boundary=None),
                )
            )
    return dict(
        type="action",
        action="organize_collections",
        run=run,
        proposal=uuid4().hex,
        params=dict(version=data["version"], create=create, moves=rows),
    )
