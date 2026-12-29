"""Index named Lean declarations without starting Lean or reading files.

The caller supplies one trusted project file and its optional .ilean metadata at
a time. Resolution is a separate step so a name never causes a filesystem lookup.
"""

from collections import defaultdict
import json
import re

from .declarations import MODULE, _masked
from .monitor_data import _BINDERS, _NOTATION, _index_refs, _json

_NAME = r"(?:[^\W\d][\w']*|«[^»\n]+»)(?:\.(?:[^\W\d][\w']*|«[^»\n]+»))*"
_MODIFIER = r"(?:@\[[^\]]*\]|private|public|protected|local|scoped|noncomputable|unsafe|partial|nonrec|meta)"
_PREFIX = re.compile(rf"^(?:{_MODIFIER}(?:[ \t]+|$))*")
_KEYWORDS = "theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom|constant"
_HEADS = frozenset(_KEYWORDS.split("|"))
_DECL = re.compile(
    rf"({_KEYWORDS})"
    rf"\s+(?:\(priority\s*:=\s*[^)]*\)\s*)?({_NAME})(?=[\s:({{\[|]|$)"
)
_BOUNDARY = re.compile(
    r"(?:(?:namespace|section|end|open|import|export|include|omit|variable|universe|"
    r"attribute|notation|infix[lr]?|postfix|prefix|example|instance|mutual|deriving instance|"
    r"syntax|elab|macro|set_option|initialize)\b|#)"
)
_PRIVATE = re.compile(r"^_private\..*?\.\d+\.")
_LOCALS = re.compile(r"\b(?:have|let|suffices|obtain|r?intro|choose)[ \t]+([^\n]*)")
_PATTERNS = re.compile(r"\b(?:with|obtain|rintro|have)\s+⟨([^⟩\n]*)⟩")
_FIELDS = ("_uses", "_imports", "_scope", "_private", "_draft")


def _compiled(index, module, lines):
    """Bucket usages by owner once. The underlying monitor reader checks UTF-16
    columns, source spelling and field prefixes. Remove compiler-private prefixes
    only from the display/lookup name, never from the usage's owner.
    """
    spans, ranges, refs = {}, {}, defaultdict(dict)
    if (
        not index
        or index.get("module", module) != module
        or not isinstance(index.get("decls"), dict)
        or not isinstance(index.get("references", {}), dict)
    ):
        return spans, refs
    for owner, span in index.get("decls", {}).items():
        if not (
            isinstance(owner, str)
            and isinstance(span, list)
            and len(span) >= 8
            and all(isinstance(n, int) and n >= 0 for n in span[:8])
        ):
            continue
        _, _, end, col, row, left, last, right = span[:8]
        if row != last or not row <= end < len(lines):
            continue
        raw = lines[row].encode("utf-16-le")
        token = raw[left * 2 : right * 2].decode("utf-16-le", errors="ignore").removeprefix("_root_.")
        if not token or not (owner == token or owner.endswith("." + token)):
            continue
        end_line = lines[end].encode("utf-16-le")
        if not 0 < 2 * col <= len(end_line):
            continue
        spans[row, token] = owner, end, len(end_line[: 2 * col].decode("utf-16-le", errors="ignore"))
        ranges[owner] = (row, end)
    for key, entry in index.get("references", {}).items():
        if not isinstance(entry, dict) or not isinstance(entry.get("usages"), list):
            continue
        constant = _json(key).get("c")
        if not isinstance(constant, dict):
            continue
        name, mod = constant.get("n"), constant.get("m")
        if not isinstance(name, str) or not isinstance(mod, str):
            continue
        if name.startswith("_private."):
            key = json.dumps({"c": {"m": mod, "n": _PRIVATE.sub("", name)}})
        for loc in entry["usages"]:
            if (
                isinstance(loc, list)
                and len(loc) >= 5
                and isinstance(loc[4], str)
                and all(isinstance(n, int) and n >= 0 for n in loc[:4])
            ):
                first, last = ranges.get(loc[4], (1, 0))
                if first <= loc[0] <= loc[2] <= last:
                    refs[loc[4]].setdefault(key, {"usages": []})["usages"].append(loc)
    return spans, refs


def _commands(mask):
    """Group leading standalone modifiers/attributes with the next command."""
    pending, indent = None, None
    for row, raw in enumerate(mask):
        line = raw.strip()
        if not line:
            continue
        cmd = line[_PREFIX.match(line).end() :]
        if not cmd:
            if pending is None:
                pending = row
            continue
        start, pending = (row if pending is None else pending), None
        if cmd in _HEADS and row + 1 < len(mask):
            row += 1
            cmd += " " + mask[row].strip()
        decl = _DECL.match(cmd)
        depth = len(raw) - len(raw.lstrip())
        if decl:
            indent = depth
            yield start, row, cmd, decl
        elif _BOUNDARY.match(cmd) and (indent is None or depth <= indent):
            # An indented "set_option ... in" belongs to the current proof.
            indent = None
            yield start, row, cmd, decl


def parse_module(module: str, source: str, index: dict) -> list[dict]:
    """Return one block per named source declaration in file order.

    Exclude compiler-generated declarations, anonymous examples and doc comments.
    A partially built module can contain indexed and unindexed declarations.
    """
    source = source.replace("\r\n", "\n").replace("\r", "\n")
    lines, mask = source.split("\n"), _masked(source).split("\n")
    spans, refs = _compiled(index, module, lines)
    commands = list(_commands(mask))
    imports, blocks, scopes = [], [], []
    namespace, opened, notation, variables = "", [], {}, set()
    for i, (start, row, cmd, decl) in enumerate(commands):
        if not decl:
            words = cmd.split()
            action = words[0]
            if action == "import":
                imports.extend(t for t in words[1:] if t != "all" and MODULE.fullmatch(t))
            elif action in ("namespace", "section"):
                scopes.append((namespace, opened.copy(), notation.copy(), variables.copy()))
                if action == "namespace" and len(words) > 1:
                    namespace += words[1] + "."
            elif action == "end" and scopes:
                namespace, opened, notation, variables = scopes.pop()
            elif action == "open" and len(words) > 1 and words[1] != "scoped":
                if all(MODULE.fullmatch(t) for t in words[1:]):
                    opened.extend(words[1:])
            elif action == "variable":
                variables.update(v for group in _BINDERS.findall(cmd) for v in group.split())
            elif action == "notation" and (m := _NOTATION.match(lines[row].strip())):
                notation[m[1]] = lines[row].strip()
            continue

        keyword, word = decl.groups()
        absolute = word.startswith("_root_.")
        word = word.removeprefix("_root_.")
        name = word if absolute else namespace + word
        limit = commands[i + 1][0] if i + 1 < len(commands) else len(lines)
        compiled = spans.get((row, word))
        owner = None
        if (
            compiled
            and compiled[1] < limit
            and _PRIVATE.sub("", compiled[0]) == name
            and not mask[compiled[1]][compiled[2] :].strip()
            and not any(s.strip() for s in mask[compiled[1] + 1 : limit])
        ):
            owner, end, col = compiled
            name = _PRIVATE.sub("", owner)
        else:
            end = limit - 1
            while end > row and not mask[end].strip():
                end -= 1
            col = len(lines[end])
        code = "\n".join([*lines[start:end], lines[end][:col]]).rstrip()
        masked = "\n".join([*mask[start:end], mask[end][:col]])
        tokens = set(MODULE.findall(masked))
        private = bool(owner and owner.startswith("_private.")) or bool(
            re.search(r"\bprivate\b", masked.split(keyword, 1)[0])
        )
        block = dict(
            name=name,
            keyword=keyword,
            kind="theorem" if keyword in ("theorem", "lemma") else "definition",
            line=start + 1,
            end=end + 1,
            code=code,
            notation=[s for k, s in notation.items() if k in tokens],
            _imports=tuple(imports),
            _private=private,
        )
        if owner and "references" in index:
            by_owner = {"references": refs.get(owner, {})}
            block["_uses"] = _index_refs(by_owner, owner, lines, masked)
        else:
            body = cmd[decl.end() :] + "\n" + "\n".join(mask[row + 1 : end + 1])
            block["_draft"] = body
            block["_scope"] = (namespace, tuple(opened), variables.union(notation))
        blocks.append(block)
    return blocks


def _draft_references(block, names):
    """Resolve only unique, visible, earlier declarations. Never match a local
    binder, a similarly spelled constant, or an arbitrary unimported module."""
    namespace, opens, variables = block["_scope"]
    bound = set(variables)
    code = block["_draft"]
    for line in _LOCALS.findall(code):
        parameters = re.sub(r"\([^()]*\)", " ", line)
        bound.update(MODULE.findall(re.split(r"[:;]|\busing\b", parameters, 1)[0]))
    bound.update(v for group in _PATTERNS.findall(code) for v in MODULE.findall(group))
    bound.update(v for group in _BINDERS.findall(code) for v in group.split())
    prefixes = [namespace]
    while prefixes[-1]:
        head = prefixes[-1][:-1].rpartition(".")[0]
        prefixes.append(head + "." if head else "")
    opened = {p + s + "." for s in opens for p in prefixes}
    for token in dict.fromkeys(MODULE.findall(re.sub(r"«[^»\n]*»", " ", code))):
        # Generated wrappers use @_root_.A.foo. Absolute references bypass
        # namespace/open resolution, but the reader needs the original spelling.
        if token.startswith("_root_."):
            choices = names.get(token.removeprefix("_root_."), ())
            if len(choices) == 1:
                yield token, choices[0]
            continue
        if token.partition(".")[0] in bound:
            continue
        while token:
            local = next((names[p + token] for p in prefixes if p + token in names), None)
            choices = local or [b for p in opened for b in names.get(p + token, [])]
            if choices:
                if len(choices) == 1:
                    yield token, choices[0]
                break
            token = token.rpartition(".")[0]


def resolve_refs(blocks: list[dict], *, imports=None) -> None:
    """Connect supplied declarations, optionally through import-only modules.

    Scoped source lookups pass the exact module graph they were authorized
    to read. The monitor instead resolves across its registered workspaces.
    """
    symbols, modules = defaultdict(list), defaultdict(list)
    for block in blocks:
        symbols[block["module"], block["name"]].append(block)
        modules[block["module"]].append(block)

    def indexed(block):
        for token, name, module in block["_uses"]:
            matches = symbols.get((module, name), [])
            local = [b for b in matches if b["workspace"] == block["workspace"]]
            candidates = local or matches
            if len(candidates) == 1:
                yield token, candidates[0]

    def visible(block):
        names = defaultdict(list)
        local_order = []
        visited, todo = set(), [block["module"]]
        while todo:
            mod = todo.pop()
            if mod in visited:
                continue
            visited.add(mod)
            options = modules.get(mod, [])
            local = [b for b in options if b["workspace"] == block["workspace"]]
            if imports is not None:
                todo.extend(imports.get((block["workspace"], mod), ()))
                candidates = local
            else:
                candidates = local or options
            if not candidates or len({b["workspace"] for b in candidates}) != 1:
                continue
            if imports is None:
                todo.extend(candidates[0].get("_imports", ()))
            if mod == block["module"]:
                local_order = sorted(candidates, key=lambda b: b["line"])
            else:
                for target in candidates:
                    if not target.get("_private"):
                        names[target["name"]].append(target)
        return names, local_order

    # Source blocks normally arrive in file order. Advance a single visible
    # prefix per file instead of rebuilding its symbol map for each declaration.
    last, line = None, -1

    def draft(block):
        nonlocal last, line, cursor, names, local_order
        key = block["workspace"], block["module"]
        if key != last or block["line"] < line:
            names, local_order = visible(block)
            last, cursor = key, 0
        line = block["line"]
        while cursor < len(local_order) and local_order[cursor]["line"] < line:
            target = local_order[cursor]
            names[target["name"]].append(target)
            cursor += 1
        return _draft_references(block, names)

    cursor, names, local_order = 0, {}, []
    for block in blocks:
        edges = {}
        candidates = indexed(block) if "_uses" in block else draft(block) if "_draft" in block else ()
        for token, target in candidates:
            uid = target["id"]
            if uid == block["id"]:
                continue
            if uid not in edges:
                edges[uid] = dict(id=uid, token=token)
            elif token != edges[uid]["token"]:
                aliases = edges[uid].setdefault("aliases", [])
                if token not in aliases:
                    aliases.append(token)
        block["refs"] = list(edges.values())
    for block in blocks:
        for key in _FIELDS:
            block.pop(key, None)
