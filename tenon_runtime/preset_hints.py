"""Read-only routing hints from the active project's frozen preset. No proof edges."""

from functools import lru_cache
import re
import sys

from tenon.kernel_gate import fingerprint
from tenon.store import digest
from .declarations import MODULE, ProofError, _DECL, _masked, _signature_parts, module_imports, module_name
from .declarations import check_signature, outputs, reject_commands, source_header
from .proof import META, inside, read
from .state import RunError


_PREVIEW = 600
_ELISION = " …〔声明头已截短〕… "
_GLYPHS = str.maketrans({"→": "->", "↔": "<->", "≤": "<=", "≥": ">="})


def _header(code, name):
    # Match the proof.declare input bound. Never look in a proof for another
    # declaration with a more specific spelling. Named arguments are unsupported.
    end = code.find(":=", 0, 200_000)
    if end < 0:
        return None
    prefix = code[:end + 2]
    if _masked(prefix) != prefix:
        return None
    return source_header(prefix, name, limit=len(prefix))


def _interfaces(path, stamp, checksum):
    from .monitor_library import _read_bytes
    from .lean_index import parse_module

    data = _read_bytes(path, stamp)
    if not data or digest(data) != checksum:
        raise ValueError("preset source changed")
    if path.suffix != ".lean" or path.name == "lakefile.lean":
        return {}
    headers = {}
    for block in parse_module(path.stem, data.decode(), {}):
        name = block["name"]
        if name in headers:
            headers[name] = None  # Ambiguous even if only one occurrence has a readable header.
            continue
        headers[name] = ()  # Present, but not necessarily a candidate (e.g. a definition).
        if not block["_private"] and block["kind"] == "theorem":
            header = _header(block["code"], name)
            if shape := _shape(header):
                headers[name] = _keys(shape), _preview(header)
    return headers


# macOS ctime covers same-size edits with a restored mtime. On other systems
# re-read the pinned bytes. Never cache proof bodies or verification outcomes.
_cached_interfaces = lru_cache(maxsize=96)(_interfaces)


# Only a lexical filter for ordinary named lambdas. Keep every arrow and binder
# in the comparison; in particular do not infer alpha or type equivalence.
_BINDER_TOKENS = 2048
_TYPE_DEPTH = 32
_RESERVED = frozenset(
    "if then else with return import open section variable structure class inductive opaque "
    "constant public protected noncomputable in as rec apply intro cases refine simp".split()
)


def _binder_tokens(text):
    """Consume each name, numeral or punctuation once, including unsupported tokens."""
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        start = i
        if text.startswith("->", i):
            i += 2
        elif text[i].isalnum() or text[i] in "_'.":
            while i < len(text) and (text[i].isalnum() or text[i] in "_'."):
                i += 1
        else:
            i += 1
        yield text[start:i], start == 0 or text[start - 1].isspace()


def _ordinary_binders(text):
    """Check named binders and their annotations in one pass, without parsing terms."""
    # The outer (x : T) belongs to the binder. Only parentheses in T count
    # toward depth; complete means a group can close without a missing operand.
    grouped = typed = named = complete = False
    depth = 0
    for count, (token, spaced) in enumerate(_binder_tokens(text), 1):
        if count > _BINDER_TOKENS or token in _RESERVED:
            return False
        if token == ")" and not depth:
            if not grouped or not complete:
                return False
            grouped = typed = named = False
        elif not typed:
            if token == "(" and not grouped:
                grouped, named, complete = True, False, False
            elif token == ":" and named:
                typed, complete = True, False
            elif (not complete or spaced) and "." not in token and (token[0].isalpha() or token[0] == "_"):
                named = complete = True
            else:
                return False
        elif token == ")":
            if not complete:
                return False
            depth -= 1
        elif token in ("→", "->", "×") or (depth and token in (",", "+", "-", "*", "^")):
            if not complete:
                return False
            complete = False
        elif complete and not spaced:
            return False
        elif token == "(":
            if depth >= _TYPE_DEPTH:
                return False
            depth += 1
            complete = False
        elif token.isascii() and token.isdecimal():
            complete = True
        elif all(part and (part[0].isalpha() or part[0] == "_") for part in token.split(".")):
            complete = True
        else:
            return False
    return complete and not grouped and not depth


_FUN_OR_ARROW = re.compile(r"(?<![\w'.])fun(?![\w'.])|=>")
_BODY_START = re.compile(r"\s*[^\s,;:)\]}⦄⟩=>]")


def _ordinary_lambdas(tail):
    """Each => needs its own complete fun binder list and a term after it."""
    if re.search(
        r"(?m)^[ \t]*\|[^|\n]*$|\|\s*fun\b|[;\x60]|\b(?:match|where|have|suffices|show|from|calc|do|"
        r"exact|theorem|lemma|def|example|instance|abbrev|private|namespace|end)\b",
        tail,
    ):
        return False
    start = None
    for token in _FUN_OR_ARROW.finditer(tail):
        if token[0] == "fun":
            if start is not None:
                return False
            start = token.end()
            continue
        if start is None or not _BODY_START.match(tail, token.end()):
            return False
        if not _ordinary_binders(tail[start : token.start()]):
            return False
        start = None
    return start is None


def _shape(header):
    if not header or not header.startswith(("theorem ", "lemma ")):
        return None
    decl = _DECL.match(header)
    if not decl:
        return None
    tail = header[decl.end():].strip()
    if re.search(r"«|\b(?:let|by)\b|:=", tail):
        return None
    try:
        if "=>" in tail:
            reject_commands(tail)
            if not _ordinary_lambdas(tail):
                return None
            check_signature(dict(header=header, decl=decl["name"]))
        binders, result = _signature_parts(tail)
    except ProofError:
        return None
    return tuple(" ".join(b.split()) for b in binders), " ".join(result.split())


def _simple(shape):
    """Only rename simple explicit variables, never nested or implicit binders."""
    params, result = shape
    aliases, types = {}, []
    for param in params:
        match = re.fullmatch(r"\(([A-Za-z]\w*)\s*:\s*([\w.]+)\)", param)
        if not match or match[1] in aliases or match[2] in aliases:
            return None
        aliases[match[1]] = str(len(types))
        types.append(match[2])
    if re.search(r"∀|∃|λ|↦|\bfun\b|[«»']", result):
        return None
    tokens = re.findall(r"[\w.]+|[^\w\s]", result)
    return types, [(t in aliases, aliases.get(t, t)) for t in tokens]


def _preview(header):
    if len(header) <= _PREVIEW:
        return dict(header=header)
    half = (_PREVIEW - len(_ELISION)) // 2
    return dict(header=header[:half] + _ELISION + header[-half:], truncated=True)


def _signature(shape):
    simple = _simple(shape)
    return fingerprint(shape), fingerprint(simple) if simple else None


def _keys(shape):
    """Cache bounded comparison keys, never the full long signature or its tokens."""
    args, conclusion = shape
    without_last = None
    if args and re.fullmatch(r"\(\w+\s*:\s*.+\)", args[-1]):
        without_last = _signature((args[:-1], conclusion))
    # Glyph variants are weak search leads only. No type or alias resolution.
    spelling = fingerprint([v.translate(_GLYPHS) for v in (*args, conclusion)])
    return _signature(shape), without_last, fingerprint(conclusion), spelling


def _rank(wanted, found):
    (exact, simple), _, conclusion, spelling = wanted
    (other, renamed), without_last, result, glyphs = found
    if exact == other:
        return 0
    if simple and simple == renamed:
        return 1
    if without_last and (exact == without_last[0] or (simple and simple == without_last[1])):
        return 2
    if conclusion == result or spelling == glyphs:
        return 3
    return None


def _scan(project, key, cfg, plan):
    from .monitor_library import _stamp

    pin, index, ws = cfg["preset"], project.imports, project.environment
    target = project.targets.get(key)
    if (
        not index or not ws or not pin["id"] or type(pin["version"]) is not int or pin["version"] < 1
        or fingerprint([pin, index]) != cfg["preset_digest"]
        or key in cfg.get("fixed", ()) or key in plan.retired
        or plan.states.get(key) not in ("prove", "compose", "split")
        or (target and (target["workspace"] != ws or target.get("refutes") or target.get("kind") == "definition"))
    ):
        return {}
    meta = read(inside(project.root, META))
    if meta.get("imports") != index or meta.get("environment") != ws or meta["targets"].get(key) != target:
        return {}
    wanted = _shape(_header(target["header"], target["decl"])) if target else None
    if target and not wanted:
        return {}
    if wanted:
        wanted = _keys(wanted)
    imported = module_imports(target["header"]) if target else set()
    statement = " ".join(plan.goals[key]["statement"].split())
    excluded = {s["decl"] for s in (cfg.get("revision_contract") or {}).get("sources", ())
                if s["mode"] == "exclude"}
    excluded.update(part["decl"] for t in project.targets.values() for part in outputs(t))
    public, files = index["public"], index["files"]
    known, stamps = {}, {}
    loader = _cached_interfaces if sys.platform == "darwin" else _interfaces
    for name, checksum in files.items():
        space, _, relative = name.partition("/")
        path = inside(project._workspace(space), relative)
        stamp = stamps[path] = _stamp(path)
        if not stamp:
            return {}
        interfaces = loader(path, stamp, checksum)
        if space != ws:
            continue
        for decl in interfaces.keys() & public.keys():
            if decl in known or interfaces[decl] is None:
                excluded.add(decl)
            known[decl] = relative, interfaces[decl]
    candidates = []
    for name, info in public.items():
        file = info["file"]
        if (name in excluded or info["kind"] not in ("lemma", "theorem") or not MODULE.fullmatch(name)
                or not re.fullmatch(r"[0-9a-f]{64}", info["header"])
                or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", file)):
            continue
        module = module_name(file)
        if not MODULE.fullmatch(module) or target and target["file"] == file:
            continue
        source = known.get(name)
        if not source or source[0] != file or not source[1]:
            continue
        keys, preview = source[1]
        if wanted:
            rank = _rank(wanted, keys)
        else:
            # No Lean target yet. An exact statement is a lead, never a type test.
            rank = 3 if statement and statement == " ".join(info["statement"].split()) else None
        if rank is None:
            continue
        todo, seen = [name], set()
        while todo:
            dep = todo.pop()
            if dep in excluded or dep not in public:
                break
            if dep not in seen:
                seen.add(dep)
                todo.extend(public[dep]["calls"])
        else:
            candidates.append((rank, module not in imported, name, module, preview))
    if not candidates or any(_stamp(p) != s for p, s in stamps.items()):
        return {}
    labels = ("签名文本相同", "参数改名候选", "另需参数或前提", "仅相似")
    return dict(
        preset_candidates=[
            dict(decl=name, module=module, **preview, match=labels[rank],
                 imported=not missing, version=pin["version"])
            for rank, missing, name, module, preview in sorted(candidates)[:3]
        ],
        preset_hint=(
            "仅供核对，签名文本相同也不保证类型相同。声明前可按需导入对应模块，已有声明先用 lean.types 确认类型与前提。"
            "不要将预设名填入 route.reuse 或 leanblock.use。仍须实际调用全部指定依赖，"
            "预设调用以核验回执为准。"
        ),
    )


def candidates(project, key, cfg, plan):
    if not cfg.get("preset_digest"):
        return {}
    try:
        return _scan(project, key, cfg, plan)
    except (OSError, RunError, ProofError, ValueError, TypeError, KeyError, AttributeError, RecursionError):
        return {}
