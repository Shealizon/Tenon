"""Typed declaration templates and restricted, append-only Lean candidates.

Rendering a candidate is independent of all writes, agent identities and
acceptance decisions. These input checks do not sandbox Lean or Lake.
"""

import hashlib
from pathlib import Path
import re
import textwrap
import unicodedata


MODULE = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")


class ProofError(RuntimeError):
    """A candidate, project boundary, or Tenon command needs attention."""


class StaleCandidate(ProofError):
    """A change of inputs is not a failed mathematical attempt."""


def file_key(path):
    return "file", unicodedata.normalize("NFC", path).casefold()


def names_for(part):
    """Lean names are case sensitive. Portable module paths must also work on macOS."""
    decl = unicodedata.normalize("NFC", part["decl"].removeprefix("_root_."))
    return {file_key(part["file"]), ("decl", decl)}


def outputs(target):
    return [target, *target.get("modules", [])]


def reservations(target):
    names = set().union(*(names_for(part) for part in outputs(target)))
    if target.get("core"):
        names.update(names_for(target["core"]))
    return names


def reject_commands(source, *, body=False):
    """Reject accidental metaprogramming. This is not a Lean sandbox."""
    if not isinstance(source, str) or "\x00" in source:
        raise ProofError("expected Lean source text")
    pattern = (
        r"#|\b(?:unsafe|axiom|sorry|sorryAx|admit|native_decide|run_tac|run_cmd|run_elab|"
        r"elab|elab_rules|macro|macro_rules|syntax|IO|extern|initialize|"
        r"builtin_initialize|implemented_by|set_option|attribute|evalTerm|"
        r"liftIO|liftM|unhygienic|include_str|include_bytes)\b"
    )
    if re.search(pattern, source):
        raise ProofError("unexpected command or placeholder in Lean source")
    if body and re.search(
        r"(?m)^\s*(?:(?:public|private|protected|noncomputable)\s+)*(?:@\[|(?:import|namespace|end|section|def|"
        r"theorem|lemma|example|instance|opaque|inductive|structure|"
        r"variable|class|abbrev|notation|universe)\b)",
        source,
    ):
        raise ProofError("return only the tactics after := by")


_DECL = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|public)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev)[ \t]+(?P<name>[\w.']+)(?=[\s:({\[])"
)


def _split_assignment(source):
    """Split at the first := other than a Lean named argument (n := ...)."""
    for token in re.finditer(r"\(\s*[^\W\d][\w']*\s*:=|:=", source):
        if token[0] == ":=":
            return source[: token.start()], token[0], source[token.end() :]
    return source, "", ""


def source_header(source, decl, *, limit=3000):
    """Extract a declaration prefix conservatively. Never scan for a later ':= by'."""
    entries = list(_DECL.finditer(source))
    exact = [m for m in entries if m["name"] == decl]
    candidates = exact or [m for m in entries if decl.endswith("." + m["name"])]
    if len(candidates) != 1:
        return None
    match = candidates[0]
    boundary = next((m.start() for m in entries if m.start() > match.start()), len(source))
    prefix, sep, _ = _split_assignment(source[match.start() : min(boundary, match.start() + limit)])
    # Equation-style declarations normally have no `:=` delimiter. A line
    # starting with `|` is also valid inside a type, for example a multiline
    # absolute value expression. Do not reject it here. `where`, `end`, and a
    # second `example` still mean that the prefix is not a single interface.
    if not sep or re.search(r"(?m)^\s*(?:where\b|end\b|example\b)", prefix):
        return None
    return prefix.strip()


def dynamic_target(target):
    """Validate a single named claim or definition without its implementation."""
    if not isinstance(target, dict) or not all(
        isinstance(target.get(k), str) for k in ("workspace", "file", "decl", "header")
    ):
        raise ProofError("expected workspace, file, decl and header strings")
    result = dict(target)
    header = result["header"].rstrip()
    reject_commands(header)
    declarations = list(_DECL.finditer(header))
    if len(declarations) != 1 or not header.endswith(":= by"):
        raise ProofError("provide a single theorem, lemma or definition ending in := by")
    command = declarations[0]
    before = header[: command.start()]
    definition = re.match(r"\s*(?:noncomputable[ \t]+)?def[ \t]+", command[0])
    # Permit the optional modifier only on the actual def command.
    rest = before + header[command.start() + definition.end() :] if definition else header
    if re.search(
        r"--|/-|-/|@\[|\b(?:example|def|instance|opaque|inductive|"
        r"structure|class|abbrev|notation|private|protected|public|"
        r"noncomputable|section|end)\b",
        rest,
    ):
        raise ProofError("unsupported declaration or command in target")
    if definition:
        result["kind"] = "definition"
    elif result.get("kind") == "definition":
        raise ProofError("定义任务需要 def 或 noncomputable def")
    signature = header[command.end() : -len(":= by")]
    if ":" not in signature:
        raise ProofError(f"{target['decl']} 缺少显式的结果类型")
    if ":=" in header[: -len(":= by")]:
        if _split_assignment(header)[2] != " by":
            raise ProofError(
                f"{target['decl']} 声明头中仅末尾能有 := by。请将 let 绑定移到正文或改成独立定义"
            )
        # In particular, a named argument's colon is not a result type.
        _signature_parts(signature.strip())
    unexpected = re.search(r"\b(?:theorem|lemma|import|open|variable|namespace|by)\b", signature)
    if unexpected:
        raise ProofError(
            f"{target['decl']} 类型中出现 {unexpected[0]}，声明头只允许一个显式类型，不可夹带证明"
        )
    namespaces = []
    for line in map(str.strip, before.splitlines()):
        if not line:
            continue
        directive, _, content = line.partition(" ")
        if directive == "namespace" and MODULE.fullmatch(content):
            namespaces.append(content)
        elif directive not in ("import", "open", "variable") or not content.strip():
            raise ProofError("unsupported directive in a proposed header")
    decl = result["decl"]
    if ".".join([*namespaces, command["name"]]) != decl:
        raise ProofError("the declaration name differs from the header")
    ends = "\n".join("end " + name for name in reversed(namespaces))
    if "suffix" in result and result["suffix"].strip() != ends:
        raise ProofError("the footer must only close declared namespaces")
    result["suffix"] = ends
    if definition:
        if re.search(r"(?m)^\s*variable\b", before):
            raise ProofError("定义参数请显式写入声明")
        # Check the full function type, even when the return type does not
        # mention all arguments. A definition can be noncomputable.
        ty = _proposition(signature.strip())
        if not result.get("check"):
            result["check"] = (
                f"import {module_name(result['file'])}\n{before}"
                f"noncomputable example : {ty} := @{decl}\n{ends}"
            )
    elif not result.get("check"):
        result["check"] = (
            f"import {module_name(result['file'])}\n{before}{_claim_example(signature.strip(), decl)}{ends}"
        )
    return result


_PAIRS = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


def check_signature(target):
    """Cheap feedback before freezing a proposed interface. Lean still checks the type."""
    text = re.sub("«[^»\n]*»", lambda m: " " * len(m[0]), _masked(target["header"]))
    command = _DECL.search(text)
    if not command:
        raise ProofError(f"{target['decl']} 缺少声明")

    def error(pos, message):
        line = text.count("\n", 0, pos) + 1
        column = pos - text.rfind("\n", 0, pos)
        raise ProofError(f"{target['decl']} 第 {line} 行第 {column} 列 · {message}")

    stack = []
    in_result = False
    for pos in range(command.start("name"), len(text)):
        char = text[pos]
        if char in _PAIRS:
            stack.append((pos, _PAIRS[char]))
        elif char in _PAIRS.values():
            if not stack or stack.pop()[1] != char:
                error(pos, f"括号 {char} 不匹配")
        elif not stack and not in_result and char == ",":
            error(pos, "声明参数后需要冒号，不能使用逗号")
        elif not stack and char == ":":
            in_result = True
        elif "\u1e00" <= char <= "\u1eff":
            # Lean's isLetterLike excludes Latin Extended Additional.
            error(pos, f"标识符含未转义字符 {char}，请使用 ASCII 名称或 «{char}»")
    if stack:
        pos, close = stack[-1]
        error(pos, f"括号未闭合，缺少 {close}")


def _signature_parts(signature):
    """Split the explicit telescope from the result, preserving Lean syntax."""
    binders = []
    while signature and signature[0] in _PAIRS:
        stack = []
        for pos, char in enumerate(signature):
            if char in _PAIRS:
                stack.append(_PAIRS[char])
            elif char in _PAIRS.values():
                if not stack or stack.pop() != char:
                    raise ProofError("无法解析原声明的参数括号")
                if not stack:
                    break
        if stack:
            raise ProofError("原声明参数未闭合")
        binders.append(signature[: pos + 1])
        signature = signature[pos + 1 :].lstrip()
    if not signature.startswith(":") or not signature[1:].strip():
        raise ProofError("原声明需要显式给出命题类型")
    return binders, signature[1:].strip()


def _proposition(signature):
    """Close explicit binders over a declaration's result type."""
    binders, result = _signature_parts(signature)
    return ("∀ " + " ".join(binders) + ", " if binders else "") + result


def _legacy_example(signature, decl):
    return f"example {signature} := by\n  apply {decl} <;> assumption\n"


def _claim_example(signature, decl):
    """Check the entire function, including arguments absent from the conclusion."""
    try:
        ty = _proposition(signature)
    except ProofError:
        # Retain the original check for syntax outside _proposition's grammar.
        return _legacy_example(signature, decl)
    # Lean may generalize extra section variables ahead of the written binders.
    # In that case apply infers them against the full, quantified goal.
    return f"example : {ty} := by\n  first | exact @{decl} | apply {decl}\n"


def caller_source(target):
    """Upgrade only an exact historical auto-caller. Preserve custom checks and imports."""
    check, decl = target["check"], target["decl"]
    if f"  apply {decl} <;> assumption\n" not in check:
        return check
    header = target["header"].rstrip()
    command = _DECL.search(header)
    if not command or not header.endswith(":= by") or target.get("kind") == "definition":
        return check
    signature = header[command.end() : -len(":= by")].strip()
    prefix, suffix = f"import {module_name(target['file'])}\n", target.get("suffix", "")
    old = _legacy_example(signature, decl) + suffix
    if not check.startswith(prefix) or not check.endswith(old):
        return check
    # The scheduler can prepend imports to the header after fixing the caller.
    before = header[: command.start()]
    context = check[len(prefix) : -len(old)]
    if not before.endswith(context) or any(
        not line.startswith("import ") for line in before.removesuffix(context).splitlines()
    ):
        return check
    return prefix + context + _claim_example(signature, decl) + suffix


def generated_caller(target):
    """Recognize the original full signature, allowing later prepended dependency imports."""
    check = caller_source(target)
    try:
        generated = dynamic_target(dict(target, check=None))["check"]
    except ProofError:
        return None
    prefix = f"import {module_name(target['file'])}\n"
    body = check.removeprefix(prefix)
    context = generated.removeprefix(prefix)
    if (
        check.startswith(prefix)
        and body
        and context.endswith(body)
        and all(line.startswith("import ") for line in context.removesuffix(body).splitlines())
    ):
        return check


_OLD_FINSET_BINDER = re.compile(r"([∑∏]\s+[^\W\d][\w']*\s+)in(?=\s+Finset\.)")


def with_notation_scopes(target):
    """Resolve Mathlib notation and dependent instances in generated interfaces."""
    header = target["header"]
    if not (
        any(symbol in header for symbol in ("ℝ≥0", "∞", "𝓝", "[BorelSpace ", "[PseudoMetrizableSpace "))
        or (("∑" in header or "∏" in header) and _OLD_FINSET_BINDER.search(header))
        or (" | " in header and "Measure " in header)
    ):
        return target
    if not any(m.partition(".")[0] == "Mathlib" for m in module_imports(header)) or not generated_caller(
        target
    ):
        return target
    command = _DECL.search(header)
    before, signature = header[: command.start()], _masked(header[command.end() :])
    opened = {
        name for line in before.splitlines() if line.strip().startswith("open ") for name in line.split()[1:]
    }
    required = set()
    if "ℝ≥0∞" in signature:
        required.add("ENNReal")
    if re.search(r"ℝ≥0(?!∞)", signature):
        required.add("NNReal")
    if re.search(r"\bContDiff(?:At|On|WithinAt)?\s+\S+\s+∞", signature):
        required.add("ContDiff")
    directive = ""
    if "𝓝" in signature:
        required.add("Topology")
        if (
            "Filter" not in opened
            and re.search(r"(?<![.\w])Tendsto\b", signature)
            and re.search(r"(?<![.\w])atTop\b", signature)
        ):
            directive = "open Filter\n"
    # Conditional probability uses a scoped macro. Do not infer a scope
    # from an arbitrary bracket or rewrite a user-supplied downstream test.
    if re.search(r"\w+\[[^\[\]\n]+ \| [^\[\]\n]+\]", signature) and (
        "Measure " in signature
        and any(
            m in ("Mathlib", "Mathlib.Probability.ConditionalProbability") for m in module_imports(header)
        )
    ):
        required.add("ProbabilityTheory")
        names = {"MeasureTheory"}
        if re.search(r"\bDisjoint\s+on\s", signature):
            names.add("Function")
        normal = {
            n
            for line in before.splitlines()
            if line.startswith("open ") and not line.startswith("open scoped ")
            for n in line.split()[1:]
        }
        if names - normal:
            directive += "open " + " ".join(sorted(names - normal)) + "\n"
    if required - opened:
        directive += "open scoped " + " ".join(sorted(required - opened)) + "\n"
    declaration = header[command.start() :]
    # Never substitute text inside a comment or string, or move a binder across one.
    plain = signature == header[command.end() :]
    # Modern Mathlib uses ∈ for a bounded big operator. Only change
    # the legacy binder in a generated, plain Finset expression.
    if plain:
        declaration = _OLD_FINSET_BINDER.sub(r"\1∈", declaration)
    if plain and "TopologicalSpace" not in opened and "[PseudoMetrizableSpace " in signature:
        declaration = re.sub(
            r"\[PseudoMetrizableSpace (\w+)\]", r"[TopologicalSpace.PseudoMetrizableSpace \1]", declaration
        )
    # BorelSpace consumes the topology supplied by the normed group. Only
    # permute adjacent instances of the same type before the first value binder.
    # A separate topology or a custom downstream caller must not be rewritten.
    order = plain and re.match(
        r"(?P<prior>[^()]*?)\[MeasurableSpace (?P<type>\w+)\]\s+"
        r"(?P<borel>\[BorelSpace (?P=type)\])(?P<gap>\s+)(?P<norm>\[NormedAddCommGroup (?P=type)\])",
        declaration,
    )
    if order and not re.search(r"\[[^\]]*\b" + re.escape(order["type"]) + r"\b", order["prior"]):
        declaration = (
            declaration[: order.start("borel")]
            + order["norm"]
            + order["gap"]
            + order["borel"]
            + declaration[order.end() :]
        )
    if not directive and declaration == header[command.start() :]:
        return target
    return dynamic_target(dict(target, header=before + directive + declaration, check=None))


def negative_target(target):
    """Mechanically negate the frozen declaration, never a model paraphrase.

    Only accept a single closed type, or explicit typed binders followed by
    a type. We do not guess how section variables or notation are quantified.
    Lean still elaborates the generated proposition and its independent caller.
    """
    parsed = dynamic_target(target)
    if parsed.get("kind") == "definition":
        raise ProofError("定义不能作为命题取否定")
    header = parsed["header"].rstrip()
    declaration = _DECL.search(header)
    before = header[: declaration.start()]
    if re.search(r"(?m)^\s*(?:namespace|variable)\b", before):
        raise ProofError("检验否定需要全限定名和封闭声明，不能使用区段变量")
    ty = _proposition(header[declaration.end() : -len(":= by")].strip())
    decl = target["decl"] + "_refutation"
    path = Path(target["file"])
    file = path.with_name(path.stem + "Refutation.lean").as_posix()
    # A refutation's full template is compared byte-for-byte on recovery. Keep
    # its persisted caller stable and upgrade it only at the check boundary.
    signature = f": ¬ ({ty})"
    return dynamic_target(
        dict(
            workspace=target["workspace"],
            decl=decl,
            file=file,
            header=f"{before}theorem {decl} {signature} := by",
            check=f"import {module_name(file)}\n{before}{_legacy_example(signature, decl)}",
        )
    )


def module_name(path):
    return ".".join(Path(path).with_suffix("").parts)


_COMMENT = re.compile(r"/-|-/")
_LITERAL = re.compile(r"""--[^\n]*|/-|«[^»\n]*»|"(?:\\.|[^"\\])*(?:"|$)|(?<!\w)'(?:\\.|[^'\\\n])' """, re.X)


def _masked(source):
    """Leave identifiers and all source offsets intact, even in nested comments."""
    result, pos = [], 0
    while match := _LITERAL.search(source, pos):
        result.append(source[pos : match.start()])
        pos = match.end()
        if match[0].startswith("«"):  # escaped identifier
            result.append(match[0])
            continue
        if match[0] == "/-":
            depth = 1
            while depth:
                token = _COMMENT.search(source, pos)
                if not token:
                    pos = len(source)
                    break
                pos = token.end()
                depth += 1 if token[0] == "/-" else -1
        # Leave a nonspace marker so a multiline string isn't trimmed off.
        marker = " " if match[0].startswith(("/-", "--")) else "~"
        result.append(re.sub(r"[^\n]", marker, source[match.start() : pos]))
    result.append(source[pos:])
    return "".join(result)


_IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.'«»]+)")


def module_imports(source):
    """Extract module identifiers, skipping nested comments, strings and trailing notes."""
    names = _IMPORT.findall(_masked(source))
    return {n for token in names if MODULE.fullmatch(n := token.replace("«", "").replace("»", ""))}


def basic_arithmetic_target(target):
    """Drop only a redundant umbrella import from a closed arithmetic statement.

    Unknown type names can silently become implicit parameters under bare
    Lean. Do not infer a replacement type, namespace, or missing variable.
    """
    header = target["header"]
    decl = _DECL.search(header)
    if not decl or target.get("kind") == "definition":
        return None
    before = header[: decl.start()]
    prefix = re.sub(r"(?m)^[ \t]*import[ \t]+Mathlib[ \t]*\r?\n", "", before)
    if prefix == before or any(
        line.strip() and not re.fullmatch(r"import\s+(?:Init|Std|Lean|Main)(?:\.[\w']+)*", line.strip())
        for line in prefix.splitlines()
    ):
        return None
    try:
        binders, result = _signature_parts(header.rstrip()[decl.end() : -len(":= by")].strip())
    except ProofError:
        return None
    names = {"True", "False", "Nat", "Int"}
    for binder in binders:
        match = re.fullmatch(r"\(\s*([A-Za-z][\w'\s]*)\s*:\s*(?:Nat|Int)\s*\)", binder)
        if not match:
            return None
        names.update(match[1].split())
    if not re.fullmatch(r"[\w'\s():=<>+*/%^∣≤≥≠∧∨¬→↔-]+", result) or any(
        name not in names for name in re.findall(r"[^\W\d][\w']*", result)
    ):
        return None
    return dynamic_target(dict(target, header=prefix + header[decl.start() :], check=None))


def rename_imports(source, modules):
    """Change only module identifiers, preserving strings, comments and declaration names."""
    parts, pos = [], 0
    for match in _IMPORT.finditer(_masked(source)):
        name = match[1].replace("«", "").replace("»", "")
        if name in modules:
            parts.extend((source[pos : match.start(1)], modules[name]))
            pos = match.end(1)
    return "".join(parts) + source[pos:]


def signature_refs(header):
    """Explicit qualified names after the declaration name, excluding comments.

    Import and route decisions pass only the signature. Advisory previews
    may include a checked definition's body, never to establish proof edges.
    """
    text = _masked(header)
    command = _DECL.search(text)
    if not command:
        return set()
    return _qualified_names(text[command.end() :])


def _qualified_names(text):
    return {name.removeprefix("_root_.") for name in re.findall(r"(?<![\w'])[\w']+(?:\.[\w']+)+", text)}


def mentions_removed(proof, targets, removed):
    """Veto speculative redelivery only. Never use spelling to authorize a proof."""
    refs = _qualified_names(_masked(proof))
    return any(targets.get(k, {}).get("decl") in refs for k in removed)


def with_imports(header, modules):
    missing = sorted(set(modules) - module_imports(header))
    if not missing:
        return header
    prefix = "module\n" if header.startswith("module\n") else ""
    return prefix + "".join(f"import {m}\n" for m in missing) + header[len(prefix) :]


def lake_libraries(root):
    """Only infer output paths for Lake libraries using the default source layout."""
    config = root / "lakefile.toml"
    if not config.is_file() or config.is_symlink() or (root / "lakefile.lean").exists():
        return ()
    text = config.read_text(encoding="utf-8")
    try:
        import tomllib
    except ImportError:
        # Python 3.9/3.10: restrict discovery to the literal template syntax.
        if re.search(r'''"""|'{3}|^\s*(?:roots|srcDir)\s*=''', text, re.M):
            return ()
        tables = re.findall(r"(?m)^\s*\[\[\s*lean_lib\s*\]\]", text)
        names = re.findall(r'(?m)^\s*\[\[\s*lean_lib\s*\]\]\s+name\s*=\s*"([\w.]+)"', text)
        if len(names) != len(tables):
            return ()
    else:
        try:
            config = tomllib.loads(text)
            libraries = config.get("lean_lib", ())
            if "srcDir" in config or any("srcDir" in lib or "roots" in lib for lib in libraries):
                return ()
            names = [lib["name"] for lib in libraries]
        except (KeyError, TypeError, ValueError):
            return ()
    return tuple(names) if all(isinstance(n, str) and MODULE.fullmatch(n) for n in names) else ()


def block_file(library, decl):
    if not MODULE.fullmatch(library):
        raise ProofError("library 只填 Lean 库名（如 Main），不填工作区路径或 import 命令")
    if not MODULE.fullmatch(decl):
        raise ProofError(
            "decl 只填全限定名（如 Main.myLemma），完整声明放在 header，包括 import、"
            "theorem 或 def、参数、类型和声明结尾。请同时检查父项和所有 children 的这两个字段"
        )
    key = hashlib.sha256(decl.encode()).hexdigest()[:16]
    return f"{library.replace('.', '/')}/Block{key}.lean"


def new_block(target, kind, decl, signature):
    """A Prover supplies a type and body. Only Tenon chooses module paths and imports."""
    path = block_file(target["file"].split("/")[0], decl)
    if "\n" in signature.strip() or ":=" in signature or ":" not in signature:
        raise ProofError("请提供一行参数和显式类型，不含声明名或正文")
    imports = "".join(f"import {n}\n" for n in sorted(module_imports(target["header"])))
    command, end = ("def", ":=") if kind == "definition.create" else ("theorem", ":= by")
    return dict(file=path, decl=decl, header=f"{imports}{command} {decl} {signature.strip()} {end}")


def support_modules(target):
    """Validate auxiliary signatures and paths for both reservations and proposals."""
    modules = target.get("modules", [])
    if not isinstance(modules, list):
        raise ProofError("modules must be an array")
    packed = target.get("packed") is True
    reserved, checked = names_for(target), []
    for item in modules:
        if (
            not isinstance(item, dict)
            or set(item) != {"decl", "header", "file"}
            or not all(isinstance(v, str) and v.strip() and len(v) <= 200000 for v in item.values())
        ):
            raise ProofError("each auxiliary module requires just file, decl and header")
        path, decl, header = item["file"], item["decl"], item["header"].rstrip()
        conflicts = names_for(item) & reserved
        if packed:
            if path != target["file"]:
                raise ProofError("合并声明的物理路径与主声明不符")
            conflicts.discard(file_key(path))
        if (
            not MODULE.fullmatch(decl)
            or conflicts
            or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", path)
            or not MODULE.fullmatch(module_name(path))
            or Path(path).parts[0] != Path(target["file"]).parts[0]
        ):
            raise ProofError(f"unavailable auxiliary name or module path: {path}")
        reserved.update(names_for(item))
        cmd = _DECL.search(header)
        if not cmd or cmd["name"] != decl or (packed and cmd.start() != 0):
            raise ProofError("use the exact fully qualified auxiliary declaration name")
        for line in header[: cmd.start()].splitlines():
            if line.strip() and not re.fullmatch(r"(?:import|open) [\w.']+", line.strip()):
                raise ProofError("only single import/open directives may precede auxiliary signatures")
        head = header[cmd.start() :].lstrip()
        if head.startswith(("def ", "noncomputable def ")):
            if not header.endswith(":="):
                raise ProofError("a definition needs an explicit type and must end with :=")
            template = header + " by"
        elif head.startswith(("lemma ", "theorem ")):
            template = header
        else:
            raise ProofError("expected def, lemma or theorem in an auxiliary file")
        dynamic_target(dict(item, header=template, workspace=target["workspace"]))
        checked.append(item)
    if packed:
        return checked  # Ordered declarations. Lean checks scope and the gate checks real uses.
    provided = [module_name(m["file"]) for m in checked]
    for index, entry in enumerate(checked):
        if module_imports(entry["header"]) & set(provided[index:] + [module_name(target["file"])]):
            raise ProofError("auxiliary modules must be listed in dependency order")
    needed = module_imports(target["header"])
    for module, entry in reversed(list(zip(provided, checked))):
        if module not in needed:
            raise ProofError(f"missing import for auxiliary module {module}")
        needed.update(module_imports(entry["header"]))
    return checked


def extend_target(target, modules, reuse):
    """Only add imports and typed auxiliaries. Keep the original statement and caller."""
    if not modules and not reuse:
        return target
    if not isinstance(modules, list) or target.get("refutes"):
        raise ProofError("无效的辅助声明提案")
    if len(modules) > 8:
        raise ProofError("每份草稿最多 8 个辅助声明。可修改已有声明或在证明内使用局部引理。")
    if any(
        not isinstance(m, dict)
        or not isinstance(m.get("file"), str)
        or not isinstance(m.get("header"), str)
        or not re.fullmatch(r"[\w']+(?:/[\w']+)*\.lean", m["file"])
        for m in modules
    ):
        raise ProofError("辅助声明需要合法的 Lean 模块路径")

    def imported(header, parts):
        present = module_imports(header)
        names = dict.fromkeys(module_name(m["file"]) for m in parts)
        return "".join(f"import {name}\n" for name in names if name not in present) + header

    modules = [dict(m, header=imported(m["header"], reuse)) for m in modules]
    extra = dict(
        target,
        modules=[*target.get("modules", []), *modules],
        header=imported(target["header"], [*reuse, *modules]),
    )
    support_modules(extra)
    # Only tool-generated private paths may disappear. Keep every named import
    # contract (declared helpers, user modules and old standalone blocks) intact.
    if modules and not target.get("modules"):
        header = imported(target["header"], reuse)
        background, _ = _split_imports(header)
        available = module_imports(background)
        packed = []
        for m in modules:
            prefix, signature = _split_imports(m["header"])
            if (
                m["file"] != block_file(target["file"].split("/")[0], m["decl"])
                or not _DECL.match(signature)
                or not module_imports(prefix) <= available
            ):
                break
            packed.append(dict(m, file=target["file"], header=signature))
            available.add(module_name(m["file"]))
        else:
            extra.update(header=header, modules=packed, packed=True)
    if reuse:
        # A private helper may otherwise shadow the imported declaration.
        own = reservations(extra)
        if any(names_for(m).intersection(own) for m in reuse):
            raise ProofError("复用项与草稿的声明或文件同名")
        extra["reused"] = [m["decl"] for m in reuse]
    return dynamic_target(extra)


def _split_imports(header):
    end = re.match(r"(?:(?:import [\w.']+[ \t]*)?\n)*", header).end()
    return header[:end], header[end:]


def packed_headers_match(target, source):
    """Check every frozen header, including the main declaration's open directives."""
    imports, main = _split_imports(target["header"])
    headers = [m["header"] for m in support_modules(target)] + [main]
    declarations = list(_DECL.finditer(source))
    if (
        len(headers) != len(declarations)
        or not source.startswith(imports)
        or declarations[0].start() != len(imports)
    ):
        return False
    for decl, header in zip(declarations, headers):
        match = _DECL.search(header)
        if not match or not source.startswith(header.rstrip() + "\n", decl.start() - match.start()):
            return False
    return True


def _body(text, *, required):
    reject_commands(text, body=True)
    if not text.strip() and required:
        raise ProofError("expected a nonempty declaration body")
    return textwrap.indent(textwrap.dedent(text.strip("\n")).rstrip() or "exact ?_", "  ")


def render(target, proof, parts=None, *, required=False):
    """Produce the exact new files, or a preview with holes for missing bodies."""
    modules = support_modules(target)
    bodies = {}
    if parts is not None and not isinstance(parts, list):
        raise ProofError("parts must be a list of declaration bodies")
    allowed = {m["decl"] for m in modules}
    for part in parts or []:
        if (
            not isinstance(part, dict)
            or set(part) != {"decl", "body"}
            or not isinstance(part["decl"], str)
            or part["decl"] not in allowed
            or part["decl"] in bodies
            or not isinstance(part["body"], str)
            or len(part["body"]) > 200000
        ):
            raise ProofError("provide each authorized auxiliary declaration exactly once")
        bodies[part["decl"]] = part["body"]
    files, combined = {}, []
    for module in modules:
        header = module["header"].rstrip()
        body = bodies.get(module["decl"], "")
        content = _body(body, required=required)
        if not body.strip() and header.endswith(":="):
            content = "  by exact ?_"
        source = header + "\n" + content + "\n"
        if target.get("packed") is True:
            combined.append(source)
        else:
            files[module["file"]] = source
    header = target["header"].rstrip()
    if combined:
        imports, main = _split_imports(header)
        header = imports + "".join(combined) + main
    files[target["file"]] = header + "\n" + _body(proof, required=required) + "\n" + target.get("suffix", "")
    return files


def preview(target, files):
    """In-memory LSP view. The formal gate builds the exact rendered files."""
    if len(files) == 1:
        return files[target["file"]]
    provided = {module_name(f) for f in files}
    imports, content = [], []
    for source in files.values():
        for line in source.splitlines():
            match = re.fullmatch(r"\s*import\s+([\w.']+)\s*", line)
            if not match:
                content.append(line)
            elif match[1] not in provided and line not in imports:
                imports.append(line)
    return "\n".join(imports + content) + "\n"


def _module_preview(parts):
    """Read a common variable section from fixed Lean module templates only.

    Keep section variables and notation in Lean's own scope.  Only the preview
    uses ordinary imports.  The normal declaration validator stays unchanged.
    """
    variables, notation, scope, entries = None, {}, {}, []
    for part in parts:
        header = part["header"]
        match = _DECL.search(header)
        if not match or not header.startswith("module\n") or match["name"] != part["decl"]:
            raise ProofError("条件声明需要使用全限定名和相同的模块格式")
        imports, local = [], []
        for line in map(str.strip, header[: match.start()].splitlines()):
            if line in ("", "module", "public section", "@[expose] public section"):
                continue
            if line.startswith(("import ", "public import ")):
                imports.append(line.removeprefix("public "))
                continue
            if line.startswith("variable "):
                local.append(line)
            elif token := re.fullmatch(r'local notation "(\w+)" => .+', line):
                if notation.setdefault(token[1], line) != line:
                    raise ProofError("局部记号的含义不一致")
            elif not line.startswith("open "):
                raise ProofError("无法合并模块的局部上下文")
            reject_commands(line)
            scope[line] = None
        if variables is not None and local != variables:
            raise ProofError("模块的区段变量不一致")
        variables = local
        entries.append(dict(part, header="\n".join([*imports, header[match.start() :]])))
    return entries, list(scope)


def _conditional_header(target, premises, omitted=(), background=()):
    """Quantify direct obligations without importing unfinished modules."""
    if not premises:
        raise ProofError("条件验证需要至少一项依赖命题")
    missing = set(omitted) | {module_name(p["file"]) for p in premises}
    names, imports, binders = [], {}, []
    context = None
    parts = list(premises) if target is None else [target, *premises]
    shared = []
    if all(p["header"].startswith("module\n") for p in parts):
        parts, shared = _module_preview(parts)
    for index, part in enumerate(parts):
        parsed = dynamic_target(part)
        if parsed.get("kind") == "definition":
            raise ProofError("条件核验只允许命题，定义需要实际实现和导入")
        name = parsed["decl"]
        if not MODULE.fullmatch(name) or name in names or parsed.get("modules"):
            raise ProofError("条件验证仅支持名称互异的单项定理")
        names.append(name)
        header = parsed["header"].rstrip()
        command = _DECL.search(header)
        directives = []
        for line in header[: command.start()].splitlines():
            line = line.strip()
            if not line:
                continue
            if line.startswith("import "):
                module = line[7:].strip()
                if not MODULE.fullmatch(module):
                    raise ProofError("条件验证要求每行仅导入一个模块")
                if module not in missing:
                    imports[module] = None
            elif line.startswith("variable "):
                raise ProofError("条件验证要求显式写出区段变量")
            else:
                directives.append(line)
        if context is None:
            context = directives
        if directives != context:
            raise ProofError("依赖的命名空间和 open 语境不一致，需等待正式导入")
        if target is not None and index == 0:
            declaration = header[command.start() : command.end()]
            signature = header[command.end() :]
            suffix = parsed["suffix"]
        else:
            ty = _proposition(header[command.end() : -len(":= by")].strip())
            binders.append(f"(«{name}» : {ty})")
    if target is None:  # The Manager can request an early composition before declaring its parent.
        return
    imports.update(dict.fromkeys(sorted(set(background) - missing)))
    source = [
        *(f"import {m}" for m in imports),
        *shared,
        *context,
        declaration + " " + " ".join(binders) + signature,
    ]
    return "\n".join(source), suffix, names[1:]


def conditional_supported(target, premises):
    """Conservatively defer other signatures to ordinary composition."""
    try:
        # A global theorem with an inferred universe is polymorphic. A
        # local proof parameter with the same text is monomorphic: Type _ or Type*
        # gets a fresh fixed level unrelated to the caller's. Wait for the
        # real import instead of reporting a spurious failure to the Prover.
        if any(re.search(r"\b(?:Type|Sort)(?:\s+_\b|\*)", _masked(item["header"])) for item in premises):
            return False
        _conditional_header(target, premises)
        # A quoted proof parameter can stand in for a theorem in tactics,
        # not in another frozen type that already names the real constant.
        pending = {item["decl"] for item in premises}
        if any(
            pending.intersection(signature_refs(item["header"]))
            for item in (target, *premises)
            if item is not None
        ):
            return False
    except (ProofError, KeyError, TypeError, ValueError):
        return False
    return True


def conditional_location(
    target, premises, line, column, *, omitted=(), background=(), module=None, expected=None
):
    """Trace a 1-based LSP preview position to its original frozen interface."""
    try:
        source = (
            _conditional_header(target, premises, omitted, background)[0]
            if premises
            else target["header"].rstrip()
        )
    except (ProofError, KeyError):
        return {}  # A concurrent replan can invalidate the old preview.
    if expected is not None and source != expected.rstrip("\n"):
        return {}
    rows = source.splitlines(keepends=True)
    if module:
        for index, row in enumerate(rows, 1):
            if module in module_imports(row):
                line, column = index, 1
                break
        else:
            return {}
    if not 1 <= line <= len(rows) or not 1 <= column <= len(rows[line - 1].rstrip("\n")) + 1:
        return {}
    pos = sum(map(len, rows[: line - 1])) + column - 1

    def excerpt(text, at):
        return text[max(0, at - 60) : at + 61].strip()

    def location(item, at):
        text = item["header"]
        return dict(
            decl=item["decl"],
            file=item["file"],
            source_line=text.count("\n", 0, at) + 1,
            source_column=at - text.rfind("\n", 0, at),
            excerpt=excerpt(text, at),
            generated_excerpt=excerpt(source, pos),
        )

    if names := module_imports(rows[line - 1]):
        module = next(iter(names))
        owners = [p["decl"] for p in (target, *premises) if module in module_imports(p["header"])]
        return dict(module=module, imported_by=owners, generated_excerpt=rows[line - 1].strip())
    if not premises:
        return location(target, pos)
    command = _DECL.search(source)
    original = _DECL.search(target["header"])
    if pos < command.start():
        return {}
    if pos <= command.end():
        return location(target, original.start() + pos - command.start())
    start = command.end() + 1
    for premise in premises:
        text = premise["header"].rstrip()
        decl = _DECL.search(text)
        signature = text[decl.end() : -len(":= by")].strip()
        prefix = f"(«{premise['decl']}» : "
        end = start + len(prefix) + len(_proposition(signature)) + 1
        if pos < end:
            # The generated ∀ and separators have no source positions. The
            # individual binders and result are verbatim, including newlines.
            binders, result = _signature_parts(signature)
            offset, cursor = decl.end(), start + len(prefix)
            for chunk in (*binders, result):
                offset = text.index(chunk, offset)
                cursor = source.index(chunk, cursor)
                if pos < cursor + len(chunk):
                    return location(premise, offset + max(0, pos - cursor))
                offset += len(chunk)
                cursor += len(chunk)
            return location(premise, offset)
        start = end + 1
    return location(target, len(target["header"].rstrip()) - (len(source) - pos))


def conditional_source(target, premises, proof, *, audit=False, omitted=(), background=()):
    """Render a parameterized proof, keeping its binders out of the public claim."""
    header, suffix, names = _conditional_header(target, premises, omitted, background)
    body = _body(proof, required=audit)
    # A Lean binder must be atomic. Quote qualified names in the parameterized
    # version only, preserving the original tactics for the direct fallback.
    tokens = "|".join(map(re.escape, sorted(names, key=len, reverse=True)))
    refs = re.compile(r"(?<![\w.'«])(?:_root_\.)?(" + tokens + r")(?![\w'»])")
    fragments, pos = [], 0
    for match in refs.finditer(_masked(body)):
        fragments.extend((body[pos : match.start()], f"«{match[1]}»"))
        pos = match.end()
    source = header + "\n" + "".join(fragments) + body[pos:] + "\n" + suffix + "\n"
    if not audit:
        return source
    # Check elaborated proof terms, including tactics that use premises
    # implicitly, and audit all transitive axioms just like the formal gate.
    from tenon.kernel_gate import STANDARD, proof_use_term

    allowed = ", ".join("`" + name for name in sorted(STANDARD))
    expected = ", ".join(f'"{name}"' for name in names)
    return (
        ("import Lean.Elab.Command\nimport Lean.Meta.Transform\nimport Lean.Util.CollectAxioms\n" + source)
        + f"""
open Lean Elab Command
run_cmd do
  let liveProof : Expr → CoreM Expr :=
{proof_use_term()}
  let .thmInfo info ← getConstInfo `{target["decl"]} | throwError "条件证明缺少目标定理"
  for ax in ← collectAxioms info.name do
    unless [{allowed}].contains ax do throwError "条件证明含未许可的公理 {{ax}}"
  liftTermElabM do
    Meta.lambdaTelescope info.value fun xs body => do
      let body ← liveProof body
      for name in [{expected}] do
        let mut found := false
        for x in xs do
          let decl ← x.fvarId!.getDecl
          if decl.userName.toString (escape := false) == name then
            unless ← Meta.isProp decl.type do throwError "条件 {{name}} 不是命题"
            unless body.containsFVar x.fvarId! do throwError "未实际引用条件 {{name}}"
            found := true
        unless found do throwError "缺少条件参数 {{name}}"
  IO.println "TENON_CONDITIONAL_OK"
"""
    )


def module_nodes(goal, target):
    nodes = []
    for n, m in enumerate(support_modules(target), 1):
        nodes.append(
            dict(
                id=f"{goal}-support-{n}",
                title=m["decl"],
                parent_id=goal,
                kind="definition" if m["header"].rstrip().endswith(":=") else "lemma",
                lean_decl_name=m["decl"],
                lean_file=m["file"],
                literal_statement=m["header"],
                depends_on=[],
            )
        )
    return nodes


def _lean_blocks(text):
    blocks = re.findall(r"(?ms)^```lean[ \t]*\n(.*?)^```[ \t]*$", text)
    return blocks if text.count("```") == 2 * len(blocks) else []


def original_layout(request, target, proof):
    """Restore only a missing first indent, never realign a submitted tactic tree."""
    if not request or not proof or proof[0].isspace() or "\n " not in proof:
        return proof
    source = "\n".join(_lean_blocks(request))
    if not source or any(mark in source for mark in ("--", "/-", '"', "«", "\t", "\r")):
        return proof
    matches = [m for m in _DECL.finditer(source) if m["name"] == target["decl"]]
    if len(matches) != 1:
        return proof
    signature, _, body = _split_assignment(source[matches[0].start() :])
    header = source_header(target["header"], target["decl"])
    if not header or signature.split() != header.split() or not body.lstrip(" ").startswith("by\n "):
        return proof
    original = body.partition("\n")[2].rstrip()
    if original.lstrip(" ") == proof.rstrip():
        return original
    return proof


def exact_problem(text, workspace, *, root=None):
    """Recognize only independent definitions followed by one unproved Lean statement."""
    blocks = _lean_blocks(text)
    if not blocks:
        return None
    library = "Main"
    if root is not None:
        # A custom Lake layout needs the normal planning decision. Do not
        # manufacture a Main library in a project that does not declare one.
        names = lake_libraries(root)
        if len(names) != 1:
            return None
        (library,) = names
    source = "\n".join(blocks).strip()
    entries = list(_DECL.finditer(source))
    if not entries or len(entries) > 17:
        return None
    prelude = source[: entries[0].start()].strip()
    if any(line.strip() and not line.startswith(("import ", "open ")) for line in prelude.splitlines()):
        return None
    children, bodies = [], {}
    try:
        for index, entry in enumerate(entries):
            name = entry["name"]
            last = index == len(entries) - 1
            stop = len(source) if last else entries[index + 1].start()
            declaration = source[entry.start() : stop].strip()
            signature, sep, body = _split_assignment(declaration)
            if last:
                if not declaration.startswith(("theorem ", "lemma ")) or (sep and body.strip() != "by"):
                    return None
            elif not sep or not declaration.startswith(("def ", "noncomputable def ")):
                return None
            header = (prelude + "\n" + signature.rstrip() + " := by").lstrip()
            target = dict(workspace=workspace, decl=name, file=block_file(library, name), header=header)
            dynamic_target(target)
            if last:
                # Unused declarations would create artificial mandatory edges.
                if any(
                    not re.search(r"(?<![\w.])" + re.escape(c["target"]["decl"]) + r"\b", signature)
                    for c in children
                ):
                    return None
                return target, children, bodies
            key = "given-" + name
            if (
                key in bodies
                or not body.strip()
                or any(
                    re.search(r"(?<![\w.])" + re.escape(c["target"]["decl"]) + r"\b", declaration)
                    for c in children
                )
            ):
                return None
            body = body.strip()
            tactics = (
                textwrap.dedent(body[2:].strip("\n")).strip() if re.match(r"by\b", body) else "exact " + body
            )
            reject_commands(tactics, body=True)
            if not tactics:
                return None
            bodies[key] = tactics
            children.append(dict(id=key, kind="definition", statement=name, target=target))
    except ProofError:
        return None
