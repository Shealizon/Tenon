"""Compile conditional theorems once, then apply them under the formal gate.

Only the supervisor constructs this auxiliary module. Both compilation and
promotion run in private copies. The cache supplies ordinary Lake build files
and never bypasses Lake dependency checking or Tenon's independent audit.
"""

from dataclasses import dataclass
import json
from pathlib import Path
import re
import tempfile

from tenon.kernel_gate import HEARTBEAT_FLAG, HEARTBEAT_RETRY, heartbeat_timeout
from tenon.store import digest
from .declarations import MODULE, ProofError, _DECL, _signature_parts, conditional_source, module_imports, module_name, render
from .packages import _ARTIFACTS


class PremiseTimeout(ProofError):
    """Lean exhausted its budget before reaching the conditional proof body."""


@dataclass(frozen=True)
class Core:
    part: dict
    source: str
    imports: list
    call: str


def _arguments(signature):
    """Forward every explicit binder, including names absent from the result."""
    args = []
    binders, _ = _signature_parts(signature)
    for binder in binders:
        body = binder[1:-1].strip()
        names, sep, _ = body.partition(":")
        if binder[0] == "[" and (not sep or names.strip() == "_"):
            args.append("inferInstance")
            continue
        for name in names.split():
            if not sep or not re.fullmatch(r"[^\W\d][\w']*", name) or name == "_" or name in args:
                return None
            args.append(name)
    return args


def prepare(target, premises, proof, *, omitted=(), background=(), imports=None):
    """Conservatively keep the stdin path for module scopes and unusual binders."""
    if (
        target.get("refutes")
        or len(Path(target["file"]).parts) < 2
        or target["header"].startswith("module\n")
        or target.get("core")
    ):
        return None
    header = target["header"].rstrip()
    command = _DECL.search(header)
    if not command:
        return None
    try:
        args = _arguments(header[command.end() : -len(":= by")].strip())
    except ProofError:
        return None
    if args is None:
        return None
    # At promotion, children may have acquired imports of their own (including
    # other cores). Keep the original ordered imports, never these new modules.
    source = conditional_source(target, premises, proof, audit=True, omitted=omitted, background=background)
    if imports is None:
        imports = [line[7:] for line in source.splitlines() if line.startswith("import ")]
    elif not isinstance(imports, list) or not all(
        isinstance(m, str) and MODULE.fullmatch(m) for m in imports
    ):
        return None
    else:
        source = "".join(f"import {m}\n" for m in imports) + re.sub(r"\A(?:import [^\n]+\n)+", "", source)
    key = digest(source.encode())[:24]
    stem = "TenonCore" + key
    file = Path(target["file"]).with_name(stem + ".lean").as_posix()
    # Change the declaration and the generated audit, never the user's tactic.
    decl = target["decl"].rpartition(".")[0]
    decl = f"{decl}.{stem}" if decl else stem
    name = command["name"].rpartition(".")[0]
    name = f"{name}.{stem}" if name else stem
    entry = _DECL.search(source)
    source = source[: entry.start("name")] + name + source[entry.end("name") :]
    before, marker, after = source.rpartition("getConstInfo `" + target["decl"] + " |")
    if not marker:
        return None
    source = before + "getConstInfo `" + decl + " |" + after
    part = dict(file=file, decl=decl, header=source[: source.index(":= by") + len(":= by")])
    call = " ".join(["exact", "@_root_." + decl, *("@_root_." + p["decl"] for p in premises), *args])
    return Core(part, source, imports, call)


def _artifacts(file):
    """Use only the standard Lake outputs, excluding directory-local setup files."""
    for directory, extensions in _ARTIFACTS:
        for ext in extensions:
            for suffix in ("." + ext, "." + ext + ".hash"):
                yield Path(".lake/build", directory, file).with_suffix(suffix)


def _bundle(core, root):
    from .proof import inside

    if inside(root, core.part["file"]).read_bytes() != core.source.encode():
        raise ProofError("条件证明源文件已变化")
    contents = {}
    for rel in _artifacts(core.part["file"]):
        path = inside(root, rel)
        if path.is_file():
            contents[rel] = path.read_bytes()
    signature = [digest(core.source.encode()), [(str(k), digest(v)) for k, v in contents.items()]]
    return digest(json.dumps(signature).encode()), contents


def _trace_input(timing, source, mode):
    """Private diagnostics only. Same input never authorizes reuse of evidence."""
    if timing is not None:
        imports = sorted(module_imports(source))
        timing["conditional_input"] = dict(
            mode=mode, source=digest(source.encode()), imports=digest(json.dumps(imports).encode())
        )


def check_stdin(folder, source, run, *, timing=None, failed_build=None, file="<stdin>"):
    """Check an uncached input, or retry the exact source of a failed private build."""
    if failed_build is None:
        _trace_input(timing, source, "stdin")
        try:
            result = run("lake", "env", "lean", "--stdin", data=source, cwd=folder)
        except ProofError as exc:
            failed_build = exc
    if failed_build is not None:
        line = heartbeat_timeout(str(failed_build), file)
        header, marker, _ = source.partition(":= by\n")
        last = header.count("\n") + 1
        if not line or not marker or line > last:
            raise failed_build  # Do not spend another run on a failed tactic or audit.
        if timing is not None:
            timing.update(heartbeat_line=line, heartbeat_retry=HEARTBEAT_RETRY)
        try:
            result = run("lake", "env", "lean", HEARTBEAT_FLAG, "--stdin", data=source, cwd=folder)
        except ProofError as retry:
            line = heartbeat_timeout(str(retry), limit=HEARTBEAT_RETRY)
            if line and line <= last:
                raise PremiseTimeout(str(retry)) from retry
            raise
    if "TENON_CONDITIONAL_OK" not in result.stdout.splitlines():
        raise ProofError("Lean 未返回条件证明审计结果")


def build(folder, core, run, *, cache_folder, timing=None):
    """The caller passes an isolated snapshot and the live workspace cache root."""
    from .proof import inside, write

    if folder == cache_folder:
        raise ProofError("条件构建需要独立副本")
    file = core.part["file"]
    path = inside(folder, file)
    if path.exists() or any(inside(folder, rel).exists() for rel in _artifacts(file)):
        return None
    write(path, core.source)
    _trace_input(timing, core.source, "build")
    try:
        result = run("lake", "build", "+" + module_name(file), cwd=folder)
    except ProofError as exc:
        check_stdin(folder, core.source, run, timing=timing, failed_build=exc, file=file)
        # A higher budget is local to this check. Never publish a core that
        # the project cannot rebuild under its normal Lake configuration.
        return {}
    if not any(
        file + ":" in line and line.endswith("TENON_CONDITIONAL_OK") for line in result.stdout.splitlines()
    ):
        raise ProofError("Lean 未返回条件证明审计结果")
    if path.read_bytes() != core.source.encode():
        raise ProofError("条件证明源文件已变化")
    receipt = dict(source=digest(core.source.encode()), imports=core.imports)
    try:
        key, files = _bundle(core, folder)
        dest = inside(cache_folder, ".lake/tenon-core/" + key)
        dest.parent.mkdir(exist_ok=True, parents=True)
        if not dest.exists():
            with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
                for rel, data in files.items():
                    path = Path(tmp) / rel
                    path.parent.mkdir(exist_ok=True, parents=True)
                    path.write_bytes(data)
                (Path(tmp) / file).parent.mkdir(exist_ok=True, parents=True)
                (Path(tmp) / file).write_text(core.source, encoding="utf8")
                Path(tmp).rename(dest)
        receipt["bundle"] = key
    except (ProofError, OSError):
        pass  # A missing optimization must not invalidate a successful audit.
    return receipt


def restore(folder, target, premises, proof, receipt, *, cache_folder):
    """Reconstruct sources independently. Lake can rebuild if the cache was lost."""
    from .proof import inside

    if folder == cache_folder or not isinstance(receipt, dict) or not receipt.get("imports"):
        return None
    # The signature is fixed, but children may have gained implementation helpers.
    try:
        core = prepare(target, [dict(p, modules=[]) for p in premises], proof, imports=receipt["imports"])
    except ProofError:
        return None
    if not core or digest(core.source.encode()) != receipt.get("source"):
        return None
    file = core.part["file"]
    if inside(folder, file).exists() or any(inside(folder, rel).exists() for rel in _artifacts(file)):
        return None
    header = "import " + module_name(file) + "\n" + target["header"]
    wrapped = dict(target, header=header, core=core.part)
    sources = {file: core.source, **render(wrapped, core.call, required=True)}
    key = receipt.get("bundle")
    if isinstance(key, str) and re.fullmatch("[a-f0-9]{64}", key):
        try:
            root = inside(cache_folder, ".lake/tenon-core/" + key)
            checksum, files = _bundle(core, root)
        except (ProofError, OSError):
            checksum = None
        if checksum == key:
            for rel, data in files.items():
                path = inside(folder, rel)
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(data)
    return wrapped, sources
