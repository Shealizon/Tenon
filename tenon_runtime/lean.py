"""Bounded, read-only Lean queries for one runtime session.

The coordinator supplies a trusted Lake workspace and assembles each draft
from a fixed target and a checked tactic body. LSP diagnostics are never
proof evidence. No command, import path or external file is a model action.
"""

from collections import deque
from contextlib import contextmanager
from functools import lru_cache
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import subprocess
from threading import Lock, RLock, Thread, Event
from time import monotonic
from urllib.parse import urlsplit
from urllib.request import url2pathname

from tenon import host_resources
from tenon.hot import Server
from tenon.portable import open_local
from .declarations import _DECL, _masked, module_imports, module_name
from .editor_wait import DiagnosticUnavailable, LeanError, Phases, requests
from .lean_index import parse_module, resolve_refs
from .proof import LAKE_FILES, MODULE, ProofError, inside, lake_root, reject_commands, simple_imports


# Different workspaces in a run can import the same local Lake package.
# Only missing imports may need a writer. Normal LSP documents are read-only.
_IMPORT_BUILD = Lock()


class _Deadline(LeanError):
    """The overall editor deadline expired between protocol messages."""


class LeanInputsChanged(LeanError):
    """The answer belonged to an obsolete set of imports."""


def _env():
    # Resolve imports with this project's Lake configuration and toolchain.
    exclude = {"PYTHONPATH", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"}
    return {
        k: v for k, v in os.environ.items() if k not in exclude and not k.startswith(("CODEX_", "TENON_"))
    }


def _elapsed(start):
    return round(1000 * (monotonic() - start))


def _regular(path):
    info = path.lstat()
    return stat.S_ISREG(info.st_mode) and info.st_nlink == 1


def _nested(path):
    return lake_root(path) or (path / ".tenon").exists()


def _source(root, name, library, *, draft=False):
    if not isinstance(name, str) or "\x00" in name or "\\" in name:
        raise LeanError("Expected a Lean source name")
    rel = Path(name)
    if (
        rel.suffix != ".lean"
        or rel.as_posix() != name
        or rel.is_absolute()
        or any(p.startswith(".") for p in rel.parts)
        or rel.name == "lakefile.lean"
    ):
        raise LeanError("Expected a relative .lean source path")
    if library == "mathlib" and rel.parts[0] not in ("Mathlib", "Mathlib.lean"):
        raise LeanError("Expected a Mathlib module")
    path = inside(root, name)
    if library == "project" and any(_nested(root / p) for p in rel.parents if p.parts):
        raise LeanError("Nested project is outside this workspace")
    if (not draft or path.exists()) and not _regular(path):
        raise LeanError("Expected an ordinary Lean source")
    return path


def _files(root, library, module=None, *, strict=False):
    def incomplete(error):
        raise error

    prefix = module.split(".") if module else []
    for base, dirs, files in os.walk(root, onerror=incomplete if strict else None):
        folder = Path(base)
        if strict:
            for name in dirs:
                if not name.startswith("."):
                    entry = (folder / name).lstat()
                    if stat.S_ISLNK(entry.st_mode) or getattr(entry, "st_file_attributes", 0) & 0x400:
                        raise LeanError("Cannot track a linked project directory")
        if prefix:
            tail = prefix[len(folder.relative_to(root).parts) :]
            if tail:
                dirs[:] = [d for d in dirs if d == tail[0]]
                files = [tail[0] + ".lean"] if len(tail) == 1 and tail[0] + ".lean" in files else []
        dirs[:] = sorted(
            d
            for d in dirs
            if not d.startswith(".")
            and not (folder / d).is_symlink()
            and (library != "project" or not _nested(folder / d))
            and (library != "mathlib" or folder != root or d == "Mathlib")
        )
        for name in sorted(files):
            if (
                name.startswith(".")
                or not name.endswith(".lean")
                or name == "lakefile.lean"
                or library == "mathlib"
                and folder == root
                and name != "Mathlib.lean"
            ):
                continue
            path = folder / name
            if _regular(path):
                yield path
            elif strict:
                raise LeanError("Cannot track a non-regular Lean input")


# Parse only files containing a search term. The bounded cache is keyed by
# content, so editing a project file or switching library revisions is safe.
_PARSE_LIMIT = 1024 * 1024


def _parse_blocks(module, raw):
    return parse_module(module, raw.decode("utf-8"), {})


_cached_blocks = lru_cache(maxsize=96)(_parse_blocks)


def _blocks(module, raw):
    return (_cached_blocks if len(raw) <= 65536 else _parse_blocks)(module, raw)


def _declaration(block, file, library):
    """A source preview only. A Lean elaborated signature needs a type query."""
    code = block["code"]
    signature = code[:1200]
    depth = 0
    for token in re.finditer(r":=|[(){}\[\]⦃⦄]", _masked(signature)):
        if token[0] == ":=":
            if not depth:
                signature = signature[: token.start()]
                break
        else:
            depth += 1 if token[0] in "([{⦃" else -1
    return dict(
        file=file,
        library=library,
        module=module_name(file),
        name=block["name"],
        keyword=block["keyword"],
        line=block["line"],
        end=block["end"],
        signature=signature.rstrip(),
        text=code.partition("\n")[0][:600],
    )


def _tracked(path, *, source=False):
    """Hash through an ordinary file descriptor, checking attributes around the read."""
    def stamp():
        info = path.lstat()
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
            raise LeanError("Cannot track a non-regular project input")
        return info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns

    before = stamp()
    digest = hashlib.sha256()
    data = bytearray()
    with os.fdopen(open_local(path, os.O_RDONLY), "rb") as stream:
        for chunk in iter(lambda: stream.read(131072), b""):
            digest.update(chunk)
            if source:
                if len(data) + len(chunk) > _PARSE_LIMIT:
                    raise ValueError("large editor input")
                data.extend(chunk)
    if before != stamp():
        raise LeanInputsChanged("Lean input changed while being read.")
    return (before, digest.digest()), data


def _fingerprint(root, target):
    """Conservative fallback for an unknown source layout or header."""
    files = [p for p in _files(root, "project", strict=True) if p != target]
    for name in LAKE_FILES:
        path = root / name
        try:
            path.lstat()
        except FileNotFoundError:
            continue
        files.append(path)
    # Root configuration names are fixed. _tracked rejects non-regular
    # inputs and open_local never follows a final symlink.
    return {path: _tracked(path if path.parent == root else inside(root, path.relative_to(root)))[0]
            for path in files}


def _editor_inputs(root, target, text):
    """Follow a complete import graph or fall back to the whole directory."""
    from .protocol import BASIC_LAKEFILE

    inputs = {}
    try:
        todo = simple_imports(text)
        # No arbitrary Lake code, dependencies, alternate source roots or
        # local overrides of the implicit standard library.
        if any((root / name).exists() or (root / name).is_symlink()
               for name in ("lakefile.lean", "Init.lean", "Init", "Mathlib.lean", "Mathlib")):
            raise ValueError("non-basic layout")
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            path = inside(root, name)
            if name != "lakefile.toml" and not path.exists():
                continue
            inputs[path], data = _tracked(path, source=True)
            if name == "lakefile.toml":
                config = data.decode().replace("\r\n", "\n")
                if config != BASIC_LAKEFILE and not re.fullmatch(
                    r'\s*name\s*=\s*"Main"\s+\[\[lean_lib\]\]\s+name\s*=\s*"Main"\s*', config
                ):
                    raise ValueError("unknown Lake configuration")
            if name == "lake-manifest.json":
                cfg = json.loads(data)
                if not isinstance(cfg, dict) or cfg.get("packages") != []:
                    raise ValueError("unknown packages")

        # Preserve the mode even if there are currently no unrelated files.
        inputs[None] = tuple(sorted(todo))
        seen = {"Init"}
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            path = _source(root, name.replace(".", "/") + ".lean", "project")
            if path == target:
                raise ValueError("recursive import")
            inputs[path], data = _tracked(path, source=True)
            code = data.decode()
            reject_commands(code)
            todo.update(simple_imports(code) - seen)
        return inputs
    except (ValueError, FileNotFoundError, ProofError) as exc:
        if isinstance(exc, LeanInputsChanged):
            raise
        return _fingerprint(root, target)


def _position(lines, line, column):
    if (
        type(line) is not int
        or type(column) is not int
        or not 1 <= line <= len(lines)
        or not 1 <= column <= len(lines[line - 1]) + 1
    ):
        raise LeanError("Use 1-based line and character positions within the draft")
    return line - 1, len(lines[line - 1][: column - 1].encode("utf-16-le")) // 2


def _diagnostic(lines, item):
    def point(side):
        pos = item["range"][side]
        i, units = pos["line"], pos["character"]
        line = lines[i] if 0 <= i < len(lines) else ""
        prefix = line.encode("utf-16-le")[: units * 2].decode("utf-16-le", errors="ignore")
        return i + 1, len(prefix) + 1

    start, col = point("start")
    end, last = point("end")
    level = {2: "warning", 3: "info", 4: "hint"}.get(item.get("severity"), "error")
    return dict(
        severity=level, line=start, column=col, end_line=end, end_column=last, message=item["message"]
    )


def _probe(name, header):
    """Extract names, never splice a caller-provided command into the query."""
    if not isinstance(name, str) or not MODULE.fullmatch(name):
        raise LeanError("Expected a qualified Lean declaration name")
    reject_commands(header)
    commands = []
    for line in header.splitlines():
        words = line.split("--", 1)[0].split()
        if not words:
            continue
        if words[0] == "public":
            words = words[1:]
        if not words or words[0] not in ("import", "open"):
            continue
        command, *names = words
        if command == "import" and names[:1] == ["all"]:
            names = names[1:]
        if command == "open" and names[:1] == ["scoped"]:
            command, names = "open scoped", names[1:]
        if names and all(MODULE.fullmatch(n) for n in names):
            commands.append(" ".join([command] + names))
        elif command == "import":
            raise LeanError("Expected an import of named Lean modules")
    return "\n".join(commands + ["#check " + name]) + "\n", len(commands)


def _draft(text, modules):
    reject_commands(text)
    # Only registered auxiliary headers may precede the main tactic proof.
    declarations = re.findall(
        r"(?m)^\s*(?:(?:private|public|protected|noncomputable)\s+)*"
        r"(theorem|lemma|example|def|abbrev|instance|inductive|structure)\b"
        r"(?:[ \t]+([\w.']+))?",
        text,
    )
    if (
        not declarations
        or declarations[-1][0] not in ("lemma", "theorem", "example", "def")
        or [name for _, name in declarations[:-1]] != [m["decl"] for m in modules]
        or not re.search(r":=\s*by\b", text)
    ):
        raise LeanError("Expected the registered declarations and a single tactic proof draft")


def _batch_document(drafts):
    """Combine rendered previews in separate sections, dependencies first.

    Provisional previews bind unproved prerequisites as arguments. Never introduce
    an axiom, placeholder, or an import of a not-yet-published sibling module.
    """
    imports, bodies = {}, {}
    local = {module_name(d["file"]) for d in drafts.values() if d.get("named")}
    for goal, draft in drafts.items():
        if not draft["proof"].strip():
            continue
        text = draft["text"]
        _draft(text, ())
        declaration = _DECL.search(text)
        if not declaration:
            raise LeanError("预览需要单条命题声明")
        preamble = []
        for line in text[: declaration.start()].splitlines():
            directive = line.strip().removeprefix("public ")
            if directive.startswith("import "):
                if directive[7:].strip() not in local:
                    imports[directive] = None
            elif directive not in ("module", "section", "@[expose] public section"):
                preamble.append(line)
        body = text[declaration.start() :] if draft.get("named") else "example" + text[declaration.end() :]
        offset = len(preamble) + 1 + body.partition(":= by\n")[0].count("\n") + 1
        bodies[goal] = (["section", *preamble, *body.splitlines(), "end"], offset)
    if not bodies:
        raise LeanError("请先填写至少一份草稿")
    lines = list(imports)
    locations = {}
    for goal, (part, offset) in bodies.items():
        start = len(lines) + 1
        lines.extend(part)
        locations[goal] = start, start + offset, len(lines)
    return "\n".join(lines) + "\n", locations


def _file_worker(root):
    """Only the known worker protocol with ordinary Lake server arguments."""
    try:
        import tomllib
        # A worker does not acknowledge initialization until a file is
        # opened. Let ordinary Lake setup create the first manifest.
        if (not (root / "lake-manifest.json").is_file() or (root / "lakefile.lean").exists()
                or inside(root, "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.35.0"):
            return False
        config = tomllib.loads(inside(root, "lakefile.toml").read_text(encoding="utf-8"))
        return (config.get("name") == "Main" and not config.get("moreGlobalServerArgs")
                and not config.get("moreServerArgs"))
    except (ImportError, ValueError, OSError, ProofError):
        return False


class LeanTools:
    """Keep at most one draft and one type-lookup document per workspace."""

    def __init__(self, timeout=60, cancel=None):
        self.timeout = timeout
        self.cancel = cancel
        self._servers = {}
        self._permit = None
        self._expiry = None
        self._idle_since = 0
        self._cold = {}
        self._keep_failed = False
        self._lock = RLock()

    @property
    def keep_failed(self):
        # The queue reads this hint under its own lock. Never wait for a query
        # here: that query may itself need a project read guard.
        return self._keep_failed

    def _release(self):
        if self._expiry is not None:
            self._expiry.set()
            self._expiry = None
        if self._permit is not None:
            self._permit.close()
            self._permit = None

    def close(self, *, reason="closed"):
        with self._lock:
            self._keep_failed = False
            for key, entry in self._servers.items():
                entry["server"].close()
                self._cold[key] = ("released", reason)
            self._servers.clear()
            self._release()

    def _expire(self, done):
        # A warm editor still consumes memory. Retain it only while idle
        # capacity exists. Never interrupt an active request or a new lease.
        while not done.wait(1):
            with self._lock:
                if self._expiry is not done:
                    return
                try:
                    info = host_resources.status()
                    release = (
                        info["waiting"]["lean"] or info["reason"] != "normal"
                        or info["active"]["lean"] > info["lean_limit"]
                        or monotonic() - self._idle_since >= 30
                    )
                except (OSError, ValueError):
                    release = True
                if release:
                    self.close(reason="host")
                    return

    def _remaining(self, start, limit=None):
        if self.cancel is not None and self.cancel.is_set():
            raise LeanError("Lean query cancelled")
        left = min(self.timeout, limit or self.timeout) - (monotonic() - start)
        if left <= 0:
            raise _Deadline("Lean query timed out")
        return left

    @contextmanager
    def _scope(self, workspace):
        start = monotonic()
        try:
            root = Path(workspace).resolve(strict=True)
            if not root.is_dir() or not lake_root(root):
                raise LeanError("Expected a Lake workspace")
            self._remaining(start)
            yield root, start
        except LeanError:
            raise
        except (OSError, ProofError, ValueError, subprocess.TimeoutExpired) as exc:
            raise LeanError(str(exc)) from exc

    def _document(self, root, file, text, start, *, method=None, position=None, probe=False, revision=None):
        opts = dict(method=method, position=position, probe=probe, revision=revision)

        def execute(limit):
            return self._leased_query(root, file, text, start, dict(opts, limit=limit))

        # Only the coordinator supplies a transitive, revision-checked base.
        # A standalone query may create a manifest, so it never joins a flight.
        if not revision or not isinstance(revision[0], str) or not revision[0]:
            return execute(None)

        def revalidate():
            if revision[0] != revision[1]():
                raise LeanInputsChanged("诊断期间依赖发生变化")

        document = root, file, probe, revision[0], hashlib.sha256(text.encode()).digest()
        return requests.run(document, (method, position), execute, lambda: self._remaining(start), revalidate)

    def _leased_query(self, root, file, text, start, opts):
        if not host_resources.ENABLED:
            return self._query(root, file, text, start, **opts)
        with self._lock:
            if self._servers and (root, opts["probe"]) not in self._servers:
                self.close(reason="host")
            if self._permit is None:
                queued = monotonic()
                self._permit = host_resources.acquire(
                    "lean", cancelled=self.cancel.is_set if self.cancel is not None else None
                )
                start += monotonic() - queued
            try:
                return self._query(root, file, text, start, **opts)
            finally:
                self._idle_since = monotonic()
                if not self._servers:
                    self._release()
                elif self._expiry is None:
                    self._expiry = Event()
                    try:
                        Thread(target=self._expire, args=(self._expiry,), daemon=True).start()
                    except RuntimeError:
                        self.close(reason="host")

    def _query(self, root, file, text, start, *, method, position, probe, revision, limit=None):
        path = _source(root, file, "project", draft=True)
        lines = text.replace("\r\n", "\n").split("\n")
        if method:
            pos = _position(lines, *position)
        key = root, probe
        with self._lock:
            old = self._servers.get(key)
            # Runtime sessions already computed the target's transitive inputs.
            # Standalone clients can use a closed, package-free import graph.
            current = revision[1] if revision else lambda: _editor_inputs(root, path, text)
            try:
                inputs = revision[0] if revision else current()
            except (OSError, ValueError, ProofError):
                self._keep_failed = False
                if old:
                    self._servers.pop(key)["server"].close(force=True)
                    self._cold[key] = ("query_failed", None)
                raise
            reason = release = None
            if not old:
                reason, release = self._cold.pop(key, ("first_open", None))
            elif old["path"] != path:
                reason = "path_changed"
            elif old["server"].proc.poll() is not None:
                reason = "server_exited"
            elif old["inputs"] != inputs:
                reason = "inputs_changed"
            self._keep_failed = False
            if old and reason:
                self._servers.pop(key)["server"].close()
                old = None
            server = old["server"] if old else Server(path, self._remaining(start, limit), cancel=self.cancel)
            stages = Phases()
            stages.mark("startup")
            try:
                if not old:
                    server.worker = not probe and _file_worker(root)
                    server.start(root, env=_env(), stderr=subprocess.DEVNULL)
                    if not revision:
                        # Lake may create its manifest, but must not silently
                        # adopt changed sources or a rewritten configuration.
                        opened = current()
                        manifest = root / "lake-manifest.json"
                        if manifest not in inputs and manifest in opened:
                            with os.fdopen(open_local(manifest, os.O_RDONLY), "rb") as stream:
                                raw_manifest = stream.read()
                            config = json.loads(raw_manifest)
                            if (isinstance(config, dict) and config.get("packages") == []
                                    and hashlib.sha256(raw_manifest).digest() == opened[manifest][1]):
                                inputs[manifest] = opened[manifest]
                        if inputs != opened:
                            raise LeanInputsChanged("Lean sources changed during editor startup.")
                stages.mark("diagnostics")
                server.timeout = self._remaining(start, limit)
                try:
                    raw = old["raw"] if old and old["text"] == text else server.check(text, build_mode="never")
                except OSError as exc:
                    if server.worker is not True or isinstance(exc, (InterruptedError, TimeoutError)):
                        raise
                    # A change of imports can ask the watchdog for a restart.
                    # Discard the entire failed channel; use the ordinary server
                    # for this document, within the original deadline.
                    server.close(force=True)
                    old = None
                    stages.mark("restart")
                    reason = "worker_reopened"
                    server = Server(path, self._remaining(start, limit), cancel=self.cancel)
                    server.start(root, env=_env(), stderr=subprocess.DEVNULL)
                    stages.mark("diagnostics")
                    server.timeout = self._remaining(start, limit)
                    raw = server.check(text, build_mode="never")
                # Lake's no-build path reports a missing/outdated import as a
                # header diagnostic. Reopen once with a serialized setup-file.
                if any(
                    d.get("message", "").startswith("Imports are out of date and must be rebuilt")
                    for d in raw
                ):
                    server.close()
                    old = None
                    stages.mark("imports_wait")
                    reason = "imports_rebuilt"
                    while not _IMPORT_BUILD.acquire(timeout=min(0.1, self._remaining(start, limit))):
                        pass
                    try:
                        stages.mark("imports")
                        server = Server(path, self._remaining(start, limit), cancel=self.cancel)
                        server.start(root, env=_env(), stderr=subprocess.DEVNULL)
                        server.timeout = self._remaining(start, limit)
                        raw = server.check(text, build_mode="once")
                    except BaseException:
                        # Keep the build permit until all writers have exited.
                        server.close(force=True)
                        raise
                    finally:
                        _IMPORT_BUILD.release()
                result = None
                if method:
                    stages.mark("goals")
                    server.timeout = self._remaining(start, limit)
                    result = server.at(method, *pos)
                stages.mark("revalidate")
                if inputs != current():
                    raise LeanInputsChanged(
                        "Lean sources changed during this query. Retry with fresh imports."
                    )
                self._servers[key] = dict(path=path, inputs=inputs, server=server, raw=raw, text=text)
            except BaseException as exc:
                phase = stages.current
                stages.mark("cleanup")
                self._servers.pop(key, None)
                self._cold[key] = ("query_failed", None)
                server.close(force=True)
                stages.mark(None)
                if isinstance(exc, (TimeoutError, _Deadline)):
                    raise DiagnosticUnavailable(phase, stages.times) from exc
                raise
            stages.mark(None)
            diagnostics = [_diagnostic(lines, item) for item in raw]
            # Search tactics such as apply? can close goals with sorryAx.
            # Keep Lean's suggestions, but never auto-submit such a draft.
            if not probe:
                for d in diagnostics:
                    if d["severity"] == "warning" and d["message"].strip() == "declaration uses `sorry`":
                        d.update(severity="error", message="declaration uses `sorry`\n请补全策略留下的目标")
            ok = not any(d["severity"] == "error" for d in diagnostics)
            self._keep_failed = not probe and not ok
            data = dict(
                ok=ok,
                version=server.version,
                reused=bool(old),
                input_scope="revision" if revision else ("imports" if None in inputs else "directory"),
                backend="file" if server.worker is True else "workspace",
                editor_ms=stages.times,
                diagnostics=diagnostics,
                duration_ms=_elapsed(start),
            )
            if reason:
                data["cold_reason"] = reason
            if reason == "released":
                data["release_reason"] = release
            return data, result

    def check(self, workspace, file, text, *, modules=(), revision=None):
        with self._scope(workspace) as (root, start):
            _draft(text, modules)
            return self._document(root, file, text, start, revision=revision)[0]

    def check_batch(self, workspace, drafts, *, revision):
        """One warm document. Return errors relative to each original tactic body."""
        text, locations = _batch_document(drafts)
        with self._scope(workspace) as (root, start):
            data, _ = self._document(root, "TenonBatch.lean", text, start, revision=revision)
        errors = {}
        for d in data.pop("diagnostics"):
            if d["severity"] != "error":
                continue
            key, line = None, d["line"]
            for goal, (first, body, last) in locations.items():
                if first <= line <= last:
                    key, line = goal, max(0, line - body + 1)
                    break
            errors.setdefault(key, []).append(dict(line=line, column=d["column"], message=d["message"]))
        return dict(data, errors=errors, checked=list(locations))

    def goals(self, workspace, file, text, line, column, *, modules=(), revision=None):
        """None means outside tactic mode. An empty list means all goals closed."""
        with self._scope(workspace) as (root, start):
            _draft(text, modules)
            data, result = self._document(
                root, file, text, start, method="$/lean/plainGoal", position=(line, column), revision=revision
            )
            return dict(data, line=line, column=column, goals=None if result is None else result["goals"])

    def _libraries(self, root, library, start):
        if library not in ("project", "lean", "mathlib", "all"):
            raise LeanError("Unknown Lean source library")
        if library in ("project", "all"):
            yield "project", root
        if library in ("mathlib", "all"):
            packages = inside(root, ".lake/packages")
            package = packages / "mathlib"
            if package.is_symlink():
                # ProofProject attaches a pinned external cache by symlink.
                manifest = inside(root, "lake-manifest.json")
                entries = (
                    json.loads(manifest.read_text(encoding="utf-8"))["packages"] if manifest.is_file() else []
                )
                if not any(
                    p.get("type") == "git"
                    and p.get("name") == "mathlib"
                    and p.get("rev")
                    and p.get("url", "")
                    .rstrip("/")
                    .removesuffix(".git")
                    .endswith("/leanprover-community/mathlib4")
                    for p in entries
                ):
                    raise LeanError("Mathlib cache has no pinned Lake dependency")
            package = package.resolve()
            if (
                (package / "Mathlib").is_dir()
                and not (package / "Mathlib").is_symlink()
                and not (package / ".tenon").exists()
            ):
                yield "mathlib", package
            elif library == "mathlib":
                raise LeanError("Mathlib is not available in this workspace")
        if library in ("lean", "all"):
            # Ask the project's pinned toolchain, never a path supplied by the model.
            with subprocess.Popen(
                ["lean", "--print-prefix"],
                cwd=root,
                env=_env(),
                stdout=subprocess.PIPE,
                stderr=subprocess.DEVNULL,
                text=True,
                encoding="utf-8",
            ) as proc:
                try:
                    while True:
                        try:
                            out = proc.communicate(timeout=min(0.1, self._remaining(start)))[0]
                            break
                        except subprocess.TimeoutExpired:
                            continue
                finally:
                    if proc.poll() is None:
                        proc.kill()
            prefix = Path(out.strip())
            if proc.returncode or not prefix.is_absolute():
                raise LeanError("Could not locate Lean's toolchain")
            yield "lean", (prefix / "src/lean").resolve(strict=True)

    def read(self, workspace, file, *, start=1, end=None, library="project"):
        """Read a bounded, 1-based inclusive range of a known Lean source."""
        with self._scope(workspace) as (root, began):
            if (
                library == "all"
                or type(start) is not int
                or start < 1
                or end is not None
                and (type(end) is not int or end < start)
            ):
                raise LeanError("Expected one library and a valid line range")
            _, folder = next(self._libraries(root, library, began))
            path = _source(folder, file, library)
            last = min(start + 179, end) if end is not None else start + 179
            lines, truncated, size = [], False, 0
            with path.open(encoding="utf-8") as stream:
                for number, line in enumerate(stream, 1):
                    if number % 512 == 0:
                        self._remaining(began)
                    if number < start:
                        continue
                    if number > last or size >= 24000:
                        truncated = end is None or number <= end
                        break
                    lines.append(line[: 24000 - size])
                    size += len(line)
                    if size > 24000:
                        truncated = True
                        break
            if not lines:
                raise LeanError("Start line is beyond the end of this source")
            return dict(
                file=file,
                library=library,
                start=start,
                end=start + len(lines) - 1,
                text="".join(lines),
                truncated=truncated,
                duration_ms=_elapsed(began),
            )

    def files(self, workspace, *, library="project", limit=200):
        """List source names relative to one library, suitable for read()."""
        with self._scope(workspace) as (root, start):
            if library == "all" or type(limit) is not int or not 1 <= limit <= 1000:
                raise LeanError("Expected one library and a limit from 1 to 1000")
            _, folder = next(self._libraries(root, library, start))
            files = []
            for path in _files(folder, library):
                self._remaining(start)
                if len(files) == limit:
                    return dict(files=files, truncated=True, duration_ms=_elapsed(start))
                files.append(path.relative_to(folder).as_posix())
            return dict(files=files, truncated=False, duration_ms=_elapsed(start))

    @staticmethod
    def _ranked_hits(raw, file, label, terms, ranked, limit, exact):
        """Prefer full names over suffixes, then allow partial names.

        When a bucket is full, a partial name cannot improve it. Avoid
        parsing a whole module for a word inside a longer identifier.
        """
        candidates = []
        for q in terms:
            bucket = ranked[q]
            if exact or len(bucket) > limit:
                short = re.escape(q.rpartition(".")[2].encode("utf-8"))
                if not re.search(rb"(?<![A-Za-z0-9_'])" + short + rb"(?![A-Za-z0-9_'])", raw):
                    continue
            candidates.append(q)
        if not candidates:
            return
        for b in _blocks(module_name(file), raw):
            name = b["name"]
            for q in candidates:
                if name == q:
                    rank = 0
                elif name.endswith("." + q):
                    rank = 1
                elif not exact and q in name:
                    rank = 2
                else:
                    continue
                bucket = ranked[q]
                if len(bucket) > limit and bucket[-1][0] <= rank:
                    continue
                item = _declaration(b, file, label)
                if exact:
                    item.update(code=b["code"][:16000], truncated=len(b["code"]) > 16000)
                bucket.append((rank, item))
                bucket.sort(key=lambda pair: pair[0])
                del bucket[limit + 1 :]

    def _find(self, root, library, start, terms, limit, view, module=None):
        """Scan once per batch, with independent limits and literal fallback.

        For a qualified name, namespaces can appear on different lines. Use
        all components as byte filters, then check the actual declaration.
        """
        literals = {q: [] for q in terms}
        ranked = {q: [] for q in terms}
        needles = {
            q: [
                part.encode("utf-8")
                for part in (q.split(".") if view != "text" and MODULE.fullmatch(q) else [q])
            ]
            for q in terms
        }
        folders, partial = {}, False
        for label, folder in self._libraries(root, library, start):
            folders[label] = folder
            for path in _files(folder, label, module):
                self._remaining(start)
                with path.open("rb") as stream:
                    raw = stream.read(_PARSE_LIMIT + 1)
                large = len(raw) > _PARSE_LIMIT
                hits = [q for q, parts in needles.items() if large or all(p in raw for p in parts)]
                if not hits:
                    continue
                file = path.relative_to(folder).as_posix()
                if view != "text":
                    # Never index an incomplete module. Large files remain
                    # searchable as literal text and readable in line windows.
                    if large:
                        partial = True
                    else:
                        self._ranked_hits(raw, file, label, hits, ranked, limit, view == "source")
                scan = [q for q in hits if view != "source" and not ranked[q] and len(literals[q]) <= limit]
                if not scan:
                    continue
                lines = (
                    path.open(encoding="utf-8") if large else io.StringIO(raw.decode("utf-8"), newline=None)
                )
                with lines:
                    for number, line in enumerate(lines, 1):
                        if number % 1024 == 0:
                            self._remaining(start)
                        for q in scan[:]:
                            if q in line:
                                literals[q].append(
                                    dict(file=file, library=label, line=number, text=line.rstrip()[:600])
                                )
                                if len(literals[q]) > limit:
                                    scan.remove(q)
                                    if view == "text":
                                        del needles[q]
                        if not scan:
                            break
                if not needles:
                    break
            # Definitions come from the first library with a fully qualified hit.
            if not needles or view == "source" and any(b and b[0][0] == 0 for b in ranked.values()):
                break
        self._remaining(start)
        results = []
        for q in terms:
            hits = ranked[q]
            if view == "source" and hits and hits[0][0] == 0:
                hits = [pair for pair in hits if pair[0] == 0]
            items = [item for _, item in hits] or literals[q]
            row = dict(query=q, matches=items[:limit], truncated=len(items) > limit or partial)
            if view == "declarations":
                row["view"] = "declarations" if hits or not items else "text"
            results.append(row)
        return results, folders

    def search(
        self, workspace, query=None, *, queries=None, limit=12, library="project", view="text", module=None
    ):
        """Literal text or declaration names, filtered by a module prefix."""
        with self._scope(workspace) as (root, start):
            if (
                (query is None) == (queries is None)
                or queries is not None
                and (not isinstance(queries, list) or not 1 <= len(queries) <= 12)
            ):
                raise LeanError("Provide either query or a list of 1 to 12 queries")
            terms = queries if queries is not None else [query]
            size = 1024 if queries is not None or view == "declarations" else 200000
            if (
                any(
                    not isinstance(q, str) or not q.strip() or "\n" in q or "\r" in q or len(q) > size
                    for q in terms
                )
                or type(limit) is not int
                or not 1 <= limit <= 100
            ):
                raise LeanError(
                    f"Expected single-line queries up to {size} characters and a limit from 1 to 100"
                )
            if view not in ("text", "declarations") or (
                module is not None
                and module != ""
                and (not isinstance(module, str) or not MODULE.fullmatch(module))
            ):
                raise LeanError("Expected text or declarations and an optional Lean module prefix")
            rows, _ = self._find(root, library, start, terms, limit, view, module)
            if queries is None:
                rows[0].pop("query")
                return dict(rows[0], duration_ms=_elapsed(start))
            return dict(
                results=rows, truncated=any(r["truncated"] for r in rows), duration_ms=_elapsed(start)
            )

    def _locations(self, root, library, start, links):
        matches = []
        if not links:
            return matches
        for label, folder in self._libraries(root, library, start):
            for link in links:
                uri = urlsplit(link.get("targetUri", link.get("uri", "")))
                if uri.scheme != "file" or uri.netloc:
                    continue
                path = Path(url2pathname(uri.path))
                if label == "mathlib":
                    package = root / ".lake" / "packages" / "mathlib"
                    if package in path.parents:
                        path = folder / path.relative_to(package)
                if folder not in path.parents:
                    continue
                name = path.relative_to(folder).as_posix()
                try:
                    path = _source(folder, name, label)
                except (ProofError, OSError):
                    continue
                location = link.get("targetSelectionRange", link.get("range"))
                number = location["start"]["line"] + 1
                with path.open(encoding="utf-8") as stream:
                    for n, line in enumerate(stream, 1):
                        if n == number:
                            matches.append(dict(file=name, library=label, line=n, text=line.rstrip()[:600]))
                            break
            if matches:
                break
        return matches

    def _definitions(self, folders, start, matches, depth):
        """Follow only visible definitions in the same library.

        The catalogue resolver also handles local binders and ambiguous
        opens. Limit its input as well as the result, even for import Mathlib.
        """
        pending = deque((m["library"], m["file"]) for m in matches)
        seen, blocks, imports, partial = set(), {}, {}, False
        while pending:
            self._remaining(start)
            label, file = pending.popleft()
            if (label, file) in seen:
                continue
            if len(seen) >= 32:
                partial = True
                break
            seen.add((label, file))
            try:
                path = _source(folders[label], file, label)
            except (OSError, ProofError):
                # Imports from another library are outside this lookup.
                continue
            with path.open("rb") as stream:
                raw = stream.read(_PARSE_LIMIT + 1)
            if len(raw) > _PARSE_LIMIT:
                partial = True
                continue
            mod = module_name(file)
            declarations = _blocks(mod, raw)
            if len(blocks) + len(declarations) > 1024:
                partial = True
                continue
            for b in declarations:
                uid = (label, file, b["line"])
                blocks[uid] = dict(b, id=uid, module=mod, workspace=label, file=file)
            deps = sorted(module_imports(raw.decode("utf-8")))
            partial |= len(deps) > 32
            imports[label, mod] = deps[:32]
            for dep in imports[label, mod]:
                pending.append((label, dep.replace(".", "/") + ".lean"))
        resolve_refs(list(blocks.values()), imports=imports)
        queue = deque((m, 0) for m in matches)
        visited = {(m["library"], m["file"], m["line"]) for m in matches}
        definitions = []
        while queue:
            self._remaining(start)
            item, level = queue.popleft()
            b = blocks.get((item["library"], item["file"], item["line"]))
            if not b or level >= depth:
                continue
            item["refs"] = []
            for ref in b["refs"]:
                uid = ref["id"]
                target = blocks[uid]
                if target["kind"] != "definition":
                    continue
                if uid not in visited and len(definitions) >= 12:
                    partial = True
                    break
                item["refs"].append(target["name"])
                if uid in visited:
                    continue
                visited.add(uid)
                entry = _declaration(target, target["file"], target["workspace"])
                entry.update(
                    code=target["code"][:4000], depth=level + 1, truncated=len(target["code"]) > 4000
                )
                partial |= entry["truncated"]
                definitions.append(entry)
                queue.append((entry, level + 1))
        return definitions, partial

    def types(self, workspace, names, *, header="", revision=None):
        """One document and one diagnostic pass, retaining misses in request order."""
        if (
            not isinstance(names, list)
            or not 1 <= len(names) <= 24
            or any(not isinstance(n, str) or len(n) > 1024 or not MODULE.fullmatch(n) for n in names)
        ):
            raise LeanError("请提供 1 至 24 个 Lean 声明名")
        text, start_line = _probe(names[0], header)
        text += "".join("#check " + n + "\n" for n in names[1:])
        with self._scope(workspace) as (root, start):
            data, _ = self._document(root, "TenonTypeLookup.lean", text, start, probe=True, revision=revision)
        diagnostics = data.pop("diagnostics")
        rows = []
        for line, name in enumerate(names, start_line + 1):
            row = dict(name=name)
            for d in diagnostics:
                if d["line"] == line and d["severity"] in ("error", "info"):
                    row["error" if d["severity"] == "error" else "type"] = d["message"]
            if "type" not in row:
                row.setdefault("error", "未能解析声明")
            rows.append(row)
        errors = [d for d in diagnostics if d["line"] <= start_line and d["severity"] == "error"]
        return dict(data, results=rows, diagnostics=errors, ok=data["ok"] and all("type" in r for r in rows))

    def definition(self, workspace, name, *, header="", library="all", mode="type", depth=0, revision=None):
        """Source candidates are distinct from elaboration in the task's imports."""
        with self._scope(workspace) as (root, start):
            if library not in ("project", "lean", "mathlib", "all"):
                raise LeanError("Unknown Lean source library")
            if mode not in ("type", "source") or type(depth) is not int or not 0 <= depth <= 3:
                raise LeanError("Expected type or source and a depth from 0 to 3")
            if mode == "source":
                if not isinstance(name, str) or len(name) > 1024 or not MODULE.fullmatch(name):
                    raise LeanError("Expected a qualified Lean declaration name")
                rows, folders = self._find(root, library, start, [name.removeprefix("_root_.")], 8, "source")
                row = rows[0]
                definitions, more = (
                    self._definitions(folders, start, row["matches"], depth) if depth else ([], False)
                )
                return dict(
                    mode="source",
                    name=name,
                    matches=row["matches"],
                    definitions=definitions,
                    truncated=more or row["truncated"] or any(m["truncated"] for m in row["matches"]),
                    duration_ms=_elapsed(start),
                )
            if depth:
                raise LeanError("Recursive definitions require source mode")
            if library == "mathlib" and not header:
                next(self._libraries(root, library, start))
                header = "import Mathlib"
            text, index = _probe(name, header)
            data, links = self._document(
                root,
                "TenonTypeLookup.lean",
                text,
                start,
                probe=True,
                method="textDocument/definition",
                position=(index + 1, 8),
                revision=revision,
            )
            signature = next(
                (
                    d["message"]
                    for d in data["diagnostics"]
                    if d["line"] == index + 1 and d["severity"] == "info"
                ),
                None,
            )
            matches = self._locations(root, library, start, links)
            # A project declaration can exist on disk but be unimported or
            # not built yet. Report source candidates separately from #check.
            if not matches and library in ("project", "all"):
                rows, _ = self._find(root, "project", start, [name], 8, "source")
                matches = [{k: m[k] for k in ("file", "library", "line", "text")} for m in rows[0]["matches"]]
            return dict(
                data,
                name=name,
                type=signature,
                matches=matches,
                ok=data["ok"] and signature is not None,
                duration_ms=_elapsed(start),
            )
