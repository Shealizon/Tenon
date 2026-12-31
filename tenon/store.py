"""Single-writer JSON state and append-only evidence for a small local run."""

from collections import deque
from contextlib import nullcontext
import hashlib
import json
import subprocess
import sys
from dataclasses import asdict
from pathlib import Path
from time import monotonic

from .portable import private_output, relative_path
from .models import Node, OperationLog, Workspace


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    """Hash the complete file with bounded memory, including large evidence logs."""
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def caller_output(text):
    """Fingerprint the entire stripped Lean output, including any clipped tail."""
    data = text.encode()
    return {"version": 1, "bytes": len(data), "sha256": digest(data)}


def write(path, obj):
    with private_output(path, text=True) as f:
        json.dump(obj, f, ensure_ascii=False, indent=2)
        f.write("\n")


def sparse(record):
    return {k: v for k, v in asdict(record).items() if v is not None}


def validate(workspace, nodes):
    for n in nodes:
        if n.source is not None and (not isinstance(n.source, str) or not n.source.strip()):
            raise ValueError("Expected a nonempty source reference")
        if (
            not all(isinstance(s, str) and s.strip() for s in (n.id, n.title, n.literal_statement))
            or not isinstance(n.depends_on, list)
            or not all(isinstance(s, str) for s in n.depends_on)
        ):
            raise ValueError("Expected a node ID, title, statement and list of dependency IDs")
    by_id = {n.id: n for n in nodes}
    if len(by_id) != len(nodes) or workspace.root_node_id not in by_id:
        raise ValueError("Duplicate node id or missing root")
    names = [n.lean_decl_name for n in nodes if n.lean_decl_name]
    if len(set(names)) != len(names):
        raise ValueError("Duplicate Lean declaration")
    for edges in (lambda n: n.depends_on, lambda n: (n.parent_id,) if n.parent_id else ()):
        done, active = set(), set()
        # Keep DFS iterators on an explicit stack so deep chains need no Python recursion.
        for start in by_id:
            if start in done:
                continue
            active.add(start)
            stack = [(start, iter(edges(by_id[start])))]
            while stack:
                key, remaining = stack[-1]
                for dep in remaining:
                    if dep in done:
                        continue
                    if dep in active or dep not in by_id:
                        raise ValueError(f"Cycle or unknown node: {dep}")
                    active.add(dep)
                    stack.append((dep, iter(edges(by_id[dep]))))
                    break
                else:
                    stack.pop()
                    active.remove(key)
                    done.add(key)


class Store:
    def __init__(self, root, actor="human", *, trace=None):
        self.root = Path(root).resolve()
        self.state = self.root / ".tenon"
        self.actor = actor
        # Trace metadata is only for attribution. It never grants permissions
        # or changes the executor, operation IDs, snapshots or verification.
        fields = {"run_id", "call_id", "requested_by", "actor_type", "role", "task", "tool", "caller_channel"}
        if trace is not None and (
            not isinstance(trace, dict)
            or trace.keys() - fields
            or not trace.get("run_id")
            or not trace.get("call_id")
            or any(not isinstance(v, str) or not v.strip() for v in trace.values() if v is not None)
        ):
            raise ValueError("Invalid runtime trace")
        self.trace = dict(trace or {})

    def init(self, workspace, nodes):
        validate(workspace, nodes)
        self.state.mkdir()
        (self.state / "snapshots").mkdir()
        write(self.state / "workspace.json", sparse(workspace))
        write(self.state / "nodes.json", [self.node_data(n) for n in nodes])
        for name in ("operations", "verifications"):
            (self.state / (name + ".jsonl")).touch()
        self.log(
            "init",
            "创建证明工作区与初始任务树",
            f"{workspace.title}，共 {len(nodes)} 个节点，根节点 {workspace.root_node_id}",
        )

    def load(self):
        def read(name):
            return json.loads((self.state / name).read_text(encoding="utf-8"))

        workspace = Workspace(**read("workspace.json"))
        nodes = [Node(**n) for n in read("nodes.json")]
        validate(workspace, nodes)
        return workspace, nodes

    @staticmethod
    def node_data(node):
        data = asdict(node)
        for key in ("header_hash", "lean_decl_name", "lean_file", "notes", "source"):
            if not data[key]:
                del data[key]
        return data

    def save_nodes(self, nodes, intent, diff_summary, action_kind="update_nodes", workspace=None, **kwargs):
        validate(workspace or self.load()[0], nodes)
        if workspace is not None:
            write(self.state / "workspace.json", sparse(workspace))
        write(self.state / "nodes.json", [self.node_data(n) for n in nodes])
        self.log(action_kind, intent, diff_summary, **kwargs)

    def append(self, name, record):
        data = asdict(record)
        if name == "verifications":
            for key in ("run_id", "call_id"):
                if key in self.trace:
                    data[key] = self.trace[key]
            for key in (
                "statement_hash",
                "direct_refs",
                "external_refs",
                "mathlib_refs",
                "run_id",
                "call_id",
            ):
                if data.get(key) is None:
                    data.pop(key, None)
        if name == "operations":
            data.update(self.trace)
            # Immutable manifests allow random access even if an earlier line is missing.
            files = data.pop("snapshots")
            data["snapshot"] = self.blob(json.dumps(files, sort_keys=True).encode())
            data = {k: v for k, v in data.items() if v is not None}
        with (self.state / (name + ".jsonl")).open("a", encoding="utf-8", newline="\n") as f:
            f.write(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n")

    def blob(self, data):
        key = digest(data)
        dest = self.state / "snapshots" / key
        if not dest.exists():
            dest.write_bytes(data)
        return key

    def read_blob(self, key):
        if len(key) != 64 or any(c not in "0123456789abcdef" for c in key):
            raise ValueError("Invalid snapshot key")
        data = (self.state / "snapshots" / key).read_bytes()
        if digest(data) != key:
            raise ValueError("Corrupt snapshot: " + key)
        return data

    def snapshot(self, persist=True):
        # Keep failed edits recoverable even without a Git commit for each action.
        files = [self.state / "nodes.json", self.state / "workspace.json"]
        files.extend(self.root / s for s in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))
        for p in self.root.iterdir():
            if p.name.startswith(".") or p.is_symlink():
                continue
            if p.is_dir():
                files.extend(p.rglob("*.lean"))
            elif p.suffix == ".lean":
                files.append(p)
        result = {}
        for p in sorted(files):
            if p.is_file() and not p.is_symlink():
                result[p.relative_to(self.root).as_posix()] = (self.blob if persist else digest)(
                    p.read_bytes()
                )
        return result

    def log(
        self,
        action_kind,
        intent,
        diff_summary,
        *,
        node_id=None,
        outcome="success",
        friction=None,
        duration_ms=None,
        channel="python",
        argv=None,
        exit_code=None,
        stdin_hash=None,
        phase_ms=None,
        caller_key=None,
        caller_batch=None,
        caller_fallback=None,
        caller_plan=None,
        snapshots=None,
        caller_output=None,
    ):
        if outcome not in ("success", "failed", "partial", "reverted"):
            raise ValueError(outcome)
        self.append(
            "operations",
            OperationLog(
                self.actor,
                node_id,
                action_kind,
                channel,
                intent,
                diff_summary,
                outcome,
                duration_ms,
                friction,
                self.snapshot() if snapshots is None else snapshots,
                argv=argv,
                exit_code=exit_code,
                stdin_hash=stdin_hash,
                phase_ms=phase_ms,
                caller_key=caller_key,
                caller_batch=caller_batch,
                caller_output=caller_output,
                caller_fallback=caller_fallback,
                caller_plan=caller_plan,
            ),
        )

    def run(self, argv, *, intent, node_id=None, action_kind="run_check", source=None):
        """Run one explicit argv. Only the caller chooses what gets executed."""
        result = self.execute(argv, source)
        return self.record_run(result, intent=intent, node_id=node_id, action_kind=action_kind, source=source)

    def execute(self, argv, source, *, env=None):
        """Run without touching the journal. Independent readers can overlap."""
        if not argv or not (self.state / "operations.jsonl").is_file():
            raise ValueError("Expected an initialized workspace and a command")
        started = monotonic()
        try:
            from .host_resources import reserve

            with reserve("lean") if Path(argv[0]).name in ("lake", "lean") else nullcontext():
                proc = subprocess.run(
                    argv,
                    cwd=self.root,
                    env=env,
                    text=True,
                    encoding="utf-8",
                    input=source,
                    errors="replace",
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
        except OSError as exc:
            proc = subprocess.CompletedProcess(argv, 127, str(exc))
        duration = round(1000 * (monotonic() - started))
        return proc, duration

    def record_run(
        self,
        result,
        *,
        intent,
        node_id,
        action_kind,
        source,
        caller_key=None,
        caller_batch=None,
        caller_fallback=None,
        caller_plan=None,
        snapshots=None,
    ):
        """Only the workspace writer records completed processes and snapshots."""
        proc, duration = result
        text = proc.stdout.strip()
        lines = text.splitlines()
        warning = next((line[:400] for line in lines if "warning:" in line.lower()), None)
        diagnostic = warning
        if proc.returncode:
            i = next((i for i, line in enumerate(lines) if "error" in line.lower()), 0)
            diagnostic = "\n".join(lines[i : i + 24])[:1600] or f"exit {proc.returncode}"
            if warning and warning not in diagnostic:
                diagnostic += "\n" + warning
        self.log(
            action_kind,
            intent,
            text[:1000] if not proc.returncode else f"exit {proc.returncode}",
            node_id=node_id,
            outcome="failed" if proc.returncode else "success",
            duration_ms=duration,
            friction=diagnostic,
            channel="cli",
            argv=list(proc.args),
            exit_code=proc.returncode,
            stdin_hash=self.blob(source.encode()) if source is not None else None,
            caller_key=caller_key,
            caller_batch=caller_batch,
            caller_fallback=caller_fallback,
            caller_plan=caller_plan,
            snapshots=snapshots,
            caller_output=caller_output(text)
            if (caller_key or caller_batch) and not proc.returncode
            else None,
        )
        return proc

    def records(self, name, start=0, stop=None, *, snapshots=True):
        """Use ordinary Python slice indices. Decode only the requested records."""
        with (self.state / (name + ".jsonl")).open("rb") as f:
            if stop is None and not start:
                lines = f
            elif stop is None and start is not None and start < 0:
                lines = deque(f, maxlen=min(-start, sys.maxsize))
            else:
                lines = f.readlines()[start:stop]
            rows = [json.loads(line) for line in lines]
        if name == "operations" and snapshots:
            manifests = {}
            for row in rows:
                if "snapshot" in row:
                    key = row.pop("snapshot")
                    if key not in manifests:
                        manifests[key] = json.loads(self.read_blob(key))
                    row["snapshots"] = manifests[key].copy()
                for k in ("duration_ms", "node_id", "friction"):
                    row.setdefault(k, None)
        return rows

    def operation(self, index):
        """Read one one-based log entry without loading unrelated manifests."""
        if index >= 1:
            rows = self.records("operations", index - 1, index)
            if rows:
                return rows[0]
        raise ValueError(f"Unknown operation: {index}")

    def replay(self, index, destination):
        """Reconstruct input files at a one-based operations.jsonl line without running them."""
        sources = {}
        for name, key in self.operation(index)["snapshots"].items():
            if not relative_path(name) or ".." in Path(name).parts or Path(key).name != key:
                raise ValueError("Invalid snapshot path")
            sources[name] = self.read_blob(key)
        destination = Path(destination)
        destination.mkdir(parents=True, exist_ok=False)
        (destination / ".tenon" / "snapshots").mkdir(parents=True)
        for name in ("operations.jsonl", "verifications.jsonl"):
            (destination / ".tenon" / name).touch()
        for name, data in sources.items():
            path = destination / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
