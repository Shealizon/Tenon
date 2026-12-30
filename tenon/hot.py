"""A single-file Lean editing session. Only verify can issue proof evidence."""

from .portable import kill_tree
import json
import os
import subprocess
import sys
from contextlib import suppress
from queue import Empty, Queue
from threading import Thread
from time import monotonic


# Whole edits arrive together, so there is no need to debounce keystrokes.
COMMAND = ["lake", "serve", "--", "-Dserver.reportDelayMs=0"]


def _receive(stream, inbox):
    """Drain notifications even while the client is editing."""
    try:
        while True:
            size = None
            while True:
                line = stream.readline()
                if not line:
                    raise EOFError("Lean LSP 已断开")
                if not line.strip():
                    break
                if line.lower().startswith(b"content-length:"):
                    size = int(line.split(b":", 1)[1])
            if size is None or size < 0:
                raise ValueError("Lean LSP 缺少有效的 Content-Length")
            inbox.put(json.loads(stream.read(size)))
    except (EOFError, ValueError, OSError) as exc:
        inbox.put(exc)


class Server:
    def __init__(self, path, timeout, *, cancel=None):
        self.uri = path.as_uri()
        self.timeout = timeout
        self.cancel = cancel
        self.inbox = Queue()
        self.version = 0
        self.proc = None
        self._guarded = False
        self._query_id = -1
        self.worker = False

    def send(self, **payload):
        data = json.dumps(dict(jsonrpc="2.0", **payload), ensure_ascii=False).encode()
        self.proc.stdin.write(b"Content-Length: %d\r\n\r\n" % len(data) + data)
        self.proc.stdin.flush()

    def request(self, rid, method, params, *, result=False):
        self.send(id=rid, method=method, params=params)
        deadline = monotonic() + self.timeout
        diagnostics = None
        while True:
            if self.cancel is not None and self.cancel.is_set():
                raise InterruptedError("Lean LSP 已取消")
            remaining = deadline - monotonic()
            if remaining <= 0:
                raise TimeoutError(f"Lean LSP {method} 超时")
            try:
                msg = self.inbox.get(timeout=remaining if self.cancel is None else min(remaining, 0.1))
            except Empty:
                continue
            if isinstance(msg, Exception):
                raise OSError(str(msg))
            if "method" in msg:
                if "id" in msg:
                    self.send(id=msg["id"], error=dict(code=-32601, message="Unsupported request"))
                elif msg["method"] == "textDocument/publishDiagnostics":
                    p = msg["params"]
                    if p["uri"] == self.uri and p.get("version") == self.version:
                        diagnostics = p["diagnostics"]
            elif msg.get("id") == rid:
                if "error" in msg:
                    raise OSError(str(msg["error"]))
                if "result" not in msg:
                    raise OSError(f"Lean LSP {method} 缺少响应结果")
                return msg["result"] if result else diagnostics

    def start(self, root, *, env=None, stderr=None):
        env = {k: v for k, v in (os.environ if env is None else env).items() if not k.startswith("TENON_")}
        # For a single draft we need diagnostics and plain goals only. Lean's
        # workspace server also loads every reference index in the search path.
        command = (["lake", "env", "lean", "--worker", "-Dserver.reportDelayMs=0", self.uri]
                   if self.worker else COMMAND)
        if sys.platform == "linux":
            helper = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_lean_guard.py")
            command = [sys.executable, "-I", "-B", "-S", helper, str(os.getpid()), *command]
            self._guarded = True
        self.proc = subprocess.Popen(
            command,
            cwd=root,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            env=env,
            stderr=stderr,
            start_new_session=True,
        )
        Thread(target=_receive, args=(self.proc.stdout, self.inbox), daemon=True).start()
        options = dict(processId=os.getpid(), rootUri=root.as_uri(), capabilities={})
        if self.worker:
            # FileWorker takes initialize and didOpen in sequence, without
            # replying to initialize or expecting the LSP initialized event.
            self.send(id=0, method="initialize", params=options)
        else:
            self.request(0, "initialize", options)
            self.send(method="initialized", params={})

    def check(self, text, *, build_mode="always"):
        self.version += 1
        doc = dict(uri=self.uri, version=self.version)
        if self.version == 1:
            self.send(
                method="textDocument/didOpen",
                params=dict(
                    textDocument=dict(doc, languageId="lean4", text=text), dependencyBuildMode=build_mode
                ),
            )
        else:
            self.send(
                method="textDocument/didChange",
                params=dict(textDocument=doc, contentChanges=[dict(text=text)]),
            )
        # Wait for the reporter and command snapshots. An empty publication for
        # the current version is meaningful; a missing one is not.
        diagnostics = self.request(self.version, "textDocument/waitForDiagnostics", doc)
        if not isinstance(diagnostics, list):
            raise OSError(f"未收到当前文档版本 {self.version} 的 Lean 诊断")
        return diagnostics

    def at(self, method, line, character):
        """Read the last checked document at a zero-based LSP position."""
        self._query_id -= 1
        params = dict(textDocument=dict(uri=self.uri), position=dict(line=line, character=character))
        return self.request(self._query_id, method, params, result=True)

    def close(self, *, force=False):
        if self.proc is None:
            return
        self.timeout = min(self.timeout, 2)
        try:
            if not force:
                with suppress(OSError, subprocess.TimeoutExpired):
                    if self.worker:
                        self.send(method="exit")
                    else:
                        self.request(-1, "shutdown", {})
                        self.send(method="exit", params={})
                    # Lake's forwarding process waits for EOF even after Lean has exited.
                    self.proc.stdin.close()
                    self.proc.wait(timeout=2)
                    return
            # Kill the forwarding Lake process and its Lean file workers together.
            with suppress(ProcessLookupError):
                if self._guarded:
                    # Let the private subreaper drain cross-session workers.
                    self.proc.terminate()
                else:
                    kill_tree(self.proc)
            self.proc.wait()
        finally:
            with suppress(OSError):
                self.proc.stdin.close()
            self.proc.stdout.close()
            self.proc = None


def _format(diagnostic):
    at = diagnostic["range"]["start"]
    level = {1: "error", 2: "warning", 3: "info", 4: "hint"}.get(diagnostic.get("severity"), "error")
    return f"{at['line'] + 1}:{at['character'] + 1}: {level}: {diagnostic['message']}"


def _inputs(store, rel):
    """Other local sources and Lake configuration can invalidate imports."""
    return {
        p: digest for p, digest in store.snapshot(False).items() if p != rel and not p.startswith(".tenon/")
    }


def _require_unchanged(store, rel, inputs):
    if inputs != _inputs(store, rel):
        raise OSError("其他 Lean 源码或工程配置已更改，请构建依赖后重开会话")


def run(store, args):
    """Read one edit per line. Disk and in-memory drafts share one document URI."""
    path = (store.root / args.file).resolve()
    if path.suffix != ".lean" or store.root not in path.parents or args.timeout < 1:
        raise ValueError("请指定工作区内的 .lean 文件及正整数超时秒数")
    store.load()
    rel = path.relative_to(store.root).as_posix()
    server = Server(path, args.timeout)
    if sys.stdin.isatty():
        print("回车检查磁盘文件，输入一行 JSON 对象提交草稿，q 结束。仅供编辑诊断。", flush=True)
    status = 0
    try:
        for line in sys.stdin:
            if line.strip() == "q":
                break
            edit = json.loads(line) if line.strip() else {}
            if not isinstance(edit, dict) or (
                edit and (set(edit) != {"text"} or not isinstance(edit["text"], str))
            ):
                raise ValueError('请输入空行或 {"text":"Lean 源码"}')
            text = edit["text"] if edit else path.read_text(encoding="utf-8")
            key = store.blob(text.encode()) if edit else None
            started = monotonic()
            opening = server.version == 0
            try:
                if opening:
                    server.start(store.root)
                    inputs = _inputs(store, rel)
                else:
                    _require_unchanged(store, rel, inputs)
                diagnostics = server.check(text)
                if not edit and path.read_text(encoding="utf-8") != text:
                    key = store.blob(text.encode())
                    raise OSError("诊断期间目标文件被修改，请重新检查当前版本")
                # An upstream edit can also land while Lean elaborates this version.
                _require_unchanged(store, rel, inputs)
                status = int(any(d.get("severity") in (1, None) for d in diagnostics))
                messages = [_format(d) for d in diagnostics]
            except OSError as exc:
                status, messages = 2, [str(exc)]
            ms = round(1000 * (monotonic() - started))
            summary = f"{rel} v{server.version} · LSP {'首次' if opening else '更新'} · {ms} ms"
            report = "\n".join(messages)
            store.log(
                "lsp_open" if opening else "lsp_change",
                args.intent or rel,
                (summary + "\n" + report).strip()[:1000],
                node_id=args.node,
                channel="lsp",
                duration_ms=ms,
                outcome="failed" if status else "success",
                friction=report[:1600] if status else None,
                stdin_hash=key,
                argv=COMMAND,
            )
            if sys.stdin.isatty():
                print(*messages, summary, ["无错误", "有错误", "诊断失败"][status], sep="\n", flush=True)
            else:
                print(
                    json.dumps(
                        dict(version=server.version, duration_ms=ms, status=status, messages=messages),
                        ensure_ascii=False,
                    ),
                    flush=True,
                )
            if status == 2:
                break
    except KeyboardInterrupt:
        return 130
    finally:
        server.close()
    return status
