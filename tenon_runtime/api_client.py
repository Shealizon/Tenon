"""One Chat Completions request per Tenon turn. Only the host executes actions."""

import hashlib
from http.client import HTTPConnection, HTTPSConnection, HTTPException, HTTPResponse
import json
import os
from pathlib import Path
import queue
import re
import socket
import stat
import threading
import time
from urllib.parse import urlsplit
import uuid

from tenon.portable import open_local, private, write_private

from . import connections, credentials, flash
from .codex import (
    CodexCancelled,
    CodexError,
    CodexTimeout,
    CredentialError,
    _INSTRUCTIONS,
    _SEARCH_INSTRUCTIONS,
    _category,
    _matches,
    _message_prefix,
    _mismatch,
)
from .state import RunError
from . import draft_intent
from .tools import TOOLS


_LIMIT = 8 * 1024 * 1024
# Streaming providers repeat a JSON envelope for every delta. Count actual
# content separately and keep both individual packets and total wire data bounded.
_STREAM_LIMIT = 8 * _LIMIT
_THREAD = re.compile(r"api_[a-f0-9]{32}")


def _encode(data):
    return json.dumps(data, ensure_ascii=False, allow_nan=False, separators=(",", ":"))


def _unique(pairs):
    value = dict(pairs)
    if len(value) != len(pairs):
        raise ValueError("duplicate field")
    return value


def _check(cancel, deadline):
    if cancel is not None and cancel.is_set():
        raise CodexCancelled("API 请求已取消")
    if time.monotonic() >= deadline:
        raise CodexTimeout("API 请求超时")


def _exchange(config, key, path, payload, timeout, cancel=None):
    """Direct HTTP(S), no proxies, redirects, implicit retries or error-body logging."""
    url = urlsplit(connections.validate_url(config["base_url"]))
    deadline = time.monotonic() + timeout
    _check(cancel, deadline)
    handle = key if isinstance(key, credentials.Handle) else None
    if handle:
        key = ""
    if not path.startswith("/") or path.startswith("//") or "\r" in key or "\n" in key:
        raise CodexError("无效的 API 请求", "invalid_request")
    body = _encode(payload).encode() if payload is not None else None
    headers = {"Content-Type": "application/json"}
    if config.get("provider") == "opencode-go" and path == "/chat/completions":
        # Go routes a conversation by session. A standalone probe has no history.
        headers["x-opencode-session"] = config.get("_go_session") or uuid.uuid4().hex
    if key:
        headers["Authorization"] = "Bearer " + key
    cls = HTTPSConnection if url.scheme == "https" else HTTPConnection
    conn = cls(url.hostname, url.port, timeout=timeout)
    target = url.path.rstrip("/") + path
    incoming = queue.Queue(maxsize=32)
    closing = threading.Event()
    connected = []

    def send(data):
        while not closing.is_set():
            try:
                incoming.put(data, timeout=0.1)
                break
            except queue.Full:
                continue

    def receive():
        try:
            if handle:
                channel = handle.connect(path, timeout, headers.get("x-opencode-session"))
                connected.append(channel)
                if body:
                    channel.sendall(body)
                channel.shutdown(socket.SHUT_WR)
                response = HTTPResponse(channel)
                response.begin()
            else:
                conn.connect()
                connected.append(conn.sock)
                if closing.is_set() or time.monotonic() >= deadline:
                    return
                conn.request("POST" if payload is not None else "GET", target, body=body, headers=headers)
                response = conn.getresponse()
            with response:
                if not 200 <= response.status < 300:
                    status = response.status
                    category = {402: "usage_limit", 404: "model_unavailable", 408: "timeout"}.get(
                        status, _category({"code": status})
                    )
                    problem = CodexError(f"API 请求失败，HTTP {status}", category)
                    problem.rejected = status in {400, 401, 402, 403, 404, 413, 422, 429}
                    send(problem)
                    return
                if response.headers.get_content_type() == "text/event-stream":
                    left = _STREAM_LIMIT
                    while not closing.is_set():
                        line = response.readline(min(left, _LIMIT) + 1)
                        left -= len(line)
                        if left < 0 or len(line) > _LIMIT:
                            send(_format_error("json/truncated", "$", {}))
                            return
                        if not line:
                            break
                        if line.startswith(b"data:"):
                            value = line[5:].strip()
                            if value == b"[DONE]":
                                send(None)
                                return
                            send((value, True))
                    send(CodexError("API 响应流中断", "transport"))
                    return
                data = response.read(_LIMIT + 1)
                if len(data) > _LIMIT:
                    send(CodexError("API 输出过大", "invalid_output"))
                    return
                if response.length:
                    send(CodexError("API 响应中断", "transport"))
                    return
                send((data, False))
                send(None)
        except CredentialError as exc:
            send(exc)
        except (TimeoutError, socket.timeout):
            send(CodexTimeout("API 请求超时"))
        except (OSError, HTTPException, ValueError, TypeError, UnicodeError):
            send(CodexError("无法连接 API", "api_connection"))
        finally:
            if handle and connected:
                connected[0].close()
            conn.close()

    # Poll on the caller's thread so cancellation also works before the first byte.
    worker = threading.Thread(target=receive, name="tenon-api", daemon=True)
    worker.start()
    try:
        while True:
            _check(cancel, deadline)
            try:
                item = incoming.get(timeout=0.08)
            except queue.Empty:
                continue
            _check(cancel, deadline)
            if item is None:
                return
            if isinstance(item, CodexError):
                raise item
            raw, stream = item
            try:
                packet = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique)
                if isinstance(key, str) and len(key) >= 8 and key in _encode(packet):
                    raise CodexError("API 响应包含凭据", "invalid_output")
            except (ValueError, RecursionError):
                raise CodexError("API 响应格式错误", "invalid_output") from None
            if not isinstance(packet, dict) or packet.get("error"):
                raise CodexError("API 返回错误", "api_error")
            yield packet, stream
    finally:
        closing.set()
        if connected and worker.is_alive():
            try:
                connected[0].shutdown(socket.SHUT_RDWR)
            except OSError:
                pass
        worker.join(timeout=0.1)


def get_json(config, key, path="/models", *, timeout=10):
    packets = list(_exchange(config, key, path, None, timeout))
    if len(packets) != 1 or packets[0][1]:
        raise CodexError("API 响应格式错误", "invalid_output")
    return packets[0][0]


def _request(config, schema, effort, search):
    body = dict(model=config["model"], stream=bool(config.get("stream", True)) and not search)
    if body["stream"]:
        body["stream_options"] = {"include_usage": True}
    if config.get("max_tokens"):
        body["max_tokens"] = config["max_tokens"]
    deepseek = config.get("provider") == "deepseek"
    if deepseek and effort and effort != "auto":
        off = effort in ("off", "none", "disabled")
        body["thinking"] = {"type": "disabled" if off else "enabled"}
        if not off:
            body["reasoning_effort"] = effort
    elif effort and effort != "auto":
        body["reasoning_effort"] = effort
    instructions = _SEARCH_INSTRUCTIONS if search else _INSTRUCTIONS
    if search:
        # DeepSeek's hosted web tool requires plain output; locally check the same schema.
        if not supports_search(config):
            raise CodexError("当前模型不支持联网搜索", "search_unavailable")
        body["tools"] = [{"type": "deepseek_web_search"}]
    elif config.get("format") == "schema":
        body["response_format"] = dict(
            type="json_schema", json_schema=dict(name="tenon", strict=True, schema=schema)
        )
    elif config.get("format") != "text":
        body["response_format"] = {"type": "json_object"}
    if body.get("response_format", {}).get("type") != "json_schema":
        brief = flash.instructions(schema) if not search and flash.enabled(config) else None
        instructions += brief or (
            "\nOutput exactly one JSON object, no markdown. JSON schema:\n" + _encode(schema)
        )
    body["messages"] = [{"role": "system", "content": instructions}]
    return body


def _example(shape):
    """Show a field's shape without copying model values or proposing a decision."""
    choices = shape.get("anyOf", ())
    if choices:
        if {"type": "null"} in choices:
            return None
        # Prefer a scalar or a read-only form. Never invent a write, approval or subject ID.
        for choice in choices:
            if choice.get("type") == "string":
                return ""
            if choice.get("properties", {}).get("kind", {}).get("enum") == ["lean.types"]:
                return _example(choice)
        raise ValueError()
    if "enum" in shape:
        if shape["enum"] == ["lean.types"]:
            return "lean.types"
        raise ValueError()
    if shape.get("type") == "object":
        return {
            k: "简述当前步骤" if k == "message" else _example(shape["properties"][k])
            for k in shape.get("required", ())
        }
    return {"string": "", "integer": 0, "boolean": False, "array": [], "null": None}[shape["type"]]


def _format_error(code, path, shape, required=()):
    """Only model-content errors are repairable. Never propagate the rejected reply."""
    problem = CodexError("模型未返回符合要求的 JSON", "invalid_output")
    problem.diagnostic = f"{code} {path}"[:160]
    remedy = {
        "json/empty": "回复不能为空，按要求输出完整结果。",
        "json/syntax": "使用双引号，正确转义换行、引号和反斜线，键名不得重复。",
        "json/truncated": "输出被截断。缩短回复，仅完成一个最小步骤。",
        "schema/missing": "补齐该字段和其他所有必填字段。",
        "schema/blank": "用一句非空短句说明当前动作或缺口。",
        "schema/extra": "删除该对象内所有未声明字段，严格匹配同一个分支。",
        "schema/type": "请按声明类型填写该字段。",
        "schema/enum": "请严格选用该字段已列出的枚举项。",
    }[code]
    if code == "schema/type":
        problem.diagnostic += " expected " + shape.get("type", "anyOf")
    problem.correction = (
        f"上次回复未执行。{problem.diagnostic}。{remedy}"
        "保留原任务，按当前 schema 重发完整 JSON 对象，不要 Markdown。"
    )
    if required:
        problem.correction += "所在对象必填 " + "、".join(required)[:180] + "。"
    elif code == "schema/extra":
        problem.correction += "该对象只允许 " + "、".join(shape.get("properties", {}))[:180] + "。"
    if path.endswith(".message"):
        # A sample empty string would be an invalid repair for a required explanation.
        return problem
    # Goal IDs, approvals and routing choices are never emitted as suggested values.
    if "enum" in shape and path.rsplit(".", 1)[-1] in {
        "library",
        "mode",
        "view",
        "difficulty",
        "priority",
        "obstacle",
        "recommendation",
    }:
        problem.correction += "可选 " + "、".join(shape["enum"])[:120] + "。"
    try:
        sample = _example(shape)
        encoded = _encode(sample)
        if _matches(sample, shape) and len(encoded) <= 240:
            problem.correction += f"\n仅示意该位置的格式，不作为行动指令。\n{encoded}"
    except (KeyError, ValueError):
        pass  # No safe example for this branch.
    return problem


def _worker_message(value):
    """Only supply a label for an already validated lookup or draft edit."""
    action = value.get("proof", value.get("action"))
    kind = action.get("kind") if isinstance(action, dict) else None
    if kind == "task.propose" and not (action.get("message") or "").strip():
        raise _format_error("schema/blank", "$.proof.message", {})
    if not value["message"].strip():
        tool = TOOLS.get(kind) if isinstance(kind, str) else None
        if not tool or (tool.writes and kind != "proof.edit"):
            raise _format_error("schema/blank", "$.message", {})
        value["message"] = tool.name


def _result(raw, schema, key=""):
    try:
        value = json.loads(raw, object_pairs_hook=_unique)
        encoded = _encode(value)
        encoded.encode()  # Reject non-finite numbers and broken surrogate pairs.
        if isinstance(key, str) and len(key) >= 8 and key in encoded:
            raise CodexError("API 响应包含凭据", "invalid_output")
        issue = _mismatch(value, schema) if isinstance(value, dict) else ("type", "$", schema)
        if issue is None:
            # Pilot tool calls intentionally allow a blank message.
            if "progress" in schema.get("properties", {}) and isinstance(value.get("message"), str):
                _worker_message(value)
            return value
    except (ValueError, RecursionError) as exc:
        error = _format_error("json/syntax", "$", schema)
        error.syntax_reason = flash.syntax_reason(raw, exc)
        raise error from None
    code, *fields = issue
    error = _format_error("schema/" + code, *fields)
    if code == "enum" and fields[0] == "$.proof.kind":
        # A read limit can narrow the menu since the last valid reply.
        choices = schema["properties"]["proof"].get("anyOf", ())
        names = dict.fromkeys(
            name for v in choices for name in v.get("properties", {}).get("kind", {}).get("enum", ())
        )
        if names:
            error.correction += "当前 proof.kind 只允许 " + "、".join(names)[:180] + "。"
    raise error


def _sources(message, callback):
    # Never treat assistant text, guessed links or failed fetches as search evidence.
    steps = message.get("server_tool_calls")
    for step in steps if isinstance(steps, list) else []:
        calls = step.get("calls") if isinstance(step, dict) else None
        for call in calls if isinstance(calls, list) else []:
            if (
                not isinstance(call, dict)
                or call.get("type") != "deepseek_web_search"
                or call.get("status") != "completed"
                or call.get("error")
            ):
                continue
            sources = call.get("sources")
            hits = (sources if isinstance(sources, list) else []) + [call.get("page")]
            callback(
                {
                    "results": [
                        dict(url=item.get("url"), title=item.get("title"))
                        for item in hits
                        if isinstance(item, dict) and isinstance(item.get("url"), str)
                    ]
                }
            )


def _complete(config, key, body, schema, timeout, cancel=None, usage=None, preview=None, search=None):
    text, finished, metered, next_preview = "", None, False, 0
    size = 0
    for packet, stream in _exchange(config, key, "/chat/completions", body, timeout, cancel):
        if usage and not metered and isinstance(packet.get("usage"), dict):
            metered = usage(packet["usage"])
        choices = packet.get("choices")
        if choices == [] and packet.get("usage"):
            continue
        if (
            not isinstance(choices, list)
            or len(choices) != 1
            or not isinstance(choices[0], dict)
            or finished is not None
        ):
            raise CodexError("API 响应不完整", "invalid_output")
        choice = choices[0]
        part = choice.get("delta" if stream else "message") or {}
        if (
            not isinstance(part, dict)
            or not isinstance(part.get("content") or "", str)
            or part.get("tool_calls")
            or part.get("function_call")
            or part.get("refusal")
            or (not search and (part.get("server_tool_calls") or choice.get("server_tool_event")))
        ):
            raise CodexError("模型返回未授权的动作或未完成回复", "invalid_output")
        if search:
            _sources(part, search)
        delta = part.get("content") or ""
        if not delta:
            finished = choice.get("finish_reason")
            continue
        try:
            size += len(delta.encode("utf-8"))
        except UnicodeError:
            raise _format_error("json/syntax", "$", schema) from None
        if size > _LIMIT:
            raise _format_error("json/truncated", "$", schema)
        start = max(0, len(text) - len(key)) if isinstance(key, str) else 0
        text += delta
        if isinstance(key, str) and len(key) >= 8 and key in text[start:]:
            raise CodexError("API 响应包含凭据", "invalid_output")
        finished = choice.get("finish_reason")
        if preview and len(text) <= 131072 and (finished or time.monotonic() >= next_preview):
            next_preview = time.monotonic() + 0.06
            visible = _message_prefix(text)
            if visible:
                preview(visible)
    if finished is None:
        raise CodexError("模型输出中断", "transport")
    if finished == "length":
        error = _format_error("json/truncated", "$", schema)
        error.finish_reason = "length"
        raise error
    if finished != "stop":
        kind = "server_busy" if finished == "insufficient_system_resource" else "invalid_output"
        error = CodexError("模型输出截断或未完成", kind)
        error.finish_reason = finished
        raise error
    try:
        if not text.strip():
            raise _format_error("json/empty", "$", schema)
        return _result(text, schema, key)
    except CodexError as exc:
        exc.finish_reason = "stop"
        raise


def probe(home, config, key):
    """One explicitly requested minimal, non-streaming JSON round trip."""
    schema = {
        "type": "object",
        "properties": {"ok": {"type": "boolean"}},
        "required": ["ok"],
        "additionalProperties": False,
    }
    body = _request(
        dict(config, stream=False), schema, "off" if config.get("provider") == "deepseek" else None, False
    )
    body["max_tokens"] = min(body.get("max_tokens", 64), 64)
    body["messages"].append(dict(role="user", content='Return exactly {"ok":true}.'))
    result = _complete(config, key, body, schema, 20)
    if result["ok"] is not True:
        raise CodexError("模型能力测试未通过", "invalid_output")
    return result


def supports_search(config):
    return config.get("provider") == "deepseek" and config.get("model") == "deepseek-flash"


def supports_images(config):
    return config.get("images") is True


def _count(value):
    return type(value) is int and 0 <= value < 2**63


def _meter(previous, usage):
    """One billable response. Cache hits and reasoning are subsets, never additions."""
    inp, out = usage.get("prompt_tokens"), usage.get("completion_tokens")
    delta = usage.get("total_tokens")
    if delta is None and _count(inp) and _count(out):
        delta = inp + out
    if not _count(delta) or not _count(previous["total"] + delta):
        return None
    now, last = {"total": previous["total"] + delta}, {"last": delta}
    if _count(inp) and _count(out) and inp + out == delta:
        last.update(input_last=inp, output_last=out)
        if "input_tokens" in previous:
            now.update(
                input_tokens=previous["input_tokens"] + inp, output_tokens=previous["output_tokens"] + out
            )
        p, c = usage.get("prompt_tokens_details"), usage.get("completion_tokens_details")
        cached = usage.get("prompt_cache_hit_tokens", p.get("cached_tokens") if isinstance(p, dict) else None)
        if _count(cached) and cached <= inp:
            last.update(cached_last=cached)
            if "cached_input_tokens" in previous:
                now.update(cached_input_tokens=previous["cached_input_tokens"] + cached)
        reasoning = c.get("reasoning_tokens") if isinstance(c, dict) else None
        if _count(reasoning) and reasoning <= out:
            last.update(reasoning_last=reasoning)
    return now, last


def _scope(cwd, config):
    return hashlib.sha256(
        _encode([str(cwd), config["id"], config["provider"], config["base_url"], config["model"]]).encode()
    ).hexdigest()


def _read(cwd, scope, thread):
    try:
        if not isinstance(thread, str) or not _THREAD.fullmatch(thread):
            raise ValueError()
        fd = open_local(cwd / (thread + ".json"), os.O_RDONLY)
        with os.fdopen(fd, "rb") as file:
            info = os.fstat(file.fileno())
            if (
                not stat.S_ISREG(info.st_mode)
                or info.st_nlink != 1
                or not private(fd, info)
                or info.st_size > _LIMIT
            ):
                raise ValueError()
            state = json.loads(file.read(_LIMIT + 1), object_pairs_hook=_unique)
        history, tokens = state["history"], state["tokens"]
        if (
            state["scope"] != scope
            or not isinstance(history, list)
            or len(history) > 24
            or not all(
                isinstance(pair, list) and len(pair) == 2 and all(isinstance(part, str) for part in pair)
                for pair in history
            )
            or not isinstance(tokens, dict)
            or not all(map(_count, tokens.values()))
            or set(tokens)
            not in (
                {"total"},
                {"total", "input_tokens", "output_tokens"},
                {"total", "input_tokens", "output_tokens", "cached_input_tokens"},
            )
            or (
                "input_tokens" in tokens
                and (
                    tokens["input_tokens"] + tokens["output_tokens"] != tokens["total"]
                    or tokens.get("cached_input_tokens", 0) > tokens["input_tokens"]
                )
            )
        ):
            raise ValueError()
        return state
    except (KeyError, TypeError, ValueError, OSError, RecursionError):
        raise CodexError("API 会话不可恢复", "thread_missing") from None


def owns_thread(cwd, home, model, thread_id, expected_total=None):
    try:
        folder = Path(cwd)
        if not isinstance(thread_id, str) or not _THREAD.fullmatch(thread_id) or folder.is_symlink():
            return False
        folder = folder.resolve(strict=True)
        saved = _read(folder, _scope(folder, connections.resolve(home, model)), thread_id)
        return expected_total is None or saved["tokens"]["total"] == expected_total
    except (OSError, RunError, CodexError):
        return False


def _store(cwd, thread, state):
    # Atomic replacement, 0600, no reuse of a caller-supplied descriptor or path.
    try:
        write_private(cwd / (thread + ".json"), _encode(state).encode())
    except OSError:
        raise CodexError("API 会话写入失败", "client_unavailable") from None


def _trim(history, budget):
    """Bound local context by full user/assistant pairs. Preserve the task opener when possible."""
    old = len(history)
    while len(history) > 24 or sum(len(a) + len(b) for a, b in history) > budget:
        del history[1 if len(history) > 2 else 0]
    return old != len(history)


def _review_context(schema, snapshot, history, changed, room):
    """Keep the actual proposal exchange or expire it before a context reset.

    A speculative flash snapshot can be discarded. Do not call it for an
    outstanding review while the last complete request and response still fit.
    """
    narrowed = draft_intent.without_offer(schema)
    if not narrowed:
        return False, None
    if not changed and history and sum(map(len, history[-1])) <= room:
        return True, None
    if not snapshot:
        raise CodexError("确认上下文已失效，请重新读取任务", "invalid_request")
    text, shape = snapshot()
    if shape != narrowed:
        raise CodexError("任务接口已更改，请重新读取任务", "invalid_request")
    return False, (text, shape)


class ApiClient:
    """One request per turn, no native action execution or automatic provider fallback."""

    executable = None

    def __init__(self, cwd, *, home, model, timeout=300, on_event=None, on_search=None, **kwargs):
        if os.environ.get("TENON_PRACTICE") == "1":
            raise CodexError("Model calls are disabled in practice mode", "client_unavailable")
        if Path(cwd).is_symlink():
            raise CodexError("API 会话目录不可用", "client_unavailable")
        self.cwd = Path(cwd).resolve(strict=True)
        self.home, self.model, self.timeout = home, model, timeout
        self.on_event, self.on_search = on_event, on_search

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self):
        pass  # Connections are scoped to an individual exchange.

    def turn(
        self,
        prompt: str,
        schema: dict,
        *,
        thread_id=None,
        cancel=None,
        steer=None,
        effort=None,
        on_message=None,
        images=(),
        focus=None,
        snapshot=None,
        basic=False,
        delivery=False,
        isolated=False,
    ):
        if isolated and thread_id is not None:
            raise CodexError("独立请求不能恢复已有会话", "invalid_request")
        _check(cancel, time.monotonic() + self.timeout)
        search = self.on_search is not None
        if search and (thread_id is not None or steer or images):
            raise CodexError("搜索只接受独立问题", "invalid_request")
        try:
            config = connections.resolve(self.home, self.model)
        except RunError:
            raise CodexError("模型连接不可用", "model_unavailable") from None
        def request(shape):
            body = _request(config, shape, effort, search)
            if focus and basic and flash.enabled(config):
                body["messages"][0]["content"] += (
                    "\n环境为基础 Lean，未安装 Mathlib。使用 Nat、Int 等原生类型名，不能用 ℕ、ℤ 或依赖 Mathlib 的策略。"
                )
            return body

        body = request(schema)
        if images and not supports_images(config):
            raise CodexError("模型不支持图片", "images_unavailable")
        if len(images) > 4 or any(
            not isinstance(u, str)
            or len(u) > _LIMIT
            or not re.fullmatch(r"data:image/png;base64,[a-zA-Z0-9+/]+=*", u)
            for u in images
        ):
            raise CodexError("无效的图片", "invalid_request")
        thread = thread_id if thread_id is not None else "api_" + uuid.uuid4().hex
        scope = _scope(self.cwd, config)
        if thread_id is None:
            state = dict(
                scope=scope,
                history=[],
                tokens=dict(total=0, input_tokens=0, output_tokens=0, cached_input_tokens=0),
            )
        else:
            state = _read(self.cwd, scope, thread)
        if config.get("provider") == "opencode-go":
            config = dict(config, _go_session=thread)

        def persist():
            if not search and not isolated:
                _store(self.cwd, thread, state)

        turn_id = None

        def emit(kind, **data):
            if self.on_event:
                if turn_id:
                    data.update(turn_id=turn_id)
                self.on_event(kind, dict(thread_id=thread, **data))

        def meter(usage):
            record = _meter(state["tokens"], usage)
            if not record:
                return False
            state["tokens"], last = record
            emit("token_usage", model=self.model, **state["tokens"], **last)
            persist()
            return True

        # Metering can persist state even on a failed RPC. Don't commit a
        # shorter history until the replacement snapshot has a valid reply.
        history = list(state["history"]) if focus else state["history"]
        compact = None
        limit = min(196608, config.get("context_window", 262144) - config.get("max_tokens", 0))
        room = limit - len(_encode(body))
        # HTTP cannot accept a mid-flight steer. Leave later arrivals queued for the next turn.
        addition = steer() if steer else None
        reviewing, reset_review = _review_context(
            schema, snapshot, history, bool(focus and focus != state.get("focus")),
            room - len(prompt) - len(addition or "") - 128,  # Same reminder allowance as below.
        )
        if reset_review:
            prompt, schema = reset_review
            body = request(schema)
            room = limit - len(_encode(body))
        if not reviewing and focus and snapshot and thread_id is not None and flash.enabled(config) and not search:
            changed = focus != state.get("focus")
            incoming = len(prompt) + len(addition or "") + 128  # include the JSON reminder
            tail = flash.window(history, changed, incoming)
            size = incoming + sum(len(q) + len(a) for q, a in history)
            forced = changed or not history or size > room
            if forced:
                # A single very large tool reply can exhaust even a young
                # thread. Never send a continuation without its task anchor.
                tail = []
            if tail is not None:
                fresh, shape = snapshot()
                if schema != shape:
                    raise CodexError("任务接口已更改，请重新读取任务", "invalid_request")
                # A long error or proof can make a fresh snapshot larger
                # than the conversation it would replace. Keep that prefix
                # intact until refreshing saves space or a reset is required.
                if forced or len(history) >= 10 or len(fresh) + sum(len(q) + len(a) for q, a in tail) < size:
                    compact = dict(
                        refreshed=True,
                        changed=changed,
                        dropped=len(history) - len(tail),
                        removed_chars=sum(len(q) + len(a) for q, a in history[: len(history) - len(tail)]),
                        snapshot_chars=len(fresh),
                    )
                    history, prompt = tail, fresh
        if addition:
            prompt += "\n" + addition
        if history and body.get("response_format", {}).get("type") == "json_object":
            fields = schema.get("properties", {})
            if "progress" in fields and ("action" in fields or "proof" in fields):
                field = "action" if "action" in fields else "proof"
                compact_reply = flash.enabled(config)
                if (
                    compact_reply
                    and field == "action"
                    and any(
                        v.get("properties", {}).get("kind", {}).get("enum") == ["route"]
                        for v in fields[field].get("anyOf", ())
                    )
                ):
                    reminder = (
                        '本轮只写一条 JSON 记录，形如 {"message":"…","progress":null,"action":{"kind":"…"}}。'
                        "action 只选一个签名，补齐该签名同层的所有参数。"
                    )
                else:
                    order = f"message、progress、{field}" if compact_reply else f"message、{field}、progress"
                    reminder = (
                        f"仅返回含 {order} 的 JSON。progress 通常填 null。"
                        f"调用工具时在 {field} 对象中平铺 kind 和参数，严格匹配一个分支。"
                    )
                prompt = reminder + "\n" + prompt
        budget = max(0, room - len(prompt))
        trimmed = _trim(history, budget)
        if reviewing and not history:
            raise CodexError("缺少上一回合整稿提案，禁止确认", "invalid_request")
        template = hashlib.sha256(_encode(body).encode()).hexdigest()[:16]
        messages = body["messages"]
        # Delivery is a self-contained, read-only report with a different
        # schema from intake. Keep both in the ledger, isolate the wire prompt.
        if delivery and flash.enabled(config):
            prompt = '交付只返回 {"message":"…"} 这一种 JSON 对象。\n' + prompt
        for user, reply in () if delivery else history:
            messages.extend([dict(role="user", content=user), dict(role="assistant", content=reply)])
        content = prompt
        if images:
            content = [dict(type="text", text=prompt)] + [
                dict(type="image_url", image_url={"url": url}) for url in images
            ]
        messages.append(dict(role="user", content=content))
        try:
            key = connections.secret(self.home, config)
        except RunError as exc:
            if self.on_event:
                self.on_event(
                    "request_rejected", dict(thread_id=thread, category="authentication", local=True)
                )
            raise CredentialError(str(exc)) from None
        if isinstance(key, str) and len(key) >= 8 and key in _encode(messages):
            raise CodexError("请移除消息中的凭据", "invalid_request")
        if thread_id is None:
            persist()
        emit(
            "thread_started" if thread_id is None else "thread_resumed",
            **({"ephemeral": True} if isolated else {}),
        )
        turn_id = uuid.uuid4().hex
        emit("turn_started", template=template)
        if trimmed:
            emit("context_compacted", local=True)
        try:
            value = _complete(
                config,
                key,
                body,
                schema,
                self.timeout,
                cancel,
                meter,
                None if search else on_message,
                self.on_search,
            )
            if not search:
                history.append([prompt, _encode(value)])
                if focus:
                    state.update(history=history, focus=focus)
                if compact:
                    emit("context_compacted", local=True, **compact)
                if _trim(history, limit):
                    # A large answer can evict the task opener while leaving
                    # a short tool exchange. Rebuild before the next delta.
                    if focus:
                        state.pop("focus", None)
                    if not trimmed:
                        emit("context_compacted", local=True)
                persist()
            if addition:
                emit("turn_steered")
            emit("turn_completed")
            return thread, value
        except CodexError as exc:
            if isinstance(exc, CredentialError):
                emit("request_rejected", category="authentication", local=True)
            elif getattr(exc, "rejected", False):
                emit("request_rejected")
            detail = {"diagnostic": exc.diagnostic} if hasattr(exc, "diagnostic") else {}
            if flash.enabled(config) and hasattr(exc, "syntax_reason"):
                detail["syntax_reason"] = exc.syntax_reason
                if exc.syntax_reason == "extra":
                    exc.correction = (
                        "上次回复包含多个对象或尾随内容，均未执行。只返回当前一步的一个 JSON 对象，"
                        "写完最外层右花括号立即停止。"
                    )
            emit("turn_interrupted" if isinstance(exc, CodexCancelled) else "turn_failed", **detail)
            raise
