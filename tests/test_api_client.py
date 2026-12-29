"""Chat Completions protocol checks. No account, model, Lean run or external network."""

from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import patch

from tenon_runtime import api_client as api
from tenon_runtime.codex import CodexCancelled, CodexError, CodexTimeout
from tenon_runtime.pilot_web import Evidence
from tenon_runtime.protocol import PROGRESS, action, array, enum, obj


KEY = "unit-test-secret"
MODEL = "api:0123456789abcdef:demo"
SCHEMA = dict(
    type="object",
    properties={"message": {"type": "string"}},
    required=["message"],
    additionalProperties=False,
)
COUNTS = dict(
    prompt_tokens=40,
    completion_tokens=10,
    total_tokens=50,
    prompt_cache_hit_tokens=12,
    completion_tokens_details=dict(reasoning_tokens=5),
)


def answer(content='{"message":"done"}', reason="stop", usage=COUNTS, **more):
    choice = dict(message=dict(content=content, **more), finish_reason=reason)
    return json.dumps(dict(choices=[choice], usage=usage)).encode()


def sse(reason="stop", done=True):
    def frame(data):
        return b"data: " + json.dumps(data).encode() + b"\n\n"

    first = frame(dict(choices=[dict(delta=dict(content='{"message":"he', reasoning_content="private"))]))
    last = frame(dict(choices=[dict(delta=dict(content='llo"}'), finish_reason=reason)]))
    meter = frame(dict(choices=[], usage=COUNTS))
    return first + last + meter + (b"data: [DONE]\n\n" if done else b"")


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        case = self.server.case
        case.sessions.append(self.headers.get("x-opencode-session"))
        body = self.rfile.read(int(self.headers.get("Content-Length", 0)))
        case.calls.append((self.path, self.headers.get("Authorization"), json.loads(body) if body else None))
        if case.wait:
            case.started.set()
            case.release.wait(2)
        self.send_response(case.status)
        if case.status == 302:
            self.send_header("Location", "/not-allowed")
        self.send_header(
            "Content-Type", "text/event-stream" if case.reply.startswith(b"data:") else "application/json"
        )
        self.end_headers()
        try:
            self.wfile.write(case.reply)
        except OSError:
            pass

    do_GET = do_POST


class ApiClientTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.http = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=cls.http.serve_forever, kwargs=dict(poll_interval=0.05), daemon=True).start()
        cls.addClassCleanup(cls.http.server_close)
        cls.addClassCleanup(cls.http.shutdown)

    def setUp(self):
        self.http.case = self
        self.status, self.reply, self.calls, self.events = 200, answer(), [], []
        self.sessions = []
        self.wait, self.started, self.release = False, threading.Event(), threading.Event()
        self.addCleanup(self.release.set)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        self.config = dict(
            id="0123456789abcdef",
            model="demo",
            provider="openai",
            images=False,
            base_url=f"http://127.0.0.1:{self.http.server_port}/v1",
        )
        for name, value in (("resolve", self.config), ("secret", KEY)):
            p = patch.object(api.connections, name, return_value=value)
            p.start()
            self.addCleanup(p.stop)

    def client(self, **kwargs):
        return api.ApiClient(
            self.cwd,
            home=self.cwd,
            model=MODEL,
            on_event=lambda kind, data: self.events.append((kind, data)),
            **kwargs,
        )

    def test_reporter_does_not_read_or_persist_a_session(self):
        client = self.client()
        with patch.object(api, "_store", side_effect=AssertionError):
            thread, _ = client.turn("delivery", SCHEMA, isolated=True)
            with self.assertRaises(CodexError):
                client.turn("again", SCHEMA, isolated=True, thread_id=thread)
        self.assertEqual(len(self.calls), 1)
        self.assertTrue(next(d for k, d in self.events if k == "thread_started")["ephemeral"])
        self.assertTrue(any(k == "token_usage" for k, _ in self.events))

    def test_go_session_is_scoped_to_one_conversation(self):
        client = self.client()
        client.turn("normal", SCHEMA)
        self.config.update(provider="opencode-go")
        thread, _ = client.turn("first", SCHEMA)
        client.turn("follow-up", SCHEMA, thread_id=thread)
        other, _ = client.turn("new", SCHEMA)
        self.assertNotEqual(thread, other)
        self.assertEqual(self.sessions, [None, thread, thread, other])
        self.assertNotIn("_go_session", self.config)
        self.reply = answer('{"ok":true}')
        api.probe(self.cwd, self.config, KEY)
        self.assertRegex(self.sessions[-1], r"^[a-f0-9]{32}$")

    def test_flash_compact_tool_menu_keeps_full_validation(self):
        schema = obj(
            message=str,
            proof={
                "anyOf": [
                    {"type": "string"},
                    action("lean.types", names=array({"type": "string"})),
                    action("proof.edit", proof=str, check={"type": "boolean"}),
                ]
            },
            progress=PROGRESS,
        )
        self.config.update(provider="deepseek", model="deepseek-flash", format="json")
        full = json.dumps(schema, separators=(",", ":"))
        menu = api._request(self.config, schema, None, False)["messages"][0]["content"]
        self.assertIn('{kind:"proof.edit",proof:string,check:boolean}', menu)
        self.assertNotIn('"additionalProperties"', menu)
        for provider in ("opencode-go", "openai"):
            cfg = dict(self.config, provider=provider, model="deepseek-v4.1-flash")
            body = api._request(cfg, schema, "max", False)
            self.assertEqual(body["messages"][0]["content"], menu)
            self.assertEqual(body["reasoning_effort"], "max")
            self.assertNotIn("thinking", body)
            self.assertFalse(api.supports_search(cfg))
        for cfg in (dict(self.config, provider="openai", model="gpt-5"), dict(self.config, model="other")):
            self.assertIn(full, api._request(cfg, schema, None, False)["messages"][0]["content"])
        self.reply = answer(
            '{"message":"ok","proof":{"kind":"proof.edit","proof":"a","check":1},"progress":null}'
        )
        with self.assertRaises(CodexError) as error:
            self.client().turn("p", schema)
        self.assertIn("schema/type", error.exception.diagnostic)
        extended = dict(schema, title="other")
        self.assertIn(
            "JSON schema:", api._request(self.config, extended, None, False)["messages"][0]["content"]
        )

    def test_only_flash_manager_continuations_receive_a_record_example(self):
        for provider, model, kind in (
            ("deepseek", "deepseek-flash", "route"),
            ("deepseek", "deepseek-flash", "proof.batch"),
            ("openai", "demo", "route"),
        ):
            with self.subTest(provider=provider, kind=kind):
                self.config.update(provider=provider, model=model, format="json")
                schema = obj(message=str, progress=PROGRESS, action={"anyOf": [action(kind, goal=str)]})
                self.reply = answer(
                    json.dumps(dict(message="ok", progress=None, action=dict(kind=kind, goal="x")))
                )
                worker = self.client()
                thread, _ = worker.turn("first", schema)
                self.assertEqual(self.calls[-1][2]["messages"][-1]["content"], "first")
                worker.turn("context", schema, thread_id=thread)
                text = self.calls[-1][2]["messages"][-1]["content"]
                self.assertTrue(text.endswith("\ncontext"))
                self.assertEqual('"action":{"kind":"…"}' in text, provider == "deepseek" and kind == "route")
                if provider == "openai":
                    self.assertTrue(text.startswith("仅返回含 message、action、progress"))

    def test_go_flash_resumes_a_pre_profile_thread_with_a_fresh_snapshot(self):
        self.config.update(provider="opencode-go", model="deepseek-v4.1-flash", format="json")
        client = self.client()
        thread, _ = client.turn("old search", SCHEMA)
        client.turn(
            "delta", SCHEMA, thread_id=thread, focus="claim", snapshot=lambda: ("live target", SCHEMA)
        )
        self.assertEqual(self.sessions, [thread, thread])
        self.assertEqual([m["content"] for m in self.calls[-1][2]["messages"][1:]], ["live target"])
        self.assertTrue(any(k == "context_compacted" and d.get("refreshed") for k, d in self.events))
        self.assertTrue(api.owns_thread(self.cwd, self.cwd, MODEL, thread, 100))

    def test_flash_refresh_is_atomic_and_keeps_ledger_and_steer(self):
        self.config.update(provider="deepseek", model="deepseek-flash")
        client = self.client()
        thread, _ = client.turn("old draft", SCHEMA, focus="A")
        for i in range(2):
            client.turn("old" + str(i), SCHEMA, thread_id=thread, focus="A")
        saved = self.cwd / (thread + ".json")
        before = json.loads(saved.read_text())
        fresh = "new revision and diagnostic"
        options = dict(thread_id=thread, focus="A", snapshot=lambda: (fresh, SCHEMA))
        self.reply = answer('{"message":"private","message":"again"}')
        with self.assertRaises(CodexError):
            client.turn("x" * 49000, SCHEMA, **options)
        self.assertEqual(self.events[-1][1]["syntax_reason"], "duplicate")
        self.assertNotIn("private", json.dumps(self.events))
        failed = json.loads(saved.read_text())
        self.assertEqual(before["history"], failed["history"])
        self.assertEqual(failed["tokens"]["total"], 200)
        self.reply = answer()
        client.turn("x" * 49000, SCHEMA, steer=lambda: "amendment", **options)
        messages = self.calls[-1][2]["messages"]
        self.assertEqual(messages[-1]["content"], fresh + "\namendment")
        self.assertNotIn("old draft", str(messages))
        self.assertIn("old1", str(messages))
        self.assertEqual(json.loads(saved.read_text())["tokens"]["total"], 250)
        client.turn("other", SCHEMA, thread_id=thread, focus="B", snapshot=lambda: ("B only", SCHEMA))
        self.assertEqual(len(self.calls[-1][2]["messages"]), 2)
        self.assertEqual(self.calls[-1][2]["messages"][-1]["content"], "B only")
        self.assertTrue(api.owns_thread(self.cwd, self.cwd, MODEL, thread, 300))

    def test_flash_soft_limit_does_not_replace_a_shorter_thread_with_a_larger_snapshot(self):
        self.config.update(provider="deepseek", model="deepseek-flash")
        client = self.client()
        thread, _ = client.turn("a" * 20000, SCHEMA, focus="A")
        for _ in range(2):
            client.turn("b" * 14000, SCHEMA, thread_id=thread, focus="A")
        client.turn("delta", SCHEMA, thread_id=thread, focus="A", snapshot=lambda: ("x" * 55000, SCHEMA))
        self.assertEqual(self.calls[-1][2]["messages"][-1]["content"], "delta")
        self.assertFalse(any(event == "context_compacted" for event, _ in self.events))

    def test_flash_never_chooses_between_two_objects(self):
        self.config.update(provider="deepseek", model="deepseek-flash")
        self.reply = answer('{"message":"first"}{"message":"second"}')
        with self.assertRaises(CodexError) as caught:
            self.client().turn("test", SCHEMA)
        self.assertEqual(caught.exception.syntax_reason, "extra")
        self.assertIn("均未执行", caught.exception.correction)
        self.assertNotIn("first", caught.exception.correction)
        self.assertNotIn("second", str(self.events))

    def test_flash_large_reply_that_evicts_the_task_forces_an_anchored_refresh(self):
        self.config.update(provider="deepseek", model="deepseek-flash", context_window=12288, max_tokens=4096)
        client = self.client()
        thread, _ = client.turn("initial" + "x" * 4300, SCHEMA, focus="g")
        options = dict(thread_id=thread, focus="g", snapshot=lambda: ("current draft", SCHEMA))
        self.reply = answer(json.dumps({"message": "y" * 4600}))
        client.turn("edit", SCHEMA, **options)
        self.reply = answer()
        client.turn("delta", SCHEMA, **options)
        messages = self.calls[-1][2]["messages"]
        self.assertEqual([r["content"] for r in messages[1:]], ["current draft"])
        self.assertTrue(api.owns_thread(self.cwd, self.cwd, MODEL, thread, 150))

    def test_flash_large_first_reply_cannot_orphan_a_continuation(self):
        self.config.update(provider="deepseek", model="deepseek-flash", context_window=8192, max_tokens=4096)
        client = self.client()
        thread, _ = client.turn("old" * 1100, SCHEMA, focus="A")
        options = dict(focus="A", thread_id=thread, snapshot=lambda: ("authoritative draft", SCHEMA))
        client.turn("result" * 160, SCHEMA, **options)
        sent = self.calls[-1][2]["messages"]
        self.assertEqual([row["content"] for row in sent[1:]], ["authoritative draft"])
        self.reply = answer(json.dumps(dict(message="z" * 5000)))
        client.turn("big answer", SCHEMA, **options)
        self.reply = answer()
        client.turn("orphaned", SCHEMA, **options)
        self.assertEqual(self.calls[-1][2]["messages"][-1]["content"], "authoritative draft")

    def test_stream_then_resume_with_accounting_and_private_history(self):
        self.reply = sse()
        preview = []
        with self.client() as first:
            thread, value = first.turn("task", SCHEMA, on_message=preview.append, steer=lambda: "update")
        self.assertEqual(value, dict(message="hello"))
        self.assertEqual(preview[-1], "hello")
        self.assertIn(("turn_steered", self.events[-1][1]), self.events)
        path, auth, body = self.calls[0]
        self.assertEqual((path, auth), ("/v1/chat/completions", "Bearer " + KEY))
        self.assertTrue(body["stream_options"]["include_usage"])
        self.assertEqual(body["model"], "demo")
        self.assertEqual(body["response_format"]["type"], "json_object")
        self.assertEqual(body["messages"][-1]["content"], "task\nupdate")
        saved = self.cwd / (thread + ".json")
        self.assertEqual(saved.stat().st_mode & 0o777, 0o600)
        self.assertTrue(api.owns_thread(self.cwd, self.cwd, MODEL, thread))
        self.config.update(stream=False, format="schema")
        self.reply = answer(
            usage=dict(prompt_tokens=18, completion_tokens=4, prompt_tokens_details=dict(cached_tokens=7))
        )
        with self.client() as second:
            same, _ = second.turn("continue", SCHEMA, thread_id=thread)
            self.assertEqual(same, thread)
            other, _ = second.turn("new", SCHEMA)
            self.assertNotEqual(other, thread)
        body = self.calls[1][2]
        self.assertEqual(len(body["messages"]), 4)
        self.assertEqual(body["messages"][2], dict(role="assistant", content='{"message":"hello"}'))
        self.assertFalse(body["stream"])
        self.assertEqual(body["response_format"]["json_schema"]["schema"], SCHEMA)
        self.assertEqual(len(self.calls[2][2]["messages"]), 2)
        first, second, other = [d for k, d in self.events if k == "token_usage"]
        self.assertEqual((first["total"], first["reasoning_last"]), (50, 5))
        self.assertEqual((second["total"], second["last"], second["cached_last"]), (72, 22, 7))
        self.assertEqual(
            (second["input_tokens"], second["cached_input_tokens"], second["output_tokens"]), (58, 19, 14)
        )
        self.assertEqual(other["total"], 22)
        self.assertNotEqual(first["turn_id"], second["turn_id"])
        for needle in (KEY, "private"):
            self.assertNotIn(needle, saved.read_text() + str(self.events) + str(body) + str(preview))

    def test_thread_boundary_and_symlinks(self):
        client = self.client()
        thread, _ = client.turn("private", SCHEMA)
        saved = self.cwd / (thread + ".json")
        self.config.update(id="other")
        self.assertFalse(api.owns_thread(self.cwd, self.cwd, MODEL, thread))
        with self.assertRaisesRegex(CodexError, "thread_missing"):
            client.turn("continue", SCHEMA, thread_id=thread)
        self.config.update(id="0123456789abcdef")
        target = saved.rename(self.cwd / "linked")
        saved.symlink_to(target)
        for bad in (thread, "../" + thread, "codex"):
            with self.assertRaisesRegex(CodexError, "thread_missing"):
                client.turn("continue", SCHEMA, thread_id=bad)
        self.assertEqual(len(self.calls), 1)

    def test_invalid_output_billed_and_never_saved(self):
        client = self.client()
        self.reply = sse("length")
        with self.assertRaisesRegex(CodexError, "invalid_output"):
            client.turn("first", SCHEMA)
        thread = self.events[0][1]["thread_id"]
        self.assertEqual([d["total"] for k, d in self.events if k == "token_usage"], [50])
        self.reply = answer()
        client.turn("retry", SCHEMA, thread_id=thread)
        self.assertEqual(len(self.calls[-1][2]["messages"]), 2)
        self.assertEqual([d["total"] for k, d in self.events if k == "token_usage"], [50, 100])
        for self.reply in (
            answer('{"message":"a","message":"b"}'),
            answer('{"message":false}'),
            answer(tool_calls=[{"id": "native"}]),
            answer('{"message":"x","extra":true}'),
            answer('{"message":"' + KEY + '"}'),
            sse(done=False),
            b'{"choices":[null]}',
            b'{"choices":[],"choices":[{}]}',
        ):
            with self.assertRaises(CodexError) as error:
                client.turn("test", SCHEMA)
            self.assertNotIn(KEY, str(error.exception) + str(self.events))

    def test_stream_envelopes_have_an_independent_bounded_budget(self):
        self.reply = sse()
        with patch.object(api, "_LIMIT", 256), patch.object(api, "_STREAM_LIMIT", 4096):
            self.assertGreater(len(self.reply), api._LIMIT)
            _, value = self.client().turn("task", SCHEMA)
            self.assertEqual(value, {"message": "hello"})
        with patch.object(api, "_STREAM_LIMIT", len(self.reply) - 30), self.assertRaises(CodexError) as exc:
            self.client().turn("task", SCHEMA)
        self.assertEqual(exc.exception.diagnostic, "json/truncated $")
        data = json.dumps({"choices": [{"delta": {"content": "z" * 100}}]}).encode()
        self.reply = (b"data: " + data + b"\n\n") * 3 + sse()
        with patch.object(api, "_LIMIT", 256), self.assertRaises(CodexError) as exc:
            self.client().turn("task", SCHEMA)
        self.assertEqual(exc.exception.diagnostic, "json/truncated $")

    def test_only_safe_content_errors_get_repair_hints(self):
        for self.reply, code in (
            (answer("broken private text"), "json/syntax $"),
            (answer('{"message": "private", "message": "other"}'), "json/syntax $"),
            (sse("length"), "json/truncated $"),
            (answer('{"private": "private"}'), "schema/missing $.message"),
            (answer('{"message": "private", "private": true}'), "schema/extra $"),
            (answer('{"message": false}'), "schema/type $.message expected string"),
            (answer(tool_calls=[{"id": "private"}]), None),
            (answer(refusal="private"), None),
            (answer(reason="content_filter"), None),
            (answer(KEY), None),
            (answer(r'{"message":"\u0075nit-test-secret","extra":true}'), None),
        ):
            self.events.clear()
            with self.subTest(code=code), self.assertRaises(CodexError) as exc:
                self.client().turn("task", SCHEMA)
            error = exc.exception
            self.assertEqual(error.category, "invalid_output")
            self.assertEqual(getattr(error, "diagnostic", None), code)
            self.assertEqual(self.events[-1][0], "turn_failed")
            self.assertEqual(self.events[-1][1].get("diagnostic"), code)
            if code:
                self.assertIn(code, error.correction)
                self.assertIn("JSON", error.correction)
            else:
                self.assertFalse(getattr(error, "correction", None))
            for forbidden in ("private", KEY):
                self.assertNotIn(forbidden, str(vars(error)) + str(self.events))
            thread = self.events[0][1]["thread_id"]
            saved = json.loads((self.cwd / (thread + ".json")).read_text())
            self.assertEqual(saved["history"], [])

    def test_worker_empty_label_only_for_valid_lookups_and_draft_edits(self):
        from tenon_runtime.protocol import proof_request

        self.config.update(provider="opencode-go", model="deepseek-v4.1-flash")
        tools = [dict(name=k) for k in ("lean.search", "proof.edit", "task.propose")]
        prompt, schema = proof_request(dict(task={}, target={}), dict(instruction="i"), "", "", tools=tools)
        for proof in (
            dict(kind="lean.search", library="mathlib", queries=["a"], view="declarations", module=""),
            dict(kind="proof.edit", proof="exact h", check=True),
        ):
            self.reply = answer(json.dumps(dict(message="  ", progress=None, proof=proof)))
            _, reply = self.client().turn(prompt, schema)
            self.assertEqual(reply, dict(message=proof["kind"], progress=None, proof=proof))
        self.assertEqual(len(self.calls), 2)
        for proof, message, reason in (
            ("", "", "schema/blank $.message"),
            ("exact h", " ", "schema/blank $.message"),
            (dict(kind="task.propose", message=" "), "ok", "schema/blank $.proof.message"),
            (dict(kind="proof.edit", proof="x", check=1), "", "schema/type $.proof.check"),
        ):
            self.reply = answer(json.dumps(dict(message=message, progress=None, proof=proof)))
            with self.subTest(reason=reason), self.assertRaises(CodexError) as exc:
                self.client().turn(prompt, schema)
            self.assertEqual(exc.exception.category, "invalid_output")
            self.assertIn(reason, exc.exception.correction)
            self.assertEqual(self.events[-1][0], "turn_failed")
            thread = self.events[-1][1]["thread_id"]
            self.assertEqual(json.loads((self.cwd / (thread + ".json")).read_text())["history"], [])
        pilot = obj(message=str, action=action("history"))
        value = dict(message="", action=dict(kind="history"))
        self.assertEqual(api._result(json.dumps(value), pilot), value)

    def test_repair_uses_the_current_read_limited_menu(self):
        from tenon_runtime.protocol import proof_request

        tools = [dict(name=k) for k in ("lean.search", "proof.edit", "task.propose")]
        request = proof_request(dict(task={}, target={}), dict(instruction="i"), "", "", tools=tools)
        reads = api.flash.ProofReads()
        for _ in range(5):
            reads.observe("lean.search")
        _, schema = reads.prepare(request)
        value = dict(message="ok", proof=dict(kind="lean.search", library="mathlib", query="private"))
        with self.assertRaises(CodexError) as exc:
            api._result(json.dumps(value), schema)
        self.assertEqual(exc.exception.diagnostic, "schema/enum $.proof.kind")
        self.assertIn("proof.edit、task.propose", exc.exception.correction)
        self.assertNotIn("private", exc.exception.correction)
        self.assertNotIn("lean.search", exc.exception.correction)

    def test_diagnostics_select_the_matching_action_and_overload(self):
        schema = obj(
            message=str,
            progress=PROGRESS,
            action={
                "anyOf": [
                    action("pause"),
                    action("lean.types", names=array(dict(type="string"))),
                    action("lean.search", query=str),
                    action(
                        "lean.search", queries=array(dict(type="string")), view=enum("text", "declarations")
                    ),
                    action("route", children=array(obj(goal=str, priority=enum("low", "high")))),
                ]
            },
        )
        cases = [
            (dict(kind="lean.search", queries=["ok"], view="private"), "schema/enum $.action.view"),
            (dict(kind="lean.search", queries=[42], view="text"), "schema/type $.action.queries[0]"),
            (
                dict(kind="route", children=[dict(goal="private")]),
                "schema/missing $.action.children[0].priority",
            ),
            (dict(kind="lean.types", names=[], private=1), "schema/extra $.action"),
            (dict(kind="private"), "schema/enum $.action.kind"),
        ]
        for content, code in cases:
            with self.subTest(code=code), self.assertRaises(CodexError) as exc:
                api._result(json.dumps(dict(action=content, message="private")), schema)
            self.assertTrue(exc.exception.diagnostic.startswith(code), exc.exception.diagnostic)
            self.assertNotIn("private", exc.exception.correction)
            if code.endswith(".view"):
                self.assertIn("text、declarations", exc.exception.correction)
            if code.endswith(".priority"):
                self.assertIn("goal、priority", exc.exception.correction)
                self.assertIn("low、high", exc.exception.correction)
        with self.assertRaises(CodexError) as exc:
            api._result("broken", schema)
        example = json.loads(exc.exception.correction.splitlines()[-1])
        self.assertEqual(api._result(json.dumps(example), schema), example)
        self.assertEqual(example["action"]["kind"], "lean.types")

    def test_followup_reminder_is_schema_specific_and_does_not_change_prefix(self):
        for field in ("action", "proof"):
            schema = obj(message=str, progress=PROGRESS, **{field: {"anyOf": [action("proof.read")]}})
            self.reply = answer(json.dumps(dict(message="ok", **{field: dict(kind="proof.read")})))
            client = self.client()
            thread, _ = client.turn("first", schema)
            client.turn("second", schema, thread_id=thread)
            before, after = [c[-1]["messages"] for c in self.calls[-2:]]
            self.assertEqual(before, after[: len(before)])
            self.assertIn(f"message、{field}、progress", after[-1]["content"])
            self.assertTrue(after[-1]["content"].endswith("second"))

    def test_http_errors_do_not_follow_redirects_or_forward_details(self):
        self.reply = json.dumps(dict(error=dict(message=KEY))).encode()
        for status, kind in (
            (401, "authentication"),
            (402, "usage_limit"),
            (429, "rate_limit"),
            (503, "api_error"),
            (302, "unknown"),
        ):
            self.status = status
            with self.assertRaisesRegex(CodexError, kind) as error:
                self.client().turn("test", SCHEMA)
            self.assertNotIn(KEY, str(error.exception))
        self.assertEqual([c[0] for c in self.calls], ["/v1/chat/completions"] * 5)

    def test_cancellation_and_deadline(self):
        self.wait = True
        with self.assertRaises(CodexCancelled):
            self.client(timeout=1).turn("cancel", SCHEMA, cancel=self.started)
        with self.assertRaises(CodexTimeout):
            self.client(timeout=0.2).turn("timeout", SCHEMA)
        self.assertEqual(len(self.calls), 2)
        self.assertNotIn("turn_completed", [k for k, _ in self.events])

    def test_search_isolated_without_history_or_guessed_sources(self):
        evidence = Evidence()
        client = self.client(on_search=evidence)
        with self.assertRaisesRegex(CodexError, "search_unavailable"):
            client.turn("question", SCHEMA)
        self.config.update(provider="deepseek", model="deepseek-flash")
        with self.assertRaisesRegex(CodexError, "invalid_request"):
            client.turn("question", SCHEMA, thread_id="saved")
        good = dict(url="https://example.org/one", title="one")
        bad = dict(url="https://example.org/two", title="two")
        self.reply = answer(
            server_tool_calls=[
                {
                    "calls": [
                        dict(type="deepseek_web_search", status="completed", sources=[good]),
                        dict(type="deepseek_web_search", status="failed", sources=[bad]),
                    ]
                }
            ]
        )
        client.turn("question", SCHEMA, effort="high")
        self.assertEqual(evidence.links, {good["url"]: "one"})
        self.assertFalse(list(self.cwd.iterdir()))
        self.assertEqual(len(self.calls), 1)
        body = self.calls[0][2]
        self.assertFalse(body["stream"])
        self.assertEqual(body["thinking"], {"type": "enabled"})
        self.assertNotIn("response_format", body)
        self.assertEqual(body["tools"], [{"type": "deepseek_web_search"}])

    def test_text_mode_and_images(self):
        self.config.update(format="text")
        png = "data:image/png;base64,UE5H"
        with self.assertRaisesRegex(CodexError, "images_unavailable"):
            self.client().turn("image", SCHEMA, images=[png])
        self.config.update(images=True)
        with self.assertRaisesRegex(CodexError, "invalid_request"):
            self.client().turn("image", SCHEMA, images=["https://example.org/image"])
        thread, _ = self.client().turn("image", SCHEMA, images=[png])
        body = self.calls[0][2]
        self.assertEqual(body["messages"][-1]["content"][-1]["image_url"]["url"], png)
        self.assertNotIn("response_format", body)
        self.assertNotIn(png, (self.cwd / (thread + ".json")).read_text())

    def test_probe_and_discovery(self):
        self.reply = b'{"data":[{"id":"demo"}]}'
        self.assertEqual(api.get_json(self.config, KEY)["data"][0]["id"], "demo")
        self.reply = answer('{"ok":true}')
        self.assertEqual(api.probe(self.cwd, self.config, KEY), {"ok": True})
        self.assertEqual([c[0] for c in self.calls], ["/v1/models", "/v1/chat/completions"])
        self.assertFalse(self.calls[1][2]["stream"])
        self.assertFalse(list(self.cwd.iterdir()))

    def test_bounded_history_and_missing_meter_fields(self):
        self.config.update(context_window=1)
        self.reply = answer(usage=dict(total_tokens=50))
        thread, _ = self.client().turn("oversized", SCHEMA)
        self.assertIn("context_compacted", [k for k, _ in self.events])
        self.reply = answer()
        self.client().turn("new", SCHEMA, thread_id=thread)
        self.assertEqual(len(self.calls[-1][2]["messages"]), 2)
        first, second = [d for k, d in self.events if k == "token_usage"]
        self.assertNotIn("cached_last", first)
        self.assertNotIn("cached_input_tokens", second)
        self.assertEqual(second["cached_last"], 12)
