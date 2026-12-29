"""Pilot and Curator gateway tests. All connections and projects are local fixtures."""

from contextlib import contextmanager
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tests.local_workers import spawn

from tenon_runtime import api_client, connections, pilot, pilot_drafts, pilot_web, presets, reference_enrich
from tenon_runtime.codex import CodexError, DEFAULT_MODEL
from tenon_runtime.state import RunError


ROUTE = "api:0123456789abcdef:deepseek-flash"


class GatewayTests(unittest.TestCase):
    def setUp(self):
        mock_worker = patch.object(pilot, "spawn", spawn)
        mock_worker.start()
        self.addCleanup(mock_worker.stop)
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.home = Path(root.name).resolve()
        self.calls = []
        self.reply = dict(message="完成", action=dict(kind="reply", suggestions=[]))
        self.connection = dict(
            id=ROUTE.split(":")[1],
            name="示例",
            provider="deepseek",
            limit=1,
            base_url="https://api.deepseek.com",
            key_id="private-reference",
            models=[
                dict(model="deepseek-flash", efforts=["high"], input_price=2, cache_price=1, output_price=4)
            ],
        )
        self.configure()
        for mock in (
            patch.object(connections, "client", self.client),
            patch("tenon_runtime.startup.codex_path", side_effect=AssertionError("unexpected Codex")),
            patch("tenon_runtime.budget._query_quota", side_effect=AssertionError("unexpected quota")),
        ):
            mock.start()
            self.addCleanup(mock.stop)

    def configure(self, **defaults):
        defaults.setdefault("model", ROUTE)
        (self.home / "connections.json").write_text(
            json.dumps(dict(version=1, defaults=defaults, connections=[self.connection]))
        )

    @contextmanager
    def client(self, cwd, *, home, model, on_search=None, on_event=None, **kwargs):
        self.assertEqual((home, model), (self.home, ROUTE))

        def turn(prompt, schema, **args):
            self.assertNotIn("private-reference", prompt)
            self.assertNotIn("api.deepseek.com", prompt)
            self.calls.append((prompt, args))
            if args.get("thread_id") == "stale":
                raise CodexError("missing", "thread_missing")
            if client.on_event:
                client.on_event("turn_started", {})
                client.on_event(
                    "token_usage",
                    dict(
                        thread_id="api_session",
                        total=30 * len(self.calls),
                        last=30,
                        input_last=20,
                        output_last=10,
                        cached_last=10,
                    ),
                )
            if on_search:
                item = dict(title="论文", url="https://arxiv.org/abs/2412.01001")
                on_search(dict(results=[item]))
                return "web", dict(message="原始来源[1]", sources=[item])
            return "api_session", self.reply

        client = SimpleNamespace(turn=turn, executable=None, on_event=on_event, on_search=on_search)
        yield client

    def ask(self, action, **fields):
        return pilot.dispatch(self.home, dict(action=action, **fields))

    def send(self, thread=""):
        result = self.ask("send", thread=thread, message="提问")
        for _ in range(200):
            result = self.ask("read", thread=result["thread"]["id"])
            if result["status"] in ("idle", "error"):
                self.assertEqual(result["status"], "idle", result["error"])
                return result
            time.sleep(0.01)
        self.fail("Pilot timed out")

    def test_corrupted_negation_is_retried_once_and_not_displayed_as_fact(self):
        self.reply["message"] = "前文$x \notin S$结尾"
        result = self.send()
        self.assertEqual(len(self.calls), 2)
        self.assertIn("前文〔公式转义异常", result["messages"][-1]["text"])
        self.assertTrue(result["messages"][-1]["text"].endswith("结尾"))
        self.reply["message"] = r"$x \notin S$"
        result = self.send()
        self.assertEqual(len(self.calls), 3)
        self.assertEqual(result["messages"][-1]["text"], self.reply["message"])

    def test_unsupported_codex_preflight_is_not_a_billable_request(self):
        self.configure(model=DEFAULT_MODEL)
        with (
            patch("tenon_runtime.startup.codex_path", return_value="unused"),
            patch.object(pilot.Codex, "turn", side_effect=CodexError("private", "unsupported_protocol")),
        ):
            result = self.ask("send", message="test")
            for _ in range(200):
                result = self.ask("read", thread=result["thread"]["id"])
                if result["status"] == "error":
                    break
                time.sleep(0.01)
        self.assertEqual(result["error"], "Codex CLI 不兼容，请在环境设置中更新")
        self.assertEqual(result["settings"]["calls"], 0)
        self.assertEqual([msg["role"] for msg in result["messages"]], ["user"])

    def test_old_project_without_a_model_is_not_sent_to_new_provider(self):
        from tenon_runtime import role_models

        for config in (dict(max_agents=4), dict(model=None)):
            features = role_models.snapshot(config, editable=True, home=self.home)
            self.assertTrue(features["mismatch"])
            with patch.object(pilot, "_project", return_value=(None, {}, config)):
                with self.assertRaisesRegex(RunError, "其他模型连接"):
                    self.ask("send", run="old", message="提问")
                with self.assertRaisesRegex(RunError, "其他模型连接"):
                    pilot.check_quota(self.home, "old", model=ROUTE)
        self.assertFalse(self.calls)

    def test_pilot_can_override_a_fixed_default_with_automatic_and_restore_it(self):
        self.configure(efforts=dict(pilot="high"))
        self.assertEqual(self.ask("settings")["settings"]["effort"], "high")
        chosen = self.ask("settings", model=None, effort=None)["settings"]
        self.assertIsNone(chosen["effort"])
        self.assertEqual(chosen["model_override"], ROUTE)
        self.assertIsNone(self.ask("settings")["settings"]["effort"])
        follow = self.ask("settings", model=None, effort="high")["settings"]
        self.assertIsNone(follow["model_override"])
        self.assertEqual(follow["effort"], "high")

    def test_chat_model_is_local_and_invalidates_the_backend_session(self):
        self.connection["models"].append(dict(model="fixture", efforts=["high"]))
        self.configure()
        key = self.send()["thread"]["id"]
        self.ask("settings", thread=key, session_model=ROUTE, session_effort="high")
        self.send(key)
        self.assertEqual(self.calls[-1][1]["effort"], "high")
        self.assertIsNone(self.ask("settings")["settings"]["effort"])
        other = ROUTE.rsplit(":", 1)[0] + ":fixture"
        self.ask("settings", thread=key, session_model=other)
        self.assertEqual(self.ask("read", thread=key)["settings"]["session_model"], other)
        self.assertEqual(self.ask("new")["settings"]["model"], ROUTE)
        with pilot._store(self.home) as db:
            self.assertIsNone(db.execute("SELECT model_thread FROM threads WHERE id=?", (key,)).fetchone()[0])
        self.configure(model=DEFAULT_MODEL)
        with self.assertRaises(RunError):
            self.ask("settings", thread=key, session_model=DEFAULT_MODEL)

    def test_read_only_review_consent_is_scoped_to_completed_run_and_revision(self):
        row = dict(state="completed")
        with patch.object(pilot, "_project", return_value=(None, row, dict(model=DEFAULT_MODEL))):
            pilot.check_quota(self.home, "old", model=ROUTE, review=1)
            for version in (None, True, 2):
                with self.assertRaises(RunError):
                    pilot.check_quota(self.home, "old", model=ROUTE, review=version)
            row["state"] = "running"
            with self.assertRaises(RunError):
                pilot.check_quota(self.home, "old", model=ROUTE, review=1)

    def test_pilot_pins_route_across_switches_forks_and_recovery(self):
        settings = self.ask("settings", model=ROUTE, effort="high", min_remaining_percent=75)["settings"]
        self.assertIn(ROUTE, settings["choices"])
        self.assertEqual(settings["inherited_model"], ROUTE)
        self.assertNotIn("private-reference", str(settings))
        with self.assertRaises(RunError):
            self.ask("settings", effort="medium")
        first = self.send()
        self.assertEqual(self.calls[-1][1]["effort"], "high")
        thread = first["thread"]["id"]
        self.assertEqual(first["settings"]["session_model"], ROUTE)
        self.ask("settings", model=None)
        self.assertEqual(self.ask("new")["settings"]["model"], ROUTE)
        self.send(thread)
        self.assertEqual(self.calls[-1][1]["thread_id"], "api_session")
        branch = self.ask("fork", thread=thread, at=first["messages"][-1]["id"])
        self.send(branch["thread"]["id"])
        self.assertIsNone(self.calls[-1][1]["thread_id"])
        with pilot._store(self.home) as db:
            db.execute("UPDATE threads SET model_thread='stale' WHERE id=?", (thread,))
        final = self.send(thread)
        self.assertEqual([x[1]["thread_id"] for x in self.calls[-2:]], ["stale", None])
        self.assertIn("history", self.calls[-1][0])
        self.assertEqual(final["settings"]["tokens"], 120)
        self.assertEqual(final["settings"]["calls"], 4)
        self.assertAlmostEqual(final["settings"]["api_cents"], 4 * 0.007)
        self.assertFalse(final["settings"]["usage_incomplete"])
        self.assertTrue((self.home / "connections" / self.connection["id"] / ".model-slots").is_dir())
        self.configure(model=DEFAULT_MODEL)
        self.assertEqual(self.ask("new")["settings"]["model"], DEFAULT_MODEL)
        calls = len(self.calls)
        with self.assertRaisesRegex(RunError, "绑定其他模型连接"):
            self.ask("send", thread=thread, message="旧项目内容")
        self.assertEqual(self.ask("read", thread=thread)["messages"], final["messages"])
        self.assertEqual(len(self.calls), calls)

    def test_explicit_transfer_keeps_text_without_replaying_files_or_actions(self):
        first = self.send()
        key = first["thread"]["id"]
        with pilot._store(self.home) as db:
            db.execute(
                "UPDATE messages SET names=?,files=? WHERE thread=? AND role='user'",
                (
                    json.dumps([dict(name="old.txt")]),
                    json.dumps([dict(name="old.txt", content="private content")]),
                    key,
                ),
            )
            db.execute(
                "UPDATE messages SET card=? WHERE thread=? AND role='pilot'",
                (json.dumps(dict(type="action", action="guide", proposal="old", params={})), key),
            )
        self.configure(model=DEFAULT_MODEL)
        ticket = self.ask("settings", thread=key)["settings"]["transfer"]
        for bad in (None, dict(ticket, version=8), dict(ticket, through=1), dict(ticket, thread="other")):
            with self.assertRaises(RunError):
                self.ask("settings", thread=key, session_model=DEFAULT_MODEL, transfer=bad)
        self.ask("settings", thread=key, session_model=DEFAULT_MODEL, transfer=ticket)
        self.assertEqual(len(self.calls), 1)
        old = self.ask("read", thread=key)["messages"]
        self.assertNotIn("card", old[-1])
        self.assertEqual(self.ask("files", thread=key)["files"], [])
        with self.assertRaises(RunError):
            self.ask("send", thread=key, retry_at=old[0]["id"])
        branch = self.ask("fork", thread=key, at=old[-1]["id"])
        self.assertEqual(self.ask("files", thread=branch["thread"]["id"])["files"], [])
        self.configure()
        ticket = self.ask("settings", thread=key)["settings"]["transfer"]
        self.ask("settings", thread=key, session_model=ROUTE, transfer=ticket)
        final = self.send(key)
        self.assertEqual(final["thread"]["id"], key)
        self.assertEqual(len(final["messages"]), 4)
        prompt, args = self.calls[-1]
        self.assertIn("完成", prompt)
        self.assertNotIn("old.txt", prompt)
        self.assertNotIn("private content", prompt)
        self.assertIsNone(args["thread_id"])

    def test_paged_transfer_includes_only_text_of_original_request(self):
        key = self.send()["thread"]["id"]
        with pilot._store(self.home) as db:
            db.execute(
                "UPDATE messages SET text=?, names=? WHERE thread=? AND role='user'",
                ("first-constraint" + "x" * 1100 + "private-tail", '[{"quote":"unrelated-quote"}]', key),
            )
            db.executemany(
                "INSERT INTO messages(thread,time,role,text) VALUES(?,?,?,?)",
                [(key, "", role, f"example-{i}") for i in range(30) for role in ("user", "pilot")],
            )
        for model in (DEFAULT_MODEL, ROUTE):
            self.configure(model=model)
            ticket = self.ask("settings", thread=key)["settings"]["transfer"]
            self.ask("settings", thread=key, session_model=model, transfer=ticket)
        self.send(key)
        prompt, args = self.calls[-1]
        self.assertIsNone(args["thread_id"])
        self.assertEqual(prompt.count("first-constraint"), 1)
        self.assertIn("example-29", prompt)
        self.assertNotIn("private-tail", prompt)
        self.assertNotIn("unrelated-quote", prompt)
        self.assertNotIn("example-11", prompt)

    def test_download_does_not_cross_transfer_with_same_extracted_text(self):
        key = self.send()["thread"]["id"]
        file = dict(name="same.pdf", content="identical text")
        token = pilot_drafts.reference(file)["key"]
        with pilot._store(self.home) as db:
            db.execute(
                "UPDATE messages SET card=? WHERE thread=? AND role='pilot'",
                (json.dumps(dict(papers=[dict(files=[dict(key=token, id="old")])])), key),
            )
            db.execute("UPDATE threads SET handoff=(SELECT max(id) FROM messages) WHERE id=?", (key,))
            db.execute(
                "INSERT INTO messages(thread,time,role,text,files) VALUES(?,0,'user','new',?)",
                (key, json.dumps([file])),
            )
        with patch("tenon_runtime.papers.read") as read:
            with self.assertRaisesRegex(RunError, "没有该原件"):
                self.ask("download_file", thread=key, key=token)
            read.assert_not_called()
            with pilot._store(self.home) as db:
                db.execute(
                    "INSERT INTO messages(thread,time,role,text,card) VALUES(?,1,'pilot','new',?)",
                    (key, json.dumps(dict(papers=[dict(files=[dict(key=token, id="new")])]))),
                )
            self.ask("download_file", thread=key, key=token)
            read.assert_called_once_with(self.home, "new", "same.pdf")

    def test_structured_revision_preserves_explicit_choices(self):
        from tenon_runtime.pilot_tools import PilotTools

        tools = PilotTools.__new__(PilotTools)
        tools.run = "test"
        tools.view = dict(state="completed", revision=4, scope=dict(items=[dict(goal="a")]))
        action = dict(
            kind="amend", value="new task", keep=["a"], single=False, reuse=[dict(goal="b", mode="exclude")]
        )
        card = tools.card(action)
        self.assertEqual(
            card["params"], dict(value="new task", keep=["a"], single=False, reuse={"b": "exclude"})
        )
        self.assertEqual(card["revision"], 4)
        for bad in (dict(single=True), dict(keep=["absent"]), dict(reuse=action["reuse"] * 2)):
            with self.assertRaises(RunError):
                tools.card({**action, **bad})

    def test_pilot_inherited_effort_does_not_travel_to_another_connection(self):
        self.configure(efforts=dict(pilot="high"))
        inherited = self.ask("settings", model=None, effort="high")["settings"]
        self.assertIsNone(inherited["model_override"])
        self.assertIsNone(inherited["effort_override"])
        self.configure()
        pinned = self.ask("settings", model=None, effort="high")["settings"]
        self.assertEqual((pinned["model_override"], pinned["effort_override"]), (ROUTE, "high"))
        self.configure(model=DEFAULT_MODEL, efforts=dict(pilot="low"))
        self.assertEqual(self.ask("settings")["settings"]["effort"], "low")
        with pilot._store(self.home) as db:
            db.execute("UPDATE preferences SET model=NULL,effort='high'")
        self.assertEqual(self.ask("settings")["settings"]["effort"], "low")

    def test_migrated_history_stays_on_codex_and_unknown_price_is_not_zero(self):
        self.connection["models"][0].pop("cache_price")
        self.connection["models"][0].pop("input_price")
        self.configure(roles=dict(pilot=ROUTE))
        with pilot._store(self.home) as db:
            db.execute("INSERT INTO threads(id,run,title,updated) VALUES('old','','旧对话','')")
            db.execute("PRAGMA user_version=5")
        self.assertEqual(self.ask("read", thread="old")["settings"]["session_model"], DEFAULT_MODEL)
        settings = self.send()["settings"]
        self.assertTrue(settings["usage_incomplete"])
        self.assertIsNone(settings["api_cents"])
        self.assertEqual(settings["tokens"], 30)
        self.assertEqual(settings["model"], ROUTE)

    def test_search_uses_same_route_without_context_and_checks_evidence(self):
        def invoke(client, prompt, schema):
            self.assertEqual(set(json.loads(prompt[len(pilot_web.GUIDE) :])), {"date", "question"})
            return client.turn(prompt, schema)

        result = pilot_web.search("论文", ROUTE, None, invoke, home=self.home)
        self.assertEqual(result["results"][0]["title"], "论文")
        self.assertEqual(result["message"], "原始来源[1]")
        with patch.object(connections, "client", side_effect=CodexError("unsupported", "search_unavailable")):
            self.assertIn("不支持", pilot_web.search("论文", ROUTE, None, invoke, home=self.home)["error"])

    def test_curator_and_reference_parsing_share_gateway_not_subscription(self):
        config = dict(
            role_models=dict(curator=ROUTE, pilot=ROUTE),
            role_efforts=dict(curator="high", pilot="high"),
            model=ROUTE,
            min_remaining_percent=95,
        )
        src = SimpleNamespace(config=config, available={}, run="example")
        self.reply = dict(name="示例", summary="测试", sections=[])
        _, usage = presets._curate(
            self.home, src, [], "all", None, "示例", progress=lambda _: None, revision=None
        )
        self.assertAlmostEqual(usage["api_cents"], 0.007)
        self.assertEqual(usage["tokens"], 30)
        self.assertEqual(self.calls[-1][1]["effort"], "high")
        result = reference_enrich._ask(self.home, "", config, {"id": "sample"}, {})
        self.assertEqual(result, self.reply)
        self.assertEqual(self.calls[-1][1]["effort"], "high")
        self.assertEqual(self.ask("settings")["settings"]["calls"], 1)

    def test_commission_discloses_external_destinations_excluding_pilot(self):
        data = dict(problem="试验", max_agents=4, mode="economy", system_env="basic")
        self.configure(model=DEFAULT_MODEL)
        self.assertEqual(pilot_drafts.make(self.home, "", data, [], {})["domains"], [])
        with self.assertRaises(RunError):
            pilot_drafts.make(self.home, "", dict(data, models=dict(curator=ROUTE)), [], {})
        self.configure()
        data["models"] = dict(curator=ROUTE)
        card = pilot_drafts.make(self.home, "", data, [], {})
        self.assertEqual(card["domains"], ["api.deepseek.com"])
        self.assertNotIn("private-reference", str(card))
        with self.assertRaises(RunError):
            pilot_drafts.make(self.home, "", dict(data, models=dict(manager=ROUTE + "-bad")), [], {})

    def test_real_adapter_with_fake_http_keeps_tool_results_in_scope(self):
        self.configure(roles={"pilot": ROUTE})
        source = dict(title="参考", url="https://arxiv.org/abs/2412.01001")
        query = "有限等比级数"
        exchanges = []

        def exchange(config, key, path, body, *args):
            self.assertEqual(path, "/chat/completions")
            self.assertNotIn("private-reference", str(body))
            exchanges.append(body)
            if "tools" in body:
                self.assertFalse(body["stream"])
                self.assertNotIn("SECRET", str(body))
                result = dict(message="依据[1]", sources=[source])
                part = dict(
                    server_tool_calls=[
                        dict(calls=[dict(type="deepseek_web_search", status="completed", sources=[source])])
                    ]
                )
            else:
                part = {}
                result = (
                    dict(message="", action=dict(kind="web_search", query=query))
                    if len(exchanges) == 1
                    else self.reply
                )
            part["content"] = json.dumps(result)
            usage = dict(prompt_tokens=20, completion_tokens=10, total_tokens=30, prompt_cache_hit_tokens=10)
            yield dict(choices=[dict(finish_reason="stop", message=part)], usage=usage), False

        with (
            patch.object(connections, "client", api_client.ApiClient),
            patch.object(connections, "secret", return_value=""),
            patch.object(api_client, "_exchange", exchange),
        ):
            message = self.ask(
                "send", message="请检索有限等比级数", files=[dict(name="local.txt", content="SECRET")]
            )
            for _ in range(200):
                current = self.ask("read", thread=message["thread"]["id"])
                if current["status"] in ("idle", "error"):
                    break
                time.sleep(0.01)
        self.assertEqual(current["status"], "idle", current["error"])
        self.assertEqual(len(exchanges), 3)
        self.assertEqual(current["settings"]["calls"], 3)
        self.assertEqual(current["settings"]["tokens"], 90)
        self.assertAlmostEqual(current["settings"]["api_cents"], 0.021)
        self.assertIn("SECRET", str(exchanges[0]))
        self.assertIn(source["url"], str(exchanges[-1]))

    def test_changed_draft_destination_requires_new_confirmation(self):
        self.configure(model=DEFAULT_MODEL)
        data = dict(problem="试验", max_agents=4, mode="economy", system_env="basic")
        card = pilot_drafts.make(self.home, "", data, [], {})
        with pilot._store(self.home) as db:
            thread = pilot._thread(db, "", "", create=True)["id"]
            pilot_drafts.save(db, thread, None, card, "请确认", [])
        self.configure(roles={"prover": ROUTE})
        with self.assertRaisesRegex(RunError, "重新确认"):
            self.ask("confirm_draft", thread=thread, proposal=card["proposal"])
        self.assertEqual(self.ask("read", thread=thread)["status"], "idle")
