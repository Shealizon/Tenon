"""No network outside loopback. No user credentials or user proof workspace."""

import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime import budget, commission, connections, role_models
from tenon_runtime.codex import Codex, CodexError
from tenon_runtime.runtime import Agents
from tenon_runtime.state import BudgetExhausted, Journal, RunError


class LocalPeer(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_POST(self):
        request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        self.server.received.append(request)
        if getattr(self.server, "deny", False):
            self.send_response(401)
            self.end_headers()
            return
        fields = request["response_format"]["json_schema"]["schema"].get("properties", {})
        value = dict(message="OK")
        if "proof" in fields:
            self.server.attempts += 1
            value["proof"] = "exact Nat.succ" if self.server.attempts == 1 else "rfl"
        if "action" in fields:
            value["action"] = (
                dict(kind="reply", suggestions=[])
                if getattr(self.server, "pilot", False)
                else dict(kind="dispatch", jobs=[dict(goal="nat", instruction="prove")])
            )
        usage = dict(prompt_tokens=100, prompt_cache_hit_tokens=50, completion_tokens=10, total_tokens=110)
        data = dict(
            choices=[dict(message=dict(content=json.dumps(value)), finish_reason="stop")], usage=usage
        )
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(json.dumps(data).encode())


class ConnectionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name).resolve()
        self.home = self.tmp / "home"
        self.term = dict(
            model="unit",
            efforts=["low", "high"],
            context_window=16384,
            max_tokens=512,
            format="schema",
            input_price=4,
            output_price=8,
            cache_price=1,
        )
        self.local = dict(
            name="Local",
            base_url="http://127.0.0.1:12345/v1",
            provider="openai",
            models=[self.term],
            stream=False,
            limit=2,
        )

    def save(self, connection=None, version=0):
        result = connections.dispatch(
            self.home, dict(action="save", version=version, connection=connection or self.local)
        )
        row = result["connections"][-1]
        self.route = "api:" + row["id"] + ":" + row["models"][0]["model"]
        return result

    def defaults(self):
        connections.dispatch(
            self.home,
            dict(action="defaults", version=1, defaults=dict(model=self.route, efforts=dict(prover="high"))),
        )

    def test_next_account_and_quota_follow_managed_profile_not_model(self):
        journal = Journal.new(self.home)
        journal.init(SimpleNamespace(goal="goal"), "input", dict(max_turns=20, min_remaining_percent=10))

        def select(value):
            settings = dict(defaults={}, connections=[], version=1, codex_profile=value)
            (self.home / "connections.json").write_text(json.dumps(settings))
            folder = self.home / "codex" / value
            folder.mkdir(parents=True, exist_ok=True)
            (folder / "auth.json").write_text("not-a-real-credential")
            return connections.public(self.home)["next_account"]

        def models():
            return role_models.snapshot(journal.info()["config"], editable=True, home=self.home)

        with (
            patch.object(Codex, "_connect", side_effect=AssertionError("No CLI for account hints")),
            patch(
                "tenon_runtime.codex.read_rate_limits",
                return_value=[dict(name="primary", remaining=80)],
            ) as probe,
        ):
            first = select("a" * 32)
            self.assertRegex(first, r"^codex:[a-f0-9]{20}$")
            self.assertNotIn("last_account", models())
            self.assertEqual(models()["next_account"], first)
            probe.assert_not_called()
            budget.refresh(journal, "mock")
            journal.begin_turn("manager", "plan")
            self.assertNotIn("last_account", models())
            journal.event("turn_started", "manager")
            self.assertEqual(models()["last_account"], first)
            second = select("b" * 32)
            self.assertNotEqual(first, second)
            self.assertEqual(models()["last_account"], first)
            self.assertEqual(models()["next_account"], second)
            self.assertNotIn("a" * 32, json.dumps(models()))
            self.assertNotIn("not-a-real-credential", json.dumps(models()))
            with journal.connect() as tx:
                self.assertFalse(budget.snapshot(tx, home=self.home)["quota_fresh"])
            with self.assertRaises(budget.RefreshQuota):
                journal.begin_turn("prover", "proof")
            budget.refresh(journal, "mock")
            self.assertEqual(probe.call_count, 2)
            journal.begin_turn("prover", "proof")
            journal.event("turn_started", "prover")
            self.assertEqual(models()["last_account"], second)
            self.assertNotIn(
                "next_account", role_models.snapshot(journal.info()["config"], editable=False, home=self.home)
            )

    def test_private_metadata_and_rotation(self):
        store = {}

        def keyring(ref, op, key=None, **kwargs):
            if op == "set":
                store[ref] = key
            elif op == "delete":
                del store[ref]
            else:
                return store[ref]

        with patch.object(connections, "_vault", side_effect=keyring):
            key = "sk-PRIVATE_SAMPLE"
            c = dict(self.local, provider="deepseek", base_url="https://api.deepseek.com", key=key)
            view = self.save(c)
            self.assertNotIn(key, json.dumps(view) + (self.home / "connections.json").read_text())
            self.assertNotIn("key_id", json.dumps(view))
            saved = view["connections"][0]
            self.assertTrue(saved["has_key"])
            self.assertEqual(connections.secret(self.home, connections.resolve(self.home, self.route)), key)
            with self.assertRaises(RunError):
                self.save(dict(saved, provider="openai", base_url="https://example.org"), 1)
            with self.assertRaises(RunError):
                self.save(dict(c, name=key), 1)
            self.save(dict(saved, key="example-rotated"), 1)
            self.assertEqual(list(store.values()), ["example-rotated"])
            with self.assertRaises(RunError):
                self.save(saved, 1)
            connections.dispatch(self.home, dict(action="delete", version=2, id=saved["id"]))
            self.assertFalse(store)

    def test_pinned_intake_and_edit_guard(self):
        self.save()
        self.defaults()
        data = dict(problem="test", system_env="basic", models=dict(manager="gpt-6.3-astra"))
        with self.assertRaises(RunError):
            commission.create(self.home, data, expected_domains=[])
        with self.assertRaises(RunError):
            commission.create(self.home, dict(data, connection_version=1))
        self.assertFalse(list(self.home.glob("runs/*")))
        with self.assertRaises(RunError):
            commission.create(self.home, data, expected_domains=["127.0.0.1:12345"])
        data["models"] = dict(manager=self.route)
        item = commission.create(self.home, data, expected_domains=["127.0.0.1:12345"])
        db = Journal.select(self.home, item["id"])
        connections.dispatch(self.home, dict(action="defaults", version=2, defaults={}))
        config = db.info()["config"]
        self.assertEqual(config["model"], self.route)
        self.assertEqual(config["role_efforts"], dict(prover="high"))
        self.assertEqual(config["role_models"], data["models"])
        self.assertNotIn(self.local["base_url"], json.dumps(config))
        current = role_models.snapshot(config, editable=True, home=self.home)
        with db.connect(write=True) as tx:
            with self.assertRaises(RunError):
                role_models.save(tx, config, current, {}, efforts=dict(prover="max"), home=self.home)
            self.assertTrue(current["mismatch"])
            with self.assertRaises(RunError):
                role_models.save(tx, config, current, dict(prover="gpt-6.3-astra"), home=self.home)
            with self.assertRaises(RunError):
                role_models.save(tx, config, current, {}, adopt=2, home=self.home)
            saved = role_models.save(tx, config, current, {}, adopt=3, home=self.home)
        self.assertFalse(saved.get("mismatch"))
        self.assertFalse(connections.is_api(saved["default"]))
        self.assertFalse(saved.get("efforts"))

    def test_one_connection_allows_independent_role_models_and_levels(self):
        view = self.save(dict(self.local, models=[self.term, dict(self.term, model="other")]))
        self.assertEqual(view["active"], "codex")
        self.assertNotIn(self.route, view["choices"])
        other = self.route.rsplit(":", 1)[0] + ":other"
        pinned = self.route
        self.save(dict(self.local, name="another"), 1)
        for provider in ("gpt-6.3-astra", self.route):
            with self.assertRaises(RunError):
                connections.dispatch(
                    self.home,
                    dict(
                        action="defaults", version=2, defaults=dict(model=pinned, roles=dict(pilot=provider))
                    ),
                )
        view = connections.dispatch(
            self.home,
            dict(
                action="defaults",
                version=2,
                defaults=dict(
                    model=pinned,
                    roles=dict(manager=other, pilot=other),
                    efforts=dict(manager="low", prover="high"),
                ),
            ),
        )
        self.assertEqual(view["choices"], [pinned, other])
        data = dict(
            problem="test",
            system_env="basic",
            models=dict(doctor=other),
            efforts=dict(manager="high", doctor="low", prover=None),
        )
        for bad in (dict(doctor="max"), dict(pilot="low"), ["low"]):
            with self.assertRaises(RunError):
                commission.create(self.home, dict(data, efforts=bad))
        item = commission.create(self.home, data)
        config = Journal.select(self.home, item["id"]).info()["config"]
        self.assertEqual(config["role_models"], dict(manager=other, doctor=other))
        self.assertEqual(config["role_efforts"], dict(manager="high", doctor="low"))
        self.assertEqual(role_models.policy(None, config, "manager", "plan", False), (other, "high"))
        with self.assertRaises(RunError):
            with connections.connection_slot(self.home, self.route):
                self.fail("incorrect destination admitted")

    def test_project_default_effort_and_role_pins_stay_with_their_connection(self):
        from tenon_runtime import pilot_drafts, workspace

        self.save(dict(self.local, models=[self.term, dict(self.term, model="fast", efforts=["low"])]))
        self.defaults()
        fast = self.route.rsplit(":", 1)[0] + ":fast"
        data = dict(
            problem="simple",
            mode="economy",
            max_agents=2,
            system_env="basic",
            models=dict(default=fast, manager=self.route),
            efforts=dict(default="low", manager="high"),
        )
        for bad in (None, dict(default="codex"), dict(default=[fast]), dict(pilot=fast)):
            with self.assertRaises(RunError):
                commission.create(self.home, dict(data, models=bad))
        with self.assertRaises(RunError):
            commission.create(self.home, dict(data, efforts=dict(default="high")))
        preview = pilot_drafts.make(self.home, "", data, [], {})
        item = commission.create(self.home, preview["params"])
        db = Journal.select(self.home, item["id"])
        cfg = db.info()["config"]
        self.assertEqual((cfg["model"], cfg["role_models"]), (fast, {"manager": self.route}))
        self.assertEqual(role_models.policy(None, cfg, "director", "plan", False), (self.route, "high"))
        self.assertEqual(role_models.policy(None, cfg, "prover", "a", False), (fast, "low"))
        settings = dict(version=0, changes=dict(default=self.route), efforts=dict(default="high"))
        saved = workspace.save_settings(self.home, db.path, db.id, "models", settings)
        self.assertEqual(saved["default"], self.route)
        self.assertEqual(saved["efforts"], {"default": "high", "manager": "high"})
        with self.assertRaises(role_models.ModelConflict):
            workspace.save_settings(self.home, db.path, db.id, "models", settings)
        # No implicit effort transfer when the project default changes.
        settings = dict(version=1, changes=dict(default=fast, manager=None))
        saved = workspace.save_settings(self.home, db.path, db.id, "models", settings)
        self.assertEqual(saved["efforts"], {})
        self.assertIsNone(saved["roles"]["manager"])
        self.assertEqual(connections.defaults(self.home)["model"], self.route)
        self.assertEqual(saved["system"]["model"], self.route)

    def test_subscription_model_discovery_keeps_official_destination(self):
        c = dict(self.local, name="OpenCode Go", provider="opencode-go", key="test-secret-key", models=[])
        with self.assertRaises(RunError):
            connections.dispatch(self.home, dict(action="test", connection=c))
        c["base_url"] = connections.GO_URL
        chat = dict(
            id="unit",
            type="chat",
            api={"chat-completions": {"base_url": "https://invalid.test"}},
            capabilities={"reasoning": {"effort": ["low", "high", "unexpected"]}},
            limit={"context": 8000, "output": 3000},
            modalities={"input": ["text", "image"]},
        )
        with patch(
            "tenon_runtime.api_client.get_json",
            return_value=dict(
                data=[
                    chat,
                    dict(chat, type="embedding"),
                    dict(chat, api={}),
                    dict(chat, id="other", capabilities={}),
                ]
            ),
        ) as fetch:
            view = connections.dispatch(self.home, dict(action="test", connection=c))
        self.assertEqual(fetch.call_args.args[0]["base_url"], connections.GO_CATALOG)
        self.assertEqual(fetch.call_args.args[1], c["key"])
        self.assertEqual([m["model"] for m in view["models"]], ["unit", "other"])
        self.assertEqual(
            view["models"][0],
            dict(
                model="unit",
                efforts=["low", "high"],
                images=True,
                format="json",
                context_window=8000,
                max_tokens=3000,
            ),
        )
        with patch.object(connections, "_vault"):
            view = self.save(dict(c, models=view["models"]))
        self.assertNotIn(c["key"], str(view))
        self.assertEqual(connections.resolve(self.home, self.route)["base_url"], connections.GO_URL)

    def test_go_full_window_output_leaves_room_for_conversation(self):
        c = dict(
            self.local,
            name="Go",
            provider="opencode-go",
            base_url=connections.GO_URL,
            key="test-secret-key",
            models=[],
        )
        chat = dict(
            id="unit",
            type="chat",
            api={"chat-completions": {}},
            capabilities={"reasoning": {"effort": ["low", "high", "max"]}},
            limit={"context": 1048576, "output": 1048576},
        )
        with patch("tenon_runtime.api_client.get_json", return_value=dict(data=[chat])):
            view = connections.dispatch(self.home, dict(action="test", connection=c))
        packet = dict(choices=[dict(message={"content": '{"message":"OK"}'}, finish_reason="stop")])
        with (
            patch.object(connections, "_vault", return_value=c["key"]),
            patch("tenon_runtime.api_client._exchange", return_value=[(packet, False)]) as wire,
        ):
            self.save(dict(c, models=view["models"]))
            self.defaults()
            with connections.client(self.tmp, home=self.home, model=self.route) as client:
                thread, _ = client.turn("first", {})
                client.turn("next", {}, thread_id=thread, effort="high")
        self.assertEqual(wire.call_count, 2)
        body = wire.call_args.args[3]
        self.assertEqual(body["reasoning_effort"], "high")
        self.assertEqual(body["max_tokens"], 524288)
        self.assertEqual([m["content"] for m in body["messages"] if m["role"] == "user"], ["first", "next"])

    def test_api_route_retains_floor_without_showing_old_codex_windows(self):
        self.save()
        config = dict(max_turns=20, min_remaining_percent=25, model=self.route, charged_turns=0)
        windows = [dict(name="primary", remaining=3)]
        config["meter"] = dict(
            tokens=0, responses=0, incomplete=False, active={}, checked=100, observed_at=100, windows=windows
        )
        with patch.object(budget.time, "time", return_value=105):
            view = budget.snapshot(None, config)
            self.assertTrue(view["api_only"])
            self.assertFalse(view["quota_fresh"])
            self.assertEqual(view["windows"], [])
            self.assertEqual(view["min_remaining_percent"], 25)
            self.assertFalse(view["hit"])
            self.assertEqual(config["meter"]["windows"], windows)
            restored = budget.snapshot(None, dict(config, model="gpt-6.3-astra"))
            self.assertFalse(restored["api_only"])
            self.assertEqual(restored["hit"], ["min_remaining_percent"])

    def go_project(self):
        vault = patch.object(connections, "_vault", return_value="test-secret-key")
        vault.start()
        self.addCleanup(vault.stop)
        self.save(
            dict(self.local, provider="opencode-go", base_url=connections.GO_URL, key="test-secret-key")
        )
        db, agents = self.api_project()
        usage = {
            name: dict(status="ok", percent=n, resetsAt="2099-11-23T00:00:00.000Z")
            for name, n in zip(("rolling", "weekly", "monthly"), (5, 80, 17))
        }
        return db, agents, usage

    def test_go_windows_use_official_endpoint_shared_guard_and_account_scoped_cache(self):
        from tenon_runtime import monitor_data, pilot, report, workspace

        db, agents, usage = self.go_project()
        budget.update(db, dict(min_remaining_percent=20))
        with (
            patch("tenon_runtime.api_client.get_json", return_value=dict(usage=usage)) as wire,
            patch("tenon_runtime.codex.read_rate_limits", side_effect=AssertionError("unexpected Codex")),
            patch("tenon_runtime.startup.codex_path", side_effect=AssertionError("unexpected Codex")),
            patch("tenon_runtime.api_client._exchange", side_effect=AssertionError("unexpected chat")),
        ):
            with self.assertRaisesRegex(BudgetExhausted, "订阅剩余 20%"):
                agents.turn("prover:a", "a", ("example", {}), proving=True)
            self.assertEqual(wire.call_args.args[0]["base_url"], "https://opencode.ai/inference/go/v1")
            self.assertEqual(wire.call_args.args[2], "/usage")
            workspace.project_operation(self.home, db.id, "quota", {})
            self.assertEqual(wire.call_count, 1)
            view = report.budget_snapshot(db)
            self.assertEqual(monitor_data.snapshot(self.home, db.id)["budget"], view)
            self.assertEqual(view["turns"], 0)
            self.assertEqual(view["hit"], ["min_remaining_percent"])
            self.assertEqual(view["quota_provider"], "opencode-go")
            self.assertTrue(view["quota_fresh"])
            self.assertEqual([w["remaining"] for w in view["windows"]], [95, 20, 83])
            self.assertIn("月度 83%", " ".join(report.budget_lines(view)))
            with self.assertRaisesRegex(RunError, "已触及订阅保留"):
                pilot.check_quota(self.home, db.id, model=self.route)
            config = db.info()["config"]
            self.assertNotIn("test-secret-key", str(config))
            self.assertFalse(budget.snapshot(None, dict(config, model="gpt", role_models={}))["windows"])
            updated = dict(connections.public(self.home)["connections"][0], key="another-test-key")
            self.save(updated, version=2)
            self.assertFalse(report.budget_snapshot(db)["windows"])
            usage["weekly"]["percent"] = 10
            budget.refresh(db, None)
            self.assertFalse(report.budget_snapshot(db)["hit"])
            self.assertEqual(report.budget_snapshot(db)["windows"][1]["remaining"], 90)

    def test_go_missing_or_bad_windows_never_authorize_spending_with_a_reserve(self):
        db, _, usage = self.go_project()
        budget.update(db, dict(min_remaining_percent=5))
        for invalid in (
            None,
            dict(percent=True),
            dict(percent=101),
            dict(resetsAt="0"),
            dict(resetsAt="2000-01-01T00:00:00Z"),
        ):
            partial = dict(usage, monthly={**usage["monthly"], **invalid} if invalid else None)
            with (
                patch("tenon_runtime.api_client.get_json", return_value=dict(usage=partial)),
                self.assertRaisesRegex(BudgetExhausted, "无法读取有效"),
            ):
                budget.refresh(db, None, wait=lambda _: None)
        with (
            patch(
                "tenon_runtime.api_client.get_json", side_effect=CodexError("secret error", "authentication")
            ) as wire,
            self.assertRaisesRegex(BudgetExhausted, "OpenCode Go"),
        ):
            budget.refresh(db, None)
        self.assertEqual(wire.call_count, 1)
        self.assertNotIn("secret error", str(db.events()))
        self.assertFalse(db.info()["config"].get("charged_turns"))

    def test_go_pending_workers_share_refresh_and_serialize_near_reserve(self):
        from concurrent.futures import ThreadPoolExecutor

        db, agents, usage = self.go_project()
        budget.update(db, dict(min_remaining_percent=20))

        def blocked(i):
            with self.assertRaisesRegex(BudgetExhausted, "订阅剩余 20%"):
                agents.turn(f"manager:g{i}", "plan", ("test", {}))

        with (
            patch("tenon_runtime.api_client.get_json", return_value=dict(usage=usage)) as wire,
            patch("tenon_runtime.api_client._exchange", side_effect=AssertionError("unexpected chat")),
            ThreadPoolExecutor(4) as workers,
        ):
            list(workers.map(blocked, range(4)))
            self.assertEqual(wire.call_count, 1)
            usage["weekly"]["percent"] = 79
            with db.connect(write=True) as tx:
                tx.execute("UPDATE run SET config=json_set(config, '$.meter.checked', null)")
            budget.refresh(db, None)
            route = connections.resolve(self.home, self.route)
            db.begin_turn("first", "plan", pricing=route)
            with self.assertRaises(budget.AwaitResponse):
                db.begin_turn("second", "plan", pricing=route)
            db.end_turn("first", 1, False)
            with self.assertRaises(budget.RefreshQuota):
                db.begin_turn("second", "plan", pricing=route)
            self.assertEqual(db.info()["config"]["charged_turns"], 1)

    def test_go_without_floor_keeps_quota_optional(self):
        db, _, _ = self.go_project()
        route = connections.resolve(self.home, self.route)
        with patch("tenon_runtime.api_client.get_json", return_value={}) as wire:
            with self.assertRaises(budget.RefreshQuota):
                db.begin_turn("one", "plan", pricing=route)
            budget.refresh(db, None)
            db.begin_turn("one", "plan", pricing=route)
            db.end_turn("one", 1, False)
            self.assertEqual(wire.call_count, 1)
            with self.assertRaisesRegex(BudgetExhausted, "OpenCode Go 额度窗口不完整"):
                budget.refresh(db, None, manual=True, wait=lambda _: None)
            budget.update(db, dict(min_remaining_percent=5))
            with self.assertRaises(budget.RefreshQuota):
                db.begin_turn("two", "plan", pricing=route)

    def test_spend_reservation_and_recovery(self):
        self.save()
        db = Journal.new(self.home)
        db.init(
            SimpleNamespace(goal="goal"),
            "input",
            dict(max_turns=20, max_api_cents=8, min_remaining_percent=25, model="gpt-6.3-astra"),
        )
        with db.connect(write=True) as tx:
            with self.assertRaises(budget.RefreshQuota):
                budget.admit(tx, "manager")
            budget.admit(tx, "prover", pricing=self.term)
            with self.assertRaises(budget.AwaitResponse):
                budget.admit(tx, "second", pricing=self.term)
            for i in range(2):
                budget.observe(
                    tx,
                    "prover",
                    "token_usage",
                    dict(thread_id="t", total=110, input_last=100, cached_last=50, output_last=10),
                )
            budget.settle(tx, "prover", True)
            view = budget.snapshot(tx)
            self.assertAlmostEqual(view["api_cents"], 0.033)
            self.assertEqual((view["turns"], view["tokens"], view["min_remaining_percent"]), (1, 110, 25))
            with self.assertRaises(BudgetExhausted):
                budget.admit(tx, "prover", pricing={})
            config = budget.admit(tx, "third", pricing=self.term)
            budget.reset(config)
            self.assertTrue(budget.snapshot(tx, config)["api_incomplete"])
            budget.observe(tx, "third", "turn_started", {})
            budget.settle(tx, "third", False)
            with self.assertRaises(BudgetExhausted):
                budget.admit(tx, "fourth", pricing=self.term)

    def serve(self):
        server = ThreadingHTTPServer(("127.0.0.1", 0), LocalPeer)
        server.received, server.attempts = [], 0
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        self.save(dict(self.local, base_url=f"http://127.0.0.1:{server.server_port}/v1"))
        return server

    def api_project(self):
        self.defaults()
        db = Journal.new(self.home)
        db.init(
            SimpleNamespace(goal="goal"),
            "input",
            dict(
                model=self.route,
                codex="unused",
                role_models=dict(prover=self.route),
                max_turns=20,
                max_agents=2,
                timeout=10,
                max_tokens=10000,
                max_api_cents=100,
                management="layered",
            ),
        )
        agents = Agents(db, None, db.info()["config"])
        self.addCleanup(agents.close)
        return db, agents

    def test_rejected_key_does_not_poison_usage_or_fall_back_to_codex(self):
        peer = self.serve()
        peer.deny = True
        db, agents = self.api_project()
        for goal in ("a", "b"):
            with self.assertRaises(CodexError):
                agents.turn("prover:" + goal, goal, ("example", {}), proving=True)
        self.assertEqual(len(peer.received), 1)
        with db.connect() as tx:
            view = budget.snapshot(tx)
            self.assertFalse(view["api_incomplete"])
            self.assertTrue(view["token_complete"])
            self.assertEqual(view["turns"], 1)
        with patch.object(Codex, "turn") as native, self.assertRaises(CodexError):
            agents.turn("manager:a", "plan", ("plan", {}))
        native.assert_not_called()
        self.assertEqual(len(peer.received), 1)

    def test_restore_and_provider_switch_rebuild_only_the_affected_session(self):
        peer = self.serve()
        db, agents = self.api_project()

        def ask(text):
            return agents.turn("prover:a", "a", (text, {}), proving=True, refresh=lambda: ("fresh", {}))

        ask("first")
        session = next((db.path / "sessions").rglob("api_*.json"))
        old = session.read_bytes()
        ask("again")
        self.assertIn("first", str(peer.received[-1]["messages"]))
        session.write_bytes(old)
        ask("restore")
        self.assertNotIn("first", str(peer.received[-1]["messages"]))
        self.assertEqual(peer.received[-1]["messages"][-1]["content"], "fresh")
        db.state("paused")
        connections.dispatch(self.home, dict(action="defaults", version=2, defaults={}))
        config = db.info()["config"]
        current = role_models.snapshot(config, editable=True, home=self.home)
        with self.assertRaises(RunError):
            ask("must not travel")
        with db.connect(write=True) as tx:
            role_models.save(tx, config, current, {}, adopt=3, home=self.home)
        with patch.object(Codex, "turn", return_value=("thread", dict(message="ok"))) as wire:
            ask("stale")
            self.assertIsNone(wire.call_args.kwargs["thread_id"])
            self.assertEqual(wire.call_args.args[0], "fresh")
        self.assertEqual(len(peer.received), 3)

    def test_lease_freezes_billing_terms(self):
        record = self.save()["connections"][0]
        self.defaults()
        with connections.connection_slot(self.home, self.route) as pricing:
            with self.assertRaises(RunError):
                connections.dispatch(self.home, dict(action="defaults", version=2, defaults={}))
            self.save(dict(record, models=[dict(self.term, output_price=999)]), 2)
            self.assertEqual(
                connections.resolve(self.home, self.route)["output_price"], pricing["output_price"]
            )
        self.assertEqual(connections.resolve(self.home, self.route)["output_price"], 999)

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_real_lean_rejects_invalid_candidate_then_verifies(self):
        server = self.serve()
        self.defaults()
        case = self.tmp / "case"
        prepare("nat", case)
        cli = Path(__file__).resolve().parents[1] / "bin" / "tenon"

        def run(*args):
            p = subprocess.run(
                [sys.executable, str(cli), "--home", str(self.home), "--json", *args],
                env={**os.environ, "TENON_CODEX": "/usr/bin/false", "CODEX_HOME": str(self.tmp / "unused")},
                cwd=self.tmp,
                text=True,
                capture_output=True,
                timeout=90,
            )
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            return json.loads(p.stdout)

        row = run(
            "start",
            "--case",
            str(case),
            "--max-agents",
            "1",
            "--min-remaining-percent",
            "25",
            "--max-api-cents",
            "100",
            "--paused",
        )
        db = Journal.select(self.home, row["id"])
        self.assertEqual(db.info()["config"]["model"], self.route)
        result = run("resume", "--wait")
        self.assertEqual(result["state"], "completed", str(result)[:800] + str(db.events()[-3:])[:850])
        review = run("review")
        self.assertEqual(review["counts"], dict(accepted=1, rejected=1))
        self.assertEqual(review["performance"]["by_model"][self.route]["cache_hit_pct"], 50)
        self.assertEqual(server.attempts, 2)
        self.assertTrue(all(r["model"] == "unit" for r in server.received))
        self.assertEqual(server.received[-1]["reasoning_effort"], "high")
        with db.connect() as tx:
            view = budget.snapshot(tx)
        self.assertEqual(view["tokens"], len(server.received) * 110)
        self.assertAlmostEqual(view["api_cents"], len(server.received) * 0.033)
        self.assertFalse(view["api_incomplete"])
