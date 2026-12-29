"""Wire tests use a local stdio peer. No account or model is involved."""

from collections import deque
import json
import os
from pathlib import Path
import tempfile
import threading
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime.cli import parser
from tenon_runtime.codex import Codex, CodexCancelled, CodexError, CodexTimeout
from tenon_runtime.monitor_data import owner_activity
from tenon_runtime.runtime import Agents
from tenon_runtime.state import BudgetExhausted, Journal, RunError


if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


SCHEMA = {
    "type": "object",
    "properties": {"reply": {"type": "string"}},
    "required": ["reply"],
    "additionalProperties": False,
}

# The fake peer shares only recorded thread origins across process restarts.
_SERVER = r"""
import json, os, sys
from pathlib import Path

base = Path(__file__).parent
mode = (base / "mode").read_text()
def record(obj):
    with (base / "wire").open("a") as stream:
        print(json.dumps(obj), file=stream)
def send(**obj):
    print(json.dumps(obj), flush=True)
def notify(method, **params):
    send(method=method, params=dict(threadId=tid, **params))
def item(text):
    return dict(type="agentMessage", phase="final_answer", text=text)
def done(text):
    notify("turn/completed", turn=dict(id=uid, status="completed", items=[item(text)]))

record({"argv": sys.argv[1:], "inherited": [k for k in os.environ if k.startswith("CODEX_")]})
turns = 0
for line in sys.stdin:
    req = json.loads(line)
    record(req)
    method = req.get("method")
    rid, p = req.get("id"), req.get("params", {})
    if not method or rid is None:
        continue
    if mode == "unsupported_" + method:
        send(id=rid, error={"code": -32601, "message": "TEST_SECRET"})
        continue
    response = {}
    if method == "initialize":
        origin = p["clientInfo"]["name"]
    elif method == "config/read":
        live = 'web_search="live"' in sys.argv
        response = {"config": {"web_search": "live" if live else "disabled",
                               "mcp_servers": {"private": {"credential": "TEST_SECRET"}}}}
    elif method == "modelProvider/capabilities/read":
        response = dict(webSearch=mode!="offline")
    elif method in ("thread/start", "thread/read", "thread/resume"):
        if method == "thread/start":
            tid = "T" + str(len(list(base.glob("T*"))) + 1)
            (base / tid).write_text(origin)
        else:
            tid = p["threadId"]
            if not (base / tid).is_file():
                missing = tid == "gone" or mode == "missing_rollout"
                detail = "no rollout found for thread id TEST_SECRET" if missing else "TEST_SECRET"
                send(id=rid, error={"code": -32600 if missing else -1, "message": detail})
                continue
        thread = dict(id=tid, originator=(base / tid).read_text(), status={"type":"idle"},
                      parentThreadId=("bad" if mode=="parent" else None), environments=[],
                      ephemeral=p.get("ephemeral",False))
        if mode == "legacy":
            thread.pop("originator")
        if method == "thread/resume":
            thread["environments"] = [dict(environmentId="local", cwd=os.getcwd(),
                                           runtimeWorkspaceRoots=["/other"] if mode=="extra" else [])]
        response = dict(thread=thread, sandbox={"type":"readOnly"}, approvalPolicy="never",
                        instructionSources=["AGENTS.md"] if mode=="agents" else [])
    elif method == "mcpServerStatus/list":
        status = "ready" if mode=="mcp" and "cursor" in p else "disabled"
        response = dict(data=[dict(runtimeStatus=status)], nextCursor=None if "cursor" in p else "2")
    elif method == "turn/start":
        turns += 1
        uid = "A" + str(turns)
        msg = p["input"][0]["text"]
        if msg == "rpc":
            send(id=rid, error={"code": -32602, "message": "TEST_SECRET"})
            continue
        if msg == "crash":
            print("TEST_SECRET", file=sys.stderr)
            sys.exit(1)
        notify("item/completed", turnId=uid, item=dict(type="reasoning", text="TEST_SECRET"))
        if msg == "early":
            notify("item/completed", turnId=uid, item=item('{"reply":"early"}'))
        if msg == "web":
            event = dict(type="webSearch", query="TEST_SECRET", action=dict(type="search"),
                         results=[dict(title="Paper",url="https://arxiv.org/abs/2412.01001")])
            notify("item/completed", turnId="different", item=event)
            notify("item/started", turnId=uid, item=event)
            notify("item/completed", turnId=uid, item=event)
        if msg == "owner-stream":
            # A delta can race the acknowledgement, split a Unicode escape
            # or belong to another message. Only stream the public message.
            import time
            notify("item/started", turnId=uid, item=dict(type="agentMessage", id="a", phase="commentary"))
            notify("item/agentMessage/delta", turnId=uid, itemId="a", delta='{"message":"TEST_SECRET')
            notify("item/started", turnId=uid, item=dict(type="agentMessage", id="b", phase="final_answer"))
            notify("item/agentMessage/delta", turnId="other", itemId="b", delta="TEST_SECRET")
            notify("item/agentMessage/delta", turnId=uid, itemId="a", delta="TEST_SECRET")
            partial = r'{"action":{"message":"TEST_SECRET"},"message":"\u7b2c\u4'
            notify("item/agentMessage/delta", turnId=uid, itemId="b", delta=partial)
            send(id=rid, result=dict(turn={"id":uid,"status":"inProgress"}))
            time.sleep(.12)
            suffix = r'e00\n**行**"}'
            notify("item/agentMessage/delta", turnId=uid, itemId="b", delta=suffix)
            done(partial+suffix)
            continue
        send(id=rid, result=dict(turn={"id": uid, "status": "inProgress"}))
        if msg == "early":
            notify("item/completed", turnId="stale", item=item("TEST_SECRET"))
            notify("item/completed", turnId=uid, item=dict(type="agentMessage",
                                                          phase="commentary", text="TEST_SECRET"))
            send(method="turn/completed", params=dict(threadId="other",turn=dict(id=uid,status="failed")))
            notify("turn/completed", turn=dict(id=uid, status="completed", items=[]))
        elif msg == "tool":
            notify("item/started", turnId=uid, item=dict(type="commandExecution", command="TEST_SECRET"))
        elif msg in ("collab", "subAgentActivity", "functionCallOutput", "unknown-item"):
            kind = {"collab":"collabAgentToolCall","unknown-item":"TEST_SECRET"}.get(msg,msg)
            notify("item/started", turnId=uid, item=dict(type=kind))
        elif msg == "proposal":
            notify("item/completed", turnId=uid, item=dict(type="agentMessage", phase="commentary", text='{"action":{"kind":"lean.search"}}'))
            done('{"message":"waiting","action":{"kind":"pause"}}')
        elif msg.startswith("handoff "):
            notify("item/completed", turnId=uid, item=dict(type="agentMessage",
                phase="commentary", text='{"action":{"kind":"scope.assign","instruction":"TEST_SECRET"}}'))
            done(json.dumps({"message":"waiting","action":{"kind":msg.split()[1]}}))
        elif msg == "context":
            notify("item/started", turnId=uid, item=dict(type="todoList", items=["TEST_SECRET"]))
            notify("item/completed", turnId=uid, item=dict(type="todoList", items=["TEST_SECRET"]))
            done(json.dumps({"reply": "context accepted"}))
        elif msg.startswith("request "):
            send(method=msg[8:], id="op", params=dict(arguments="TEST_SECRET"))
        elif msg == "invalid":
            done("TEST_SECRET")
        elif msg == "bad-schema":
            done('{"reply":123,"extra":true}')
        elif msg == "array":
            done("[]")
        elif msg == "failed":
            notify("turn/completed", turn=dict(id=uid, status="failed", error={"message":"TEST_SECRET"}))
        elif msg.startswith("fail "):
            notify("turn/completed", turn=dict(id=uid, status="failed",
                error={"message":"TEST_SECRET", "codexErrorInfo":json.loads(msg[5:])}))
        elif msg.startswith("你是 Tenon Doctor"):
            done(json.dumps(dict(decision="defer", message="先完成未决依赖")))
        elif msg not in ("wait", "steer"):
            done(json.dumps({"reply":msg}))
        continue
    elif method == "turn/steer":
        send(id=rid, result=dict(turnId=uid))
        done(json.dumps({"reply": p["input"][0]["text"]}))
        continue
    send(id=rid, result=response)
"""


class CodexTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cwd = self.root / "session 甲"
        self.cwd.mkdir()
        self.peer = self.root / "peer"
        self.peer.write_text(PREAMBLE + _SERVER)
        self.peer.chmod(0o700)
        self.mode = self.root / "mode"
        self.mode.write_text("")
        self.events = []

    def client(self, **options):
        options.setdefault("timeout", 3)
        options.setdefault("home", self.root)
        options.setdefault("on_event", lambda kind, data: self.events.append((kind, data)))
        return Codex(options.pop("cwd", self.cwd), executable=self.peer, **options)

    def wire(self):
        return [json.loads(s) for s in (self.root / "wire").read_text().splitlines()]

    def params(self, method):
        return [o["params"] for o in self.wire() if o.get("method") == method]

    def agents(self, model, source="problem"):
        db = Journal.new(self.root.resolve())
        config = dict(
            owner="llm",
            codex=str(self.peer),
            timeout=5,
            max_agents=4,
            max_turns=30,
            model=model,
            input=source,
        )
        db.init(SimpleNamespace(goal="root"), "source", config)
        agents = Agents(db, None, config)
        self.addCleanup(agents.close)
        return agents

    def test_doctor_is_one_isolated_metered_turn_per_diagnosis(self):
        agents = self.agents("gpt-6.3-astra")
        db = agents.db
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=json_set(config,'$.max_turns',2)")
        with self.assertRaises(RunError):
            agents.diagnose("x", {"allowed": ["accept"]})
        evidence = {"allowed": ["defer", "stop"], "error": "A" * 30000}
        for _ in range(2):
            self.assertEqual(agents.diagnose("x", evidence), dict(decision="defer", message="先完成未决依赖"))
            self.assertNotIn("doctor:x", agents.clients)
        with self.assertRaises(BudgetExhausted):
            agents.diagnose("x", evidence)
        self.assertEqual(db.info()["config"]["charged_turns"], 2)
        turns = self.params("turn/start")
        self.assertEqual(len(turns), 2)
        self.assertNotEqual(turns[0]["threadId"], turns[1]["threadId"])
        self.assertFalse(self.params("thread/resume"))
        for turn in turns:
            self.assertEqual(turn["effort"], "high")
            self.assertLess(len(turn["input"][0]["text"]), 14000)
            schema = turn["outputSchema"]
            self.assertEqual(schema["properties"]["decision"]["enum"], evidence["allowed"])
            self.assertFalse(schema["additionalProperties"])
        requests = [e for e in db.events() if e["kind"] == "model_request"]
        self.assertEqual(
            [(e["agent"], e["data"]["role"], e["data"]["task_id"]) for e in requests],
            [("doctor:x", "doctor", "diagnose:x")] * 2,
        )

    def test_doctor_retries_only_an_unanswered_cross_sleep_call(self):
        agents = self.agents("gpt-6.3-astra")
        answer = dict(decision="stop", message="inspect")
        with (
            patch.object(agents, "_turn", side_effect=[CodexTimeout("timeout"), answer]) as turn,
            patch("tenon_runtime.runtime._suspend_total", side_effect=[0, 4, 4]),
            patch.object(agents, "_backoff") as delay,
        ):
            self.assertEqual(agents.diagnose("x", {}), answer)
            self.assertEqual(turn.call_count, 2)
            delay.assert_called_once_with(3, False)
        self.assertEqual(agents.db.info()["config"]["charged_turns"], 2)

    def test_doctor_wake_retry_is_bounded_and_plain_timeout_is_not_retried(self):
        agents = self.agents("gpt-6.3-astra")
        for samples, count in (([0, 0], 1), ([0, 2, 2, 4], 2)):
            with (
                patch.object(agents, "_turn", side_effect=CodexTimeout("timeout")) as turn,
                patch("tenon_runtime.runtime._suspend_total", side_effect=samples),
                patch.object(agents, "_backoff"),
                self.assertRaises(CodexTimeout),
            ):
                agents.diagnose("x", {})
            self.assertEqual(turn.call_count, count)

    def test_doctor_invalid_advice_cannot_trigger_an_automatic_model_retry(self):
        agents = self.agents("gpt-6.3-astra")
        with self.assertRaises(CodexError):
            agents.diagnose("x", {"allowed": ["stop"]})
        self.assertEqual(len(self.params("turn/start")), 1)
        self.assertEqual(agents.db.info()["config"]["charged_turns"], 1)
        self.assertNotIn("doctor:x", agents.clients)

    def test_doctor_respects_shared_model_outages(self):
        agents = self.agents("gpt-6.3-astra")
        with patch.object(Codex, "turn", side_effect=CodexError("limit", "usage_limit")) as turn:
            with self.assertRaises(CodexError):
                agents.diagnose("x", {})
            self.assertEqual(agents.outage, "usage_limit")
            with self.assertRaises(CodexError):
                agents.turn("director", "plan", ("test", SCHEMA))
            turn.assert_called_once()
        self.assertEqual(agents.db.info()["config"]["charged_turns"], 1)

    def test_project_prompt_policy_preserves_the_serialized_content(self):
        payload = '原文："用中文回答"'
        for locale, heading in (("en", "Use English for project prose"), ("zh-CN", "项目的目标名称")):
            with self.subTest(locale=locale):
                agents = self.agents("custom")
                agents.config["language"] = locale
                with agents.db.lock():
                    agents.db.start()
                    agents.db.state("running")
                    response = agents.turn("director", "plan", (payload, SCHEMA))
                self.assertIn(heading, response["reply"])
                self.assertTrue(response["reply"].endswith(payload))

    def test_owner_stream_is_scoped_to_this_turn_and_never_enters_events(self):
        agents = self.agents("custom")
        db = agents.db
        schema = {
            "type": "object",
            "properties": {
                "message": {"type": "string"},
                "action": {"type": "object", "properties": {"message": {"type": "string"}}},
            },
        }
        original = agents._preview
        frames = []

        def inspect(**data):
            original(**data)
            if data:
                frames.append(owner_activity(self.root.resolve(), db.id))

        with db.lock(), patch.object(agents, "_preview", side_effect=inspect):
            db.start()
            db.state("running")
            message_id = db.send("咨询")
            for task in ("steering", "chat"):
                frames.clear()
                messages = db.messages() if task == "steering" else None
                reply = agents.turn(
                    "owner", task, ("owner-stream", schema), messages=messages, chat=task == "chat"
                )
                self.assertEqual([f["status"] for f in frames], ["thinking", "streaming", "streaming"])
                self.assertEqual([f["text"] for f in frames], ["", "第", "第一\n**行**"])
                self.assertEqual(frames[-1]["ids"], [message_id] if messages else [])
                self.assertEqual(reply["message"], frames[-1]["text"])
                self.assertFalse((db.path / "owner-live.json").exists())
                if messages:
                    db.reply(messages, "收到", agent="owner")
                    db.state("paused")
        self.assertNotIn("TEST_SECRET", str(db.events()))
        self.assertNotIn("第一", str(db.events()))

    def test_cli_default_role_policy_matches_wire_and_journal(self):
        model = parser().parse_args(["start", "--problem", "test"]).model
        self.assertEqual(model, "gpt-6.3-astra")
        agents = self.agents(model)
        request = ("hello", SCHEMA)
        agents.turn("owner", "intake", request)
        agents.turn("director", "plan", request)
        agents.turn("director:branch", "plan", request, complex_plan=True)
        agents.turn("director", "conflict", request)
        agents.turn("director", "plan", request)
        agents.turn("owner", "steering", request)
        agents.turn("owner", "delivery", request)
        agents.turn("owner", "chat", request, chat=True)
        self.agents(model, "paper").turn("owner", "intake", request)
        wire = [(p["model"], p["effort"]) for p in self.params("turn/start")]
        self.assertEqual(
            wire,
            [
                (model, level)
                for level in ("low", "medium", "high", "high", "medium", "medium", "low", "low", "medium")
            ],
        )
        logged = [e["data"] for e in agents.db.events() if e["kind"] in ("model_request", "chat_request")]
        self.assertEqual([(d["model"], d["effort"]) for d in logged], wire[:-1])

    def test_default_prover_delays_escalation_one_rejection_and_keeps_thread_on_restart(self):
        agents = self.agents("gpt-6.3-astra")
        db = agents.db
        for state in ("superseded", "rejected", "rejected", "rejected", "rejected", "accepted"):
            (job,) = db.assign([dict(goal="a", agent="prover:a", workspace="main", instruction="test")])
            with agents.proof_session("prover:a"):
                agents.turn("prover:a", "a", ("first", SCHEMA), proving=True)
                agents.turn("prover:a", "a", ("second", SCHEMA), proving=True)
            db.job(job, state)
            agents = Agents(db, None, db.info()["config"])
            self.addCleanup(agents.close)
        agents.turn("prover:b", "b", ("other", SCHEMA), proving=True)
        turns = self.params("turn/start")
        self.assertEqual(
            [p["effort"] for p in turns],
            [e for level in ("medium", "medium", "medium", "high", "xhigh", "max") for e in (level, level)]
            + ["medium"],
        )
        self.assertEqual(len({p["threadId"] for p in turns[:-1]}), 1)
        self.assertNotEqual(turns[-1]["threadId"], turns[0]["threadId"])

    def test_custom_and_historical_models_keep_cli_effort(self):
        model = parser().parse_args(["start", "--model", "custom"]).model
        self.assertEqual(model, "custom")
        for selected in (model, None):
            agents = self.agents(selected)
            agents.turn("director", "conflict", ("test", SCHEMA))
            request = next(e["data"] for e in agents.db.events() if e["kind"] == "model_request")
            self.assertEqual(request["model"], selected)
            self.assertIsNone(request["effort"])
        custom, inherited = self.params("turn/start")
        self.assertEqual(custom["model"], model)
        self.assertNotIn("model", inherited)
        self.assertNotIn("effort", custom)
        self.assertNotIn("effort", inherited)

    @patch(
        "tenon_runtime.role_models._choices",
        return_value=("new-owner", "new-planner", "new-prover", "new-doctor"),
    )
    def test_role_changes_reopen_durable_thread_and_match_admission_log(self, _):
        from tenon_runtime import role_models

        agents = self.agents("gpt-6.3-astra")
        request = ("hello", SCHEMA)

        def edit(**changes):
            with agents.db.connect(write=True) as db:
                config = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
                current = role_models.snapshot(config, editable=True)
                role_models.save(db, config, current, changes)

        agents.turn("owner", "intake", request)
        edit(owner="new-owner", manager="new-planner", prover="new-prover")
        agents.turn("owner", "chat", request, chat=True)
        agents.turn("director", "plan", request)
        agents.turn("director:branch", "plan", request)
        agents.turn("prover:a", "a", request, proving=True)
        edit(owner=None)
        agents.turn("owner", "delivery", request)
        agents.diagnose("a", {})
        edit(doctor="new-doctor")
        agents.diagnose("a", {})
        wire = self.params("turn/start")
        self.assertEqual(wire[0]["threadId"], wire[1]["threadId"])
        self.assertNotEqual(wire[0]["threadId"], wire[5]["threadId"])
        self.assertTrue(any(p.get("ephemeral") for p in self.params("thread/start")))
        actual = [(p["model"], p.get("effort")) for p in wire]
        self.assertEqual(
            actual,
            [
                ("gpt-6.3-astra", "low"),
                ("new-owner", None),
                ("new-planner", None),
                ("new-planner", None),
                ("new-prover", None),
                ("gpt-6.3-astra", "low"),
                ("gpt-6.3-astra", "high"),
                ("new-doctor", None),
            ],
        )
        logged = [e["data"] for e in agents.db.events() if e["kind"] in ("model_request", "chat_request")]
        self.assertEqual([(d["model"], d["effort"]) for d in logged], actual)

    def test_explicit_threads_reuse_and_resume(self):
        with patch.dict(os.environ, CODEX_THREAD_ID="parent", CODEX_MCP_PARENT_PID="99"):
            with self.client() as worker:
                tid, data = worker.turn("early", SCHEMA)
                self.assertEqual(data, {"reply": "early"})
                self.assertEqual(worker.turn("第二条", SCHEMA, thread_id=tid), (tid, {"reply": "第二条"}))
                self.assertNotEqual(worker.turn("fresh", SCHEMA)[0], tid)
            with self.client(model="chosen") as worker:
                self.assertEqual(worker.turn("resume", SCHEMA, thread_id=tid)[0], tid)
        self.assertEqual(len(self.params("thread/start")), 2)
        self.assertNotIn("model", self.params("thread/start")[0])
        (resumed,) = self.params("thread/resume")
        self.assertTrue(resumed["excludeTurns"])
        self.assertEqual(resumed["threadId"], tid)
        self.assertEqual(resumed["model"], "chosen")
        self.assertNotIn("history", resumed)
        self.assertNotIn("path", resumed)
        self.assertEqual(self.events[0], ("thread_started", {"thread_id": tid}))
        self.assertIn(("thread_resumed", {"thread_id": tid}), self.events)
        self.assertNotIn("TEST_SECRET", str(self.events))
        self.assertTrue(all("thread_id" in data for _, data in self.events))
        for launch in [x for x in self.wire() if "argv" in x]:
            self.assertEqual(launch["argv"][:3], ["app-server", "--listen", "stdio://"])
            self.assertNotIn("--last", launch["argv"])
            self.assertIn("multi_agent=false", " ".join(launch["argv"]))
            self.assertLessEqual(set(launch["inherited"]), {"CODEX_HOME"})
        for p in self.params("thread/start") + [resumed]:
            self.assertEqual(p["config"]["mcp_servers"], {"private": {"enabled": False}})
            self.assertEqual(p["sandbox"], "read-only")
        for p in self.params("turn/start"):
            self.assertEqual(p["environments"], [])
            self.assertEqual(p["outputSchema"], SCHEMA)
            self.assertNotIn("parentTurnId", p)
        self.assertEqual([x["mode"] for x in self.params("thread/memoryMode/set")], ["disabled"] * 3)

    def test_image_only_attached_to_requested_turn(self):
        image = "data:image/png;base64,QUJD"
        with self.client() as worker:
            tid, _ = worker.turn("image", SCHEMA, images=[image])
            worker.turn("followup", SCHEMA, thread_id=tid)
        first, second = self.params("turn/start")
        self.assertEqual(first["input"][1:], [{"type": "image", "url": image}])
        self.assertEqual(len(second["input"]), 1)

    def test_web_search_is_ephemeral_and_never_enabled_for_regular_turns(self):
        observed = []
        with self.client() as worker, self.assertRaises(CodexError):
            worker.turn("web", SCHEMA)
        with self.client(on_search=observed.append) as worker:
            with self.assertRaises(CodexError):
                worker.turn("web", SCHEMA, images=["private"])
            tid, _ = worker.turn("web", SCHEMA)
            with self.assertRaises(CodexError):
                worker.turn("web", SCHEMA, thread_id=tid)
            with self.assertRaises(CodexError):
                worker.turn("tool", SCHEMA)
        self.assertEqual(len(observed), 1)
        self.assertNotIn("TEST_SECRET", str(self.events))
        regular, web, again = self.params("thread/start")
        self.assertFalse(regular["ephemeral"])
        self.assertTrue(web["ephemeral"] and again["ephemeral"])
        self.assertIn('web_search="disabled"', self.wire()[0]["argv"])
        self.assertFalse(self.params("thread/resume"))
        self.assertEqual(len(self.params("thread/memoryMode/set")), 1)
        self.assertEqual(web["config"]["mcp_servers"], {"private": {"enabled": False}})
        self.assertFalse(self.params("turn/start")[1]["sandboxPolicy"]["networkAccess"])

    def test_informational_context_items_are_ignored(self):
        with self.client() as worker:
            _, result = worker.turn("context", SCHEMA)
        self.assertEqual(result["reply"], "context accepted")
        self.assertNotIn("TEST_SECRET", str(self.events))

    def test_branch_rejects_untrusted_actions_retries_once_in_fresh_ephemeral_thread(self):
        for msg in ("proposal", "collab", "subAgentActivity", "functionCallOutput"):
            agents = self.agents("custom")
            data = agents.turn("director:goal", "plan", (msg, SCHEMA), refresh=lambda: ("checkpoint", SCHEMA))
            self.assertIn("checkpoint", data["reply"])
            self.assertEqual(agents.db.info()["config"]["charged_turns"], 2)
            self.assertFalse(agents.outage)
            self.assertTrue(self.params("thread/start")[-1]["isolatedDynamicTools"])
            self.assertTrue(self.params("thread/start")[-1]["ephemeral"])
            self.assertFalse(self.params("thread/resume"))
            self.assertEqual(sum(e["kind"] == "thread_reset" for e in agents.db.events()), 1)
            self.assertNotIn("TEST_SECRET", str(agents.db.events()))
            self.assertEqual(agents.turn("director:other", "plan", ("ok", SCHEMA))["reply"], "ok")

    def test_owner_draft_assignment_then_poll_is_rejected_and_repaired_once(self):
        for status in ("verify.status", "plan.next", "log.query", "delivery.show"):
            agents = self.agents("custom")
            data = agents.turn(
                "owner", "intake", ("handoff " + status, SCHEMA), refresh=lambda: ("retry", SCHEMA)
            )
            self.assertIn("retry", data["reply"])
            events = agents.db.events()
            retries = [e["data"]["category"] for e in events if e["kind"] == "model_retry"]
            self.assertEqual(retries, ["unsubmitted_action"])
            self.assertTrue(self.params("thread/start")[-1]["ephemeral"])
            self.assertFalse(agents.outage)
            self.assertEqual(agents.db.info()["config"]["charged_turns"], 2)
            self.assertNotIn("TEST_SECRET", str(events))

    def test_unknown_item_does_not_retry_or_trigger_global_outage(self):
        agents = self.agents("custom")
        with self.assertRaises(CodexError) as caught:
            agents.turn("director:goal", "plan", ("unknown-item", SCHEMA))
        self.assertFalse(agents.outage)
        self.assertEqual(caught.exception.category, "unsupported_item")
        self.assertEqual(agents.db.info()["config"]["charged_turns"], 1)
        self.assertNotIn("TEST_SECRET", str(agents.db.events()))

    def test_unsupported_response_item_has_recoverable_protocol_category(self):
        with self.client() as worker, self.assertRaises(CodexError) as caught:
            worker.turn("tool", SCHEMA)
        self.assertEqual(caught.exception.category, "tool_violation")
        self.assertEqual(caught.exception.diagnostic, "response_item:commandExecution")
        self.assertNotIn("TEST_SECRET", str(caught.exception))

    def test_unavailable_web_search_fails_before_turn(self):
        self.mode.write_text("offline")
        with self.client(on_search=lambda item: None) as worker, self.assertRaises(CodexError) as error:
            worker.turn("web", SCHEMA)
        self.assertEqual(error.exception.category, "search_unavailable")
        self.assertFalse(self.params("turn/start"))

    def test_foreign_and_missing_thread_rejected_without_fallback(self):
        with self.client() as worker:
            tid = worker.turn("first", SCHEMA)[0]
        with self.client(cwd=self.root) as worker:
            for wrong in (tid, "missing", "", "gone"):
                with self.assertRaises(CodexError) as caught:
                    worker.turn("blocked", SCHEMA, thread_id=wrong)
                self.assertNotIn("TEST_SECRET", str(caught.exception))
            with patch.dict(os.environ, CODEX_THREAD_ID=tid), self.assertRaises(CodexError):
                worker.turn("blocked", SCHEMA, thread_id=tid)
        self.assertEqual(len(self.params("thread/start")), 1)
        self.assertEqual(len(self.params("turn/start")), 1)
        self.assertFalse(self.params("thread/resume"))
        self.assertEqual(
            [data for kind, data in self.events if kind == "request_rejected"],
            [dict(thread_id="gone", category="thread_missing", local=True)],
        )

    def test_missing_thread_provenance_requires_update_before_sending(self):
        with self.client() as worker:
            tid = worker.turn("initial", SCHEMA)[0]
        self.mode.write_text("legacy")
        for existing in (None, tid):
            with self.subTest(existing=existing), self.client() as worker:
                with self.assertRaises(CodexError) as caught:
                    worker.turn("blocked", SCHEMA, thread_id=existing)
                self.assertEqual(caught.exception.category, "unsupported_protocol")
        self.assertEqual(len(self.params("turn/start")), 1)
        self.assertFalse(self.params("thread/resume"))
        self.assertEqual(
            [data for kind, data in self.events if kind == "request_rejected"],
            [
                dict(thread_id=existing, category="unsupported_protocol", local=True)
                for existing in (None, tid)
            ],
        )

    def test_only_protocol_failures_before_turn_start_are_local(self):
        for method in ("initialize", "turn/start"):
            self.mode.write_text("unsupported_" + method)
            self.events.clear()
            with self.subTest(method=method), self.client() as worker:
                with self.assertRaises(CodexError) as caught:
                    worker.turn("blocked", SCHEMA)
                self.assertEqual(caught.exception.category, "unsupported_protocol")
                self.assertNotIn("TEST_SECRET", str(caught.exception))
                self.assertEqual(
                    [kind for kind, _ in self.events if kind == "request_rejected"],
                    ["request_rejected"] if method == "initialize" else [],
                )
        self.assertEqual(len(self.params("turn/start")), 1)

    def test_preflight_fails_closed(self):
        for mode in ("agents", "parent", "mcp"):
            with self.subTest(mode=mode), self.client() as worker:
                self.mode.write_text(mode)
                with self.assertRaises(CodexError):
                    worker.turn("blocked", SCHEMA)
        self.assertFalse(self.params("turn/start"))

    def test_resume_rejects_other_roots(self):
        with self.client() as worker:
            tid = worker.turn("initial", SCHEMA)[0]
        self.mode.write_text("extra")
        with self.client() as worker, self.assertRaises(CodexError):
            worker.turn("blocked", SCHEMA, thread_id=tid)
        self.assertEqual(len(self.params("turn/start")), 1)

    def test_cancel_interrupts_and_allows_explicit_recovery(self):
        stop = threading.Event()

        def event(kind, data):
            self.events.append((kind, data))
            if kind == "turn_started":
                stop.set()

        with self.client(on_event=event) as worker:
            with self.assertRaises(CodexCancelled):
                worker.turn("wait", SCHEMA, cancel=stop)
            tid = self.events[0][1]["thread_id"]
            self.assertEqual(worker.turn("retry", SCHEMA, thread_id=tid)[0], tid)
        self.assertEqual(self.params("turn/interrupt"), [{"threadId": tid, "turnId": "A1"}])

    def test_timeout_and_steer(self):
        messages = deque(["continue"])
        with self.client() as worker:
            tid, data = worker.turn("steer", SCHEMA, steer=lambda: messages.popleft() if messages else None)
            self.assertEqual(data["reply"], "continue")
            self.assertEqual(self.params("turn/steer")[0]["expectedTurnId"], "A1")
            worker.timeout = 0.15
            with self.assertRaises(CodexTimeout):
                worker.turn("wait", SCHEMA, thread_id=tid)
        self.assertEqual(self.params("turn/interrupt")[0]["turnId"], "A2")

    def test_reject_tools_and_server_requests(self):
        denied = {
            "item/commandExecution/requestApproval": {"decision": "cancel"},
            "item/permissions/requestApproval": {"permissions": {}, "scope": "turn"},
            "mcpServer/elicitation/request": {"action": "cancel"},
            "item/tool/call": {"success": False, "contentItems": []},
        }
        for method, expected in denied.items():
            with self.subTest(method=method), self.client() as worker:
                with self.assertRaises(CodexError):
                    worker.turn("request " + method, SCHEMA)
                reply = [x for x in self.wire() if x.get("id") == "op"][-1]
                self.assertEqual(reply["result"], expected)
        self.assertNotIn("TEST_SECRET", str(self.events))

    def test_invalid_result_and_transport_failure_are_safe(self):
        with self.client() as worker:
            for prompt in ("invalid", "array", "bad-schema", "failed", "tool", "crash"):
                with self.subTest(prompt=prompt), self.assertRaises(CodexError) as caught:
                    worker.turn(prompt, SCHEMA)
                self.assertNotIn("TEST_SECRET", str(caught.exception))
        self.assertNotIn("TEST_SECRET", str(self.events))

    def test_failures_expose_only_whitelisted_categories(self):
        failures = [
            ("rpc", "invalid_request"),
            ('fail "modelNotFound"', "model_unavailable"),
            ('fail "usageLimitExceeded"', "usage_limit"),
            ('fail {"httpConnectionFailed":{"httpStatusCode":401}}', "authentication"),
            ('fail {"httpConnectionFailed":{"httpStatusCode":429}}', "rate_limit"),
            ('fail {"responseStreamDisconnected":{}}', "api_connection"),
            ('fail "TEST_SECRET"', "unknown"),
        ]
        with self.client() as worker:
            for prompt, category in failures:
                with self.subTest(category=category), self.assertRaises(CodexError) as caught:
                    worker.turn(prompt, SCHEMA)
                self.assertEqual(caught.exception.category, category)
                self.assertNotIn("TEST_SECRET", str(caught.exception))
