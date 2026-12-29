"""Lifecycle, isolation and end-to-end checks. No real AI calls or user home."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime.proof import ProofProject
from tenon_runtime.runtime import assignments, launch
from tenon_runtime.state import Journal, RunError, run_ids


if __package__:
    from .peer_script import PREAMBLE
else:
    from peer_script import PREAMBLE


CLI = Path(__file__).resolve().parents[1] / "bin" / "tenon"

# A local, deterministic stdio peer exercises the actual detached process,
# protocol validation and database. All proof verdicts still come from Lean.
PEER = r"""
import json
from pathlib import Path
import sys
from uuid import uuid4

cwd = Path.cwd()
def emit(**obj):
    print(json.dumps(obj), flush=True)

for line in sys.stdin:
    m = json.loads(line)
    if "id" not in m:
        continue
    name, args = m["method"], m.get("params", {})
    result = {}
    if name == "initialize":
        origin = args["clientInfo"]["name"]
    elif name == "config/read":
        result = {"config": {}}
    elif name in ("thread/start", "thread/resume", "thread/read"):
        if name == "thread/start":
            tid = str(uuid4())
            (cwd / "id").write_text(tid)
        else:
            tid = (cwd / "id").read_text()
            assert tid == args["threadId"]
        result = {"thread": {"id": tid, "originator": origin, "status": {"type": "idle"}},
                  "sandbox": {"type": "readOnly"}, "approvalPolicy": "never"}
    elif name == "mcpServerStatus/list":
        result = {"data": []}
    elif name == "turn/start":
        uid = str(uuid4())
        emit(id=m["id"], result={"turn":{"id":uid}})
        prompt = args["input"][0]["text"]
        fields = args["outputSchema"]["properties"]
        with (cwd / "inputs").open("a") as f:
            print(json.dumps(prompt, ensure_ascii=False), file=f)
        if "HOLD_TURN" in prompt:
            continue
        if "action" in fields:
            if "QUESTION" in prompt and "approved" not in prompt and "rejected" not in prompt:
                val = {"message":"需要确认路径", "action":{"kind":"decision"}}
            else:
                assert "agent" not in fields["action"]["anyOf"][0]["properties"]["jobs"]["items"]["properties"]
                task = "TOOLS" if "USE_TOOLS" in prompt else "用定义等式。"
                job = {"goal":"nat", "instruction":task}
                val = {"message":"已安排", "action":{"kind":"dispatch","jobs":[job]}}
        elif "proof" in fields:
            # The native thread receives its assignment only on a full snapshot.
            counter = cwd / ("step-" + tid)
            if '"assignment":"TOOLS"' in prompt or counter.exists():
                sequence = [{"kind":"proof.edit","proof":"exact Nat.succ"},
                            {"kind":"lean.check"}, {"kind":"proof.edit","proof":"rfl"},
                            {"kind":"lean.goals","line":0,"column":0}, {"kind":"lean.check"},
                            {"kind":"proof.submit"}]
                step = int(counter.read_text()) if counter.exists() else 0
                counter.write_text(str(step+1))
                if step == 2:
                    assert '"ok":false' in prompt
                if step == 5:
                    assert '"ok":true' in prompt and '"reused":true' in prompt
                proof = sequence[step]
            else:
                proof = "rfl" if "Nat.succ" in prompt else "exact Nat.succ"
            val = {"proof":proof,"message":"候选已准备"}
        else:
            val = {"message":"仅回答本轮问题"}
        item = {"type":"agentMessage","phase":"final_answer","text":json.dumps(val)}
        emit(method="turn/completed", params={"threadId":tid, "turn":{
            "id":uid,"status":"completed","items":[item]}})
        continue
    emit(id=m["id"], result=result)
"""


class RuntimeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="tenon runtime ")
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name).resolve()
        self.home = self.folder / "home"
        self.feedback_home = "local"
        self.case = self.folder / "case"
        prepare("nat", self.case)
        self.peer = self.folder / "peer"
        self.peer.write_text(PREAMBLE + PEER)
        self.peer.chmod(0o700)

    def cli(self, *argv, code=0):
        cmd = [sys.executable, str(CLI), "--json", "--home", str(self.home), *map(str, argv)]
        result = subprocess.run(
            cmd,
            cwd=self.folder,
            text=True,
            capture_output=True,
            timeout=90,
            env=dict(os.environ, TENON_FEEDBACK_HOME=self.feedback_home),
        )
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        return json.loads(result.stdout if result.stdout else result.stderr)

    def start(self, *extra):
        row = self.cli("start", "--codex", self.peer, "--case", self.case, "--paused", *extra)
        return Journal.select(self.home, row["id"])

    def test_independent_runs_and_no_implicit_latest(self):
        first = self.start()
        self.cli("send", "private-1")
        self.assertEqual(self.cli("chat", "ask")["message"], "仅回答本轮问题")
        (first.project / "main" / "Extra.lean").write_text("private-1")
        second = self.start()
        self.assertNotEqual(first.id, second.id)
        self.assertEqual(len(run_ids(self.home)), 2)
        self.assertEqual(second.messages(), [])
        self.assertEqual(second.agents(), [])
        self.assertFalse((second.project / "main" / "Extra.lean").exists())
        self.assertIn("--run", self.cli("resume", code=2)["error"])
        self.cli("chat", "--run", second.id, "ask")
        self.assertNotEqual(first.agents()[0]["thread_id"], second.agents()[0]["thread_id"])
        self.assertNotIn("private-1", (second.path / "sessions/manager/inputs").read_text())
        self.assertEqual(self.cli("stop", "--run", second.id)["state"], "stopped")
        self.assertIn("结束", self.cli("resume", "--run", second.id, code=2)["error"])

    def test_detached_verifier_limits_environment(self):
        db = self.start()
        with (
            patch.dict(os.environ, TENON_ELASTIC_EDITORS="1", TENON_TOKEN_FILE="private"),
            patch("tenon_runtime.runtime.subprocess.Popen") as spawn,
        ):
            launch(db)
        env = spawn.call_args.kwargs["env"]
        self.assertNotIn("TENON_ELASTIC_EDITORS", env)
        self.assertNotIn("TENON_TOKEN_FILE", env)

    def test_single_writer_and_abandoned_supervisor(self):
        db = self.start()
        with db.lock():
            db.start()
            self.assertTrue(db.owned())
            self.assertIn("操作者", self.cli("resume", code=2)["error"])
        self.assertEqual(self.cli("status")["state"], "interrupted")
        self.assertEqual(self.cli("stop")["state"], "stopped")

    def test_role_limit_and_workspace_conflicts(self):
        contexts = {name: {"target": {"workspace": "A"}} for name in ("first", "second")}
        slots = ["worker-1", "worker-2"]

        def job(actor, key):
            return dict(agent=actor, goal=key, instruction="prove")

        first = job(slots[0], "first")
        self.assertEqual(assignments([first], contexts, slots)[0]["workspace"], "A")
        for items in (
            [],
            [first] * 3,
            [first, first],
            [job("worker-3", "first")],
            [first, job(slots[1], "second")],
            [job(slots[1], "outside")],
        ):
            with self.subTest(items=items), self.assertRaises(RunError):
                assignments(items, contexts, slots)

    def test_decisions_inbox_and_turn_budget(self):
        db = self.start("--max-turns", "1")
        self.cli("send", "QUESTION")
        self.assertEqual(self.cli("resume", "--wait", code=3)["state"], "waiting")
        self.assertEqual(self.cli("messages")[0]["reply"], "需要确认路径")
        self.assertIn("决策", self.cli("resume", code=2)["error"])
        self.assertEqual(self.cli("decisions")[0]["state"], "pending")
        self.cli("reject", "D-001", "--note", "按原路")
        self.assertIn("没有", self.cli("approve", "1", code=2)["error"])
        self.assertEqual(self.cli("resume", "--wait", code=3)["state"], "paused")
        self.assertIn("用完", db.info()["detail"])
        self.assertEqual(db.decisions()[0]["state"], "rejected")

    def test_approval_does_not_restart_a_stopped_run(self):
        db = self.start()
        db.decide("是否继续？")
        self.cli("stop")
        self.assertIn("结束", self.cli("approve", "1", "--resume", code=2)["error"])
        self.assertEqual(db.info()["state"], "stopped")

    def test_bare_plan_and_manual_approval(self):
        folder = self.folder / "bare"
        folder.mkdir()
        path = folder / "goal.json"
        body = json.dumps(
            {
                "validation": "lean",
                "root": "nat",
                "goals": {"nat": {"statement": "对 n : Nat，n + 0 = n", "kind": "leaf"}},
            }
        )
        path.write_text(body)
        row = self.cli("start", "--plan", path, "--codex", self.peer, "--paused")
        db = Journal.select(self.home, row["id"])
        self.assertTrue((db.project / "main/lakefile.toml").exists())
        self.assertEqual(path.read_text(), body)
        db.decide("子目标确认")
        self.cli("approve", "D-001", "--note", "同意")
        self.assertEqual(db.decisions()[0]["state"], "approved")
        self.assertEqual(db.info()["state"], "paused")

    def test_paper_is_local_and_bounded(self):
        from tenon_runtime.protocol import paper_context

        source = self.folder / "article.tex"
        source.write_text("first\n" + "inner\n" * 250 + "last")
        row = self.cli("start", "--paper", source, "--codex", self.peer, "--paused")
        db = Journal.select(self.home, row["id"])
        local = db.path / "input/paper.tex"
        source.write_text("changed")
        self.assertEqual(paper_context(local, 252, 252)["excerpt"], [[252, "last"]])
        self.assertNotIn("last", str(paper_context(local)))
        for bounds in ((0, 1), (1, 181), (1, 253), (20, 10)):
            with self.assertRaises(RunError):
                paper_context(local, *bounds)

    def test_pause_and_stop_while_model_busy(self):
        db = self.start()
        self.cli("send", "HOLD_TURN")
        for cmd in ("pause", "stop"):
            before = len([e for e in db.events() if e["kind"] == "turn_started"])
            self.cli("resume")
            deadline = time.monotonic() + 8
            while len([e for e in db.events() if e["kind"] == "turn_started"]) == before:
                if time.monotonic() > deadline:
                    self.fail(db.info())
                time.sleep(0.03)
            self.assertIn("manager", self.cli("status")["activity"])
            row = self.cli(cmd, "--wait")
            self.assertEqual(row["state"], "paused" if cmd == "pause" else "stopped")
        self.assertEqual(len(db.agents()), 1)
        self.assertTrue(any(e["kind"] == "thread_resumed" for e in db.events()))
        self.assertFalse(db.pending())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_background_cache_across_detached_runs(self):
        cfg = self.case / "case.json"
        data = json.loads(cfg.read_text())
        target = data["targets"]["nat"]
        target.update(build=["Demo.Base"], header=target["header"].replace("import Init", "import Demo.Base"))
        cfg.write_text(json.dumps(data))
        (self.case / "main/Demo").mkdir()
        (self.case / "main/Demo/Base.lean").write_text("import Init\n")
        with patch.dict(os.environ):
            for key in ("ELAN_TOOLCHAIN", "LEAN_SYSROOT", "TENON_BACKGROUND_CACHE"):
                os.environ.pop(key, None)
            for expected in ("miss", "hit", "skip"):
                if expected == "skip":
                    os.environ["TENON_BACKGROUND_CACHE"] = "0"
                db = self.start()
                self.assertEqual(self.cli("resume", "--run", db.id, "--wait")["state"], "completed")
                [build] = self.cli("review", "--run", db.id)["background_builds"]
                self.assertEqual(build["cache"], expected)
                self.assertIn("Lean 背景构建", (db.path / "review.md").read_text())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_detached_retry_and_completion(self):
        self.feedback_home = str(self.folder / "shared")
        db = self.start("--max-agents", "1", "--evaluate-on-completion")
        self.cli("resume")
        result = self.cli("wait")
        self.assertEqual(result["state"], "completed")
        metrics = self.cli("feedback", "report", "--run", db.id)["metrics"]
        self.assertTrue((self.folder / "shared/feedback/history.sqlite3").exists())
        self.assertFalse((self.home / "feedback").exists())
        self.assertTrue(metrics["accepted"])
        self.assertEqual(metrics["state"], "completed")
        self.assertEqual(metrics["job_counts"], {"accepted": 1, "rejected": 1})
        review = self.cli("review")
        self.assertEqual(review["counts"], {"accepted": 1, "rejected": 1})
        self.assertEqual({a["name"] for a in db.agents()}, {"prover:nat"})
        initial = next(e["data"] for e in db.events() if e["kind"] == "assigned")
        self.assertEqual(
            (initial["actor_type"], initial["actor"], initial["channel"]),
            ("system", "system:scheduler", "runtime"),
        )
        self.assertEqual(review["peak_agents"], 1)
        self.assertIn("rfl", (db.project / "main/Demo/Main.lean").read_text())
        self.assertIn("accepted", (db.path / "review.md").read_text())
        self.assertFalse((self.case / "main/.tenon").exists())
        self.assertFalse((self.case / "main/Demo/Main.lean").exists())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_model_tool_loop_repairs_draft_and_keeps_roles_separate(self):
        db = self.start("--max-agents", "1")
        self.cli("send", "USE_TOOLS")
        self.assertEqual(self.cli("resume", "--wait")["state"], "completed")
        rows = self.cli("log", "query")
        self.assertEqual([r["ok"] for r in rows if r["tool"] == "lean.check"], [False, True])
        handoffs = [e["data"] for e in db.events() if e["kind"] == "checked_handoff"]
        self.assertEqual([(d["goal"], d["actor"]) for d in handoffs], [("nat", "system:scheduler")])
        self.assertEqual({r["role"] for r in rows if r["actor_type"] == "llm"}, {"manager", "prover"})
        self.assertEqual(
            [(r["role"], r["channel"]) for r in rows if r["tool"] == "verify.run"], [("verifier", "runtime")]
        )
        self.assertEqual(self.cli("review")["counts"], {"accepted": 1})
        self.assertIn("prover:nat（llm / prover）", (db.path / "review.md").read_text())
        self.assertFalse(db.pending())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_durable_handoff_after_worker_exit(self):
        db = self.start()
        job = dict(goal="nat", agent="worker-1", workspace="main", instruction="prove")
        db.assign([job])
        row = db.pending()[0]
        db.job(row, "delivered", result={"proof": "rfl", "message": "delivered before exit"})
        db.job(row, "applying")
        self.assertEqual(self.cli("resume", "--wait")["state"], "completed")
        self.assertFalse(db.agents(), "a delivered candidate needs no additional model call")
        self.assertEqual(self.cli("review")["counts"], {"accepted": 1})

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_crash_after_proof_commit_before_acknowledgement(self):
        db = self.start()
        db.assign([dict(goal="nat", agent="worker-1", workspace="main", instruction="prove")])
        row = db.pending()[0]
        db.job(row, "applying", result={"proof": "rfl", "message": "stored"})
        ProofProject.open(db.project).submit("nat", "rfl")
        self.assertEqual(self.cli("resume", "--wait")["state"], "completed")
        self.assertFalse(db.agents())
        nodes = json.loads((db.project / "main/.tenon/nodes.json").read_text())
        self.assertEqual(len(nodes), 1)
        self.assertEqual(self.cli("review")["counts"], {"accepted": 1})

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_required_review_remains_pending(self):
        plan = self.case / "plan.json"
        data = json.loads(plan.read_text())
        data["validation"] = "reviewed"
        plan.write_text(json.dumps(data))
        db = self.start()
        db.assign([dict(goal="nat", agent="worker-1", workspace="main", instruction="proof")])
        db.job(db.pending()[0], "delivered", result={"proof": "rfl", "message": "stored"})
        self.assertEqual(self.cli("resume", "--wait", code=3)["state"], "paused")
        self.assertEqual(self.cli("review")["counts"], {"awaiting_review": 1})
        self.assertEqual(db.info()["progress"]["state"], "review")
