"""Acquisition uses the signed role and task. No remote service or model is needed."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.codex import _matches
from tenon_runtime.parallel import ToolQueue
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import manager_request, new_input, owner_request, proof_request
from tenon_runtime.session import Session
from tenon_runtime.state import Journal, RunError, encode


class ReferenceRoleTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Journal.new(Path(tmp.name).resolve())
        source = new_input(self.db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.project = ProofProject.prepare(source, self.db.project)
        self.config = dict(
            management="layered",
            owner="llm",
            max_agents=4,
            max_turns=12,
            codex="disabled",
            lean_timeout=60,
            plan="plan.json",
        )
        self.db.init(self.project, source, self.config)
        self.project.split("problem", "two claims", [dict(id=k, statement=k) for k in ("a", "b")])

    @patch("tenon_runtime.acquisition.request", return_value=dict(status="queued"))
    def test_manager_acquisition_is_scoped_and_cannot_change_the_plan(self, request):
        before = self.project.plan.read_bytes()
        with Session._internal(self.db, self.project, "manager:a") as manager:
            manager._queue = ToolQueue(1)
            ctx = manager.call("task.context", task="a")
            _, schema = manager_request(
                dict(state="open"), {"a": ctx}, [], [], [], None, "", tools=manager.tools()
            )
            action = dict(kind="reference.acquire", query="WZ1")
            self.assertTrue(_matches(dict(message="fetch", action=action, progress=None), schema))
            self.assertFalse(
                _matches(dict(message="fetch", action=dict(action, task="b"), progress=None), schema)
            )
            reply = manager._model_call("reference.acquire", query="WZ1")
            self.assertEqual(reply["status"], "queued")
            with self.assertRaises(RunError):
                manager.call("reference.acquire", task="b", query="WZ1")
            for bad in ("", "WZ1\nWZ2", "x" * 513):
                with self.assertRaises(RunError):
                    manager.call("reference.acquire", query=bad)
        request.assert_called_once_with(self.db, "WZ1", actor="manager:a", goal="a", defer=True)
        self.assertEqual(before, self.project.plan.read_bytes())
        traces = [
            e["data"]
            for e in self.db.events()
            if e["kind"] == "tool_call" and e["data"]["tool"] == "reference.acquire"
        ]
        self.assertEqual((traces[0]["task"], traces[0]["outcome"]), ("a", "success"))
        self.assertEqual(traces[1]["outcome"], "denied")
        self.assertNotIn("WZ1", encode(traces))

    @patch("tenon_runtime.acquisition.request", return_value=dict(status="ready", id="paper"))
    def test_owner_intake_has_no_task_and_later_turns_omit_the_action(self, request):
        action = dict(kind="reference.acquire", query="WZ2")
        for phase in ("intake", "steering", "escalation"):
            _, schema = owner_request(self.config, {}, None, {}, [], [], None, phase=phase)
            self.assertEqual(_matches(dict(message="lookup", action=action), schema), phase == "intake")
        with Session._internal(self.db, self.project, "owner") as owner:
            self.assertEqual(owner._model_call("reference.acquire", query="WZ2")["id"], "paper")
        request.assert_called_once_with(self.db, "WZ2", actor="owner", goal="", defer=False)

    @patch("tenon_runtime.acquisition.request")
    def test_prover_can_only_request_a_paper_through_manager(self, request):
        (job,) = self.db.assign([dict(goal="a", workspace="main", agent="prover:a", instruction="test")])
        with Session._internal(self.db, self.project, "prover:a", job) as worker:
            _, schema = proof_request({}, job, "", "", tools=worker.tools())
            self.assertFalse(
                _matches(
                    dict(message="", progress=None, proof=dict(kind="reference.acquire", query="WZ2")), schema
                )
            )
            with self.assertRaises(RunError):
                worker._model_call("reference.acquire", query="WZ2")
            self.assertTrue(worker._model_call("task.propose", message="请获取 WZ2")["proposed"])
        for name in ("doctor:a", "system:verifier"):
            with Session._internal(self.db, self.project, name) as session, self.assertRaises(RunError):
                session.call("reference.acquire", query="WZ2")
        with Session.open(self.db.id, home=self.db.home) as owner:
            owner.call("role.grant", name="local", grant="observer")
        with (
            Session.open(self.db.id, home=self.db.home, role="observer") as observer,
            self.assertRaises(RunError),
        ):
            observer.call("reference.acquire", query="WZ2")
        request.assert_not_called()
