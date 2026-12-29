"""A rejected declaration must not narrow the Manager's subject to an identifier."""

import json
from unittest import TestCase
from unittest.mock import patch

from . import test_mode_policy as policy


class RetryInputs(TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def test_rejected_route_reattaches_the_bound_target_without_registering_the_proposal(self):
        sent = []

        def reply(name, task, request, **kwargs):
            sent.append(json.loads(request[0].splitlines()[-1]))
            if len(sent) == 1:
                return dict(
                    message="try",
                    action=dict(
                        kind="route",
                        goal="child",
                        workspace="main",
                        library="Main",
                        children=[
                            dict(
                                id="extra",
                                statement="synthetic",
                                source="",
                                kind="claim",
                                decl="Main.extra",
                                header="",
                            )
                        ],
                    ),
                )
            return dict(message="hold", action=dict(kind="task.block", task="child", reason="test"))

        with (
            patch.object(self.sup.agents, "turn", side_effect=reply),
            patch.object(self.sup, "_rescue", return_value=None),
        ):
            self.sup._direct(self.sup._next(), [dict(id="child", action="prove")], "child")
        self.assertEqual(len(sent), 2)
        before, after = [p["contexts"]["child"] for p in sent]
        self.assertNotIn("plan", sent[1])
        self.assertNotIn("mandate", sent[1])
        self.assertTrue(before["target"]["header"])
        self.assertEqual(after["target"]["header"], before["target"]["header"])
        self.assertEqual(after["task"]["statement"], before["task"]["statement"])
        self.assertEqual(after["planning"][-1]["action"], "route")
        self.assertIn("声明", sent[1]["feedback"])
        self.assertNotIn("extra", self.sup.project.load_plan().goals)
        self.assertNotIn("extra", self.sup.project.targets)

    def test_non_mutating_read_continues_without_replaying_static_inputs(self):
        sent = []

        def reply(name, task, request, **kwargs):
            sent.append(json.loads(request[0].splitlines()[-1]))
            if len(sent) == 1:
                return dict(message="read", action=dict(kind="task.context", task="child"))
            return dict(message="hold", action=dict(kind="task.block", task="child", reason="test"))

        with (
            patch.object(self.sup.agents, "turn", side_effect=reply),
            patch.object(self.sup, "_rescue", return_value=None),
        ):
            self.sup._direct(self.sup._next(), [dict(id="child", action="prove")], "child")
        self.assertEqual(len(sent), 2)
        self.assertEqual(sent[1]["feedback"]["tool"], "task.context")
        self.assertNotIn("target", sent[1]["contexts"]["child"])

    def test_new_constant_cannot_enter_a_route_or_publish_siblings(self):
        from tenon_runtime.state import RunError

        before = self.sup.project.plan.read_bytes()

        def claim(key, result):
            return dict(
                id=key,
                statement=key,
                source="",
                kind="claim",
                decl="Main." + key,
                header=f"import Init\ntheorem Main.{key} (n : Nat) : {result} := by",
                hint="",
            )

        for result in ["True", "(( _root_.True ))", "/- result -/ True"]:
            with self.subTest(result=result), self.sup._session("manager:child") as session:
                action = dict(
                    kind="route",
                    goal="child",
                    library="Main",
                    workspace="main",
                    decl="",
                    header="",
                    children=[claim("first", "n = n"), claim("other", result)],
                    reuse=[],
                    steps=[],
                    reason="test",
                    via="both",
                )
                ctx = session.call("task.context", task="child")
                with self.assertRaisesRegex(RunError, "Main.other.*True"):
                    self.sup._act(action, "attempt", {"child": ctx}, session)
                self.assertEqual(self.sup.project.plan.read_bytes(), before)
                self.assertNotIn("first", self.sup.project.targets)
                self.assertNotIn("other", self.sup.project.targets)
                self.assertFalse(self.db.pending())

    def test_original_truth_statement_and_hypotheses_still_use_the_normal_gate(self):
        from tenon_runtime.stagnation import constant_truth, progress_fields
        from types import SimpleNamespace

        head = "import Init\ntheorem Main.root : True := by"
        self.assertTrue(constant_truth(head))
        self.assertFalse(
            progress_fields(SimpleNamespace(goal="root", targets=dict(root=dict(header=head))), "root")
        )
        for decl in [
            "theorem Main.x (h : True) : 0 = 0",
            "theorem Main.y : True ↔ True",
            "def Main.z : True",
            "theorem Main.a : A.True",
        ]:
            self.assertFalse(constant_truth("import Init\n" + decl + " := by"))
