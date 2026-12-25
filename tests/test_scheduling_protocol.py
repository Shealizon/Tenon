"""Advisory model output has no authority to edit or dispatch work."""

import unittest

from tenon_runtime.codex import _matches
from tenon_runtime.protocol import (
    ANSWER,
    manager_request,
    obj,
    progress_feedback,
    proof_request,
    scheduling_hint,
)


FEEDBACK = dict(completed="界已证明", remaining="补端点", obstacle="math", recommendation="split")
HINT = dict(difficulty="high", priority="critical", alternatives=True, reason="也可由凸性推出")


class SchedulingProtocolTests(unittest.TestCase):
    def setUp(self):
        context = dict(
            task=dict(id="root", action="prove"), manager=dict(level=0), target=dict(decl="Main.fact")
        )
        _, self.manager = manager_request(dict(state="open"), {"root": context}, [], [], [], None, "")
        _, self.prover = proof_request(context, dict(instruction="test"), "", "")

    def test_resumed_manager_does_not_treat_retired_dispatch_as_current(self):
        context = dict(
            task=dict(id="root", action="prove"), manager=dict(level=0), target=dict(decl="Main.fact")
        )
        history = [
            dict(goal="root", state="superseded", detail="obsolete-hold"),
            dict(goal="root", state="rejected", detail="current-lean-error"),
        ]
        prompt, _ = manager_request(dict(state="open"), {"root": context}, [], [], history, None, "")
        self.assertNotIn("obsolete-hold", prompt)
        self.assertIn("current-lean-error", prompt)
        self.assertEqual(len(history), 2)

    def test_planner_cannot_pause_or_write_unselected_goal(self):
        for ids in (["a"], ["one", "another"]):
            ctx = {k: dict(task=dict(id=k, action="split"), manager=dict(level=1)) for k in ids}
            _, shape = manager_request(dict(state="open"), ctx, [], [], [], None, "")
            props = [item["properties"] for item in shape["properties"]["action"]["anyOf"]]
            choices = {p["kind"]["enum"][0]: p for p in props}
            self.assertNotIn("pause", choices)
            for kind in ("declare", "declare_bundle", "route"):
                self.assertEqual(choices[kind]["goal"]["enum"], ids)

    def test_strict_wire_shape(self):
        def check(shape):
            if shape.get("type") == "object":
                self.assertFalse(shape["additionalProperties"])
                self.assertEqual(shape["required"], list(shape["properties"]))
                for child in shape["properties"].values():
                    check(child)
            if shape.get("type") == "array":
                check(shape["items"])
            for child in shape.get("anyOf", ()):
                check(child)

        for shape in (self.manager, self.prover):
            check(shape)
            self.assertIn({"type": "null"}, shape["properties"]["progress"]["anyOf"])

    def test_prover_progress_and_legacy(self):
        result = dict(proof="trivial", message="尝试")
        self.assertTrue(_matches(result, self.prover))
        for value in (None, FEEDBACK):
            self.assertTrue(_matches(dict(result, progress=value), self.prover))
        for value in ("done", {}, dict(FEEDBACK, obstacle="OK"), dict(FEEDBACK, verified=True)):
            self.assertFalse(_matches(dict(result, progress=value), self.prover))
        self.assertFalse(_matches(dict(result, scheduling=HINT), self.prover))
        self.assertFalse(_matches(dict(message="", progress=FEEDBACK), self.prover))
        self.assertFalse(_matches(dict(message="", progress=None), ANSWER))
        self.assertFalse(_matches({}, obj(progress=str)))
        self.assertFalse(_matches({}, obj(other={"anyOf": [{"type": "null"}, {"type": "string"}]})))

    def test_child_and_dispatch_advice(self):
        child = dict(
            id="new",
            kind="claim",
            statement="goal",
            source="",
            decl="Main.new",
            header="theorem Main.new : True := by",
            hint="try",
        )
        job = dict(goal="root", instruction="try")
        route = dict(
            kind="route",
            goal="root",
            via="",
            steps=[],
            reuse=[],
            workspace="main",
            library="Main",
            decl="",
            header="",
            reason="",
            instruction="try",
        )
        for action, key, item in ((route, "children", child), (dict(kind="dispatch"), "jobs", job)):
            original = dict(message="ok", action=dict(action, **{key: [item]}))
            self.assertTrue(_matches(original, self.manager))
            for hint in (None, HINT, dict(HINT, priority="urgent"), dict(HINT, alternatives=1)):
                with self.subTest(key=key, hint=hint):
                    data = dict(action, **{key: [dict(item, scheduling=hint)]})
                    result = dict(message="ok", progress=FEEDBACK, action=data)
                    self.assertEqual(_matches(result, self.manager), hint is None or hint is HINT)
            self.assertFalse(_matches(dict(original, scheduling=HINT), self.manager))

    def test_cleaning_and_bounds(self):
        self.assertEqual(progress_feedback(dict(FEEDBACK, remaining=" 补端点\n ")), FEEDBACK)
        self.assertEqual(scheduling_hint(dict(HINT, reason="\t也可由凸性推出")), HINT)
        for value in (
            None,
            [],
            {},
            "bad",
            dict(FEEDBACK, completed=" ", remaining=""),
            dict(FEEDBACK, remaining="a" * 161),
            dict(FEEDBACK, recommendation="approve"),
        ):
            self.assertEqual(progress_feedback(value), {})
        for value in (
            None,
            [],
            {},
            dict(HINT, alternatives="false"),
            dict(HINT, priority="override"),
            dict(HINT, reason="\x00"),
            dict(HINT, reason=" "),
            dict(HINT, reason="a" * 161),
            dict(HINT, agent="owner"),
        ):
            self.assertEqual(scheduling_hint(value), {})
