"""Colocated native schema, wire projection and context cost regression cases."""

import copy
import json
import unittest

from scripts.profile_run import context_costs
from tenon_runtime import model_view
from tenon_runtime.codex import _matches
from tenon_runtime.protocol import manager_request, proof_request
from tenon_runtime.state import RunError
from tenon_runtime.tools import TOOLS, validate


class ModelViewTests(unittest.TestCase):
    def test_bound_parent_is_paged_only_when_readable(self):
        text = "P ⊢ Q\n" * 1300
        task = dict(
            id="leaf",
            action="prove",
            kind="claim",
            statement="∀ a, P a → Q a " * 20,
            premises=["def"],
            return_to=dict(id="parent", statement=text, via="case"),
        )
        ctx = dict(
            task=task,
            target=dict(header="theorem M.a : True := by"),
            interfaces={"def": "def M.x := 0"},
            mandate=dict(assumptions="only this"),
        )
        before = copy.deepcopy(ctx)
        inputs = [ctx, dict(instruction="prove precisely"), "prev", "failure"]
        tools = [TOOLS["task.context"].public(), TOOLS["proof.edit"].public()]
        first, shape = proof_request(*inputs, tools=tools, native=True)
        view = json.loads(first.splitlines()[-1])["context"]
        self.assertEqual(
            view["task"]["return_to"], dict(id="parent", via="case", statement_ref="task.context(parent)")
        )
        self.assertEqual(view["mandate"], ctx["mandate"])
        self.assertEqual(view["interfaces"], ctx["interfaces"])
        self.assertEqual(view["target"], ctx["target"])
        self.assertEqual(view["task"]["statement"], task["statement"])
        short, after = proof_request(*inputs, tools=tools, native=True, continuation=True)
        self.assertEqual(shape, after)
        self.assertNotIn("prove precisely", short)
        self.assertIn("prove precisely", first)
        self.assertEqual(before, ctx)
        action = dict(kind="task.context", view="parent", offset=0)
        answer = dict(proof=action, message="read", progress=None)
        self.assertTrue(_matches(answer, after))
        self.assertFalse(_matches(dict(answer, proof=dict(action, task="other")), after))
        out, offset = "", 0
        while offset is not None:
            page = model_view.parent_page(task, offset)
            out += page["statement"]
            offset = page["next_offset"]
        self.assertEqual(out, text)
        for kwargs in (dict(view="parent", offset=-1), dict(view="interfaces", offset=0)):
            with self.assertRaises(RunError):
                validate("task.context", kwargs)
        for fallback in (dict(native=True), dict(tools=tools)):
            full, other = proof_request(*inputs, **fallback)
            self.assertEqual(
                json.loads(full.splitlines()[-1])["context"]["task"]["return_to"]["statement"], text
            )
            self.assertFalse(_matches(answer, other))
        self.assertFalse(model_view.defer_parent(dict(ctx, task=dict(task, statement="沿用上文" * 50))))
        self.assertFalse(model_view.defer_parent(dict(ctx, target={})))

    def test_manager_keeps_original_scope_and_typed_permissions(self):
        statement = "specific conclusion"
        mandate = dict(
            request="request",
            assumptions="unchanged",
            items=[dict(goal="a", statement=statement), dict(goal="b", statement="independent")],
        )
        report = dict(state="open", statement="用户委托范围 · request")
        task = dict(
            id="a",
            action="split",
            kind="claim",
            statement=statement,
            return_to=dict(id="root", statement="request", via="by hand"),
        )
        contexts = {"a": dict(task=task, manager=dict(level=0))}
        before = copy.deepcopy((report, mandate, contexts))

        def run(native, last):
            return manager_request(report, contexts, [], [], [], None, last, mandate=mandate, native=native)

        text, shape = run(True, "result_1")
        self.assertEqual(shape, run(False, "result_1")[1])
        self.assertEqual(text.split("result_1")[0], run(True, "result_2")[0].split("result_2")[0])
        data = json.loads(text.splitlines()[-1])
        self.assertEqual(next(iter(data)), "mandate")
        self.assertEqual(data["mandate"]["request"], "request")
        self.assertEqual(data["mandate"]["items"][1], mandate["items"][1])
        self.assertEqual(data["contexts"]["a"]["task"]["return_to"], dict(id="root", via="by hand"))
        self.assertEqual(text.count(statement), 1)
        self.assertEqual((report, mandate, contexts), before)
        report["statement"] += " except Q"
        self.assertIn("except Q", run(True, "x")[0])

    def test_native_edits_keep_read_actions_and_immutable_source(self):
        ctx = dict(task={"id": "g"}, target={})

        def request(draft=None):
            return proof_request(
                ctx,
                dict(instruction="a"),
                "",
                "",
                tools=[TOOLS[n].public() for n in ("proof.edit", "proof.read", "lean.search")],
                native=True,
                draft=draft,
            )

        draft = dict(revision=3, proof="intro h\n" + " " * 2100 + "exact h", base="rev")
        req = request()
        prompt, shape = request(draft)
        self.assertTrue(prompt.startswith(req[0].splitlines()[0]))
        self.assertTrue(_matches(dict(message="read", proof=dict(kind="proof.read"), progress=None), shape))
        for rev in [False, 0, 4]:
            with self.assertRaises(RunError):
                model_view.apply_changes(draft, rev, [dict(old="intro h", new="intro n")])
        self.assertEqual(request(dict(draft, stale=True)), req)
        check = dict(first_goal="unrelated" * 1500, diagnostics=[dict(severity="error", message="short")])
        self.assertIs(model_view.check_view(check), check)

    def test_context_cost_is_observation_only(self):
        model = "gpt-6.3-astra"
        view = context_costs(
            [[(40000, 1000, model), (50000, 45000, model), (72000, 0, "other"), (80000, 0, "other")]]
        )
        self.assertEqual(view["32k-64k"]["cold_break_even_pct"], 14.5)
        self.assertEqual(view["32k-64k"]["turns"], 1)
        self.assertNotIn("cold_break_even_pct", view["64k+"])
        self.assertEqual(context_costs([[(100, 50, model)], [(80000, 0, model)]]), {})

    def test_route_order_guide_is_scoped_and_survives_continuation(self):
        task = dict(id="top", kind="claim", action="compose", children=["z", "a", "x"])
        view = dict(task=task, manager=dict(level=1), target={"decl": "Main.top"})
        tools = [TOOLS["task.context"].public()]

        def build(ctx, continuation):
            return manager_request(
                dict(state="waiting"), {"top": ctx}, [], [], [], None, "",
                tools=tools, continuation=continuation, native=True,
            )

        for continued in (False, True):
            plain, schema = build(view, continued)
            for current in (dict(task, premises=["a"]), dict(task, action="waiting")):
                text, shape = build(dict(view, task=current), continued)
                self.assertIn("task.children 的原顺序", text)
                self.assertEqual(schema, shape)
                self.assertTrue(_matches(
                    dict(kind="task.context", task="top"), shape["properties"]["action"]
                ))
            self.assertNotIn("task.children 的原顺序", plain)
            for ctx in (
                dict(view, task=dict(task, action="replan", premises=["a"])),
                dict(view, task=dict(task, action="waiting", children=["x"])),
                dict(view, manager=None, task=dict(task, action="waiting")),
            ):
                self.assertNotIn("task.children 的原顺序", build(ctx, continued)[0])
