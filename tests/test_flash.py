"""Flash worker context policy. No provider, workspace or subscription required."""

import copy
import unittest
from unittest.mock import Mock, patch
from types import SimpleNamespace

from tenon_runtime import flash, model_view, role_models
from tenon_runtime.protocol import PROGRESS, action, array, enum, obj, manager_request
from tenon_runtime.state import BudgetExhausted, RunError


class FlashPolicyTests(unittest.TestCase):
    def test_review_is_scoped_to_a_failed_preview_and_model(self):
        draft = dict(base="a")
        for compact in (True, False):
            reads = flash.ProofReads(compact=compact)
            for digest in ("A", "B", "A"):
                reads.observe("proof.edit", "a", False, digest)
            self.assertEqual(bool(reads.review(draft, False)), compact)
            reads.observe("proof.edit", "a", True, "C")
            self.assertFalse(reads.review(draft, False))
            for n in range(12):
                reads.observe("proof.edit", "a", False, str(n))
            self.assertEqual(bool(reads.review(draft, True)), compact)
            self.assertFalse(reads.review(draft, False))
            self.assertFalse(reads.review(dict(base="b"), True))
            self.assertEqual(reads.trials, 0)

    def test_failed_lake_trace_is_elided_only_with_located_errors(self):
        warning = "warning: Main/A.lean: imports Mathlib\n"
        trace = "trace: .> LEAN_PATH=/tmp/test/ /bin/lean Main/A.lean --json\n"
        first = "error: Main/A.lean:5:53: unsolved goals\nx : Nat\n⊢ x = 1\n"
        second = "error: Main/B.lean:7:4: 'change' tactic failed\n"
        prefix = "tenon verify failed (1)\nlake build +Main.A +Main.B exited 1\n"
        raw = prefix + warning + trace + first + trace + second
        self.assertEqual(flash.verification_feedback(raw), first + second)
        for s in (warning + trace + first, prefix + warning + trace, "重新规划\n" + raw):
            self.assertEqual(flash.verification_feedback(s), s)
        self.assertIn(
            "error: unknown module",
            flash.verification_feedback(prefix + "error: unknown module\n" + trace + first),
        )

    def test_conditional_review_requires_one_error_for_a_live_decl(self):
        targets = {"a": {"decl": "Main.a"}, "b": {"decl": "Main.b"}}

        def unused(detail):
            return flash.unused_condition(detail, ["a"], targets)

        reason = "未实际引用条件 Main.a"
        build = "error: Main/TenonCore123.lean:27:0: " + reason
        self.assertEqual(unused("warning: Main/A.lean:1:0: notice\n" + build), "a")
        self.assertEqual(unused("<stdin>:17:0: error: " + reason), "a")
        self.assertIsNone(unused(reason))
        self.assertIsNone(unused(build.replace("Main.a", "Main.b")))
        self.assertIsNone(unused("error: Main/A.lean:20:4: type mismatch\n" + build))

    def test_registered_review_requires_a_gate_failure_and_direct_inputs(self):
        from tenon.kernel_gate import DISCARDED_REFERENCE

        targets = {k: {"decl": "Main." + k} for k in ("a", "b", "other")}

        def unused(report):
            return flash.discarded_inputs(report, "goal", ["a", "b"], targets)

        row = "goal " + DISCARDED_REFERENCE + "Main.a、Main.b"
        report = "tenon verify failed (1)\ngoal=blocked\n" + row
        self.assertEqual(unused(report), ["a", "b"])
        for sep in ("", "。"):
            self.assertEqual(
                unused(report + sep + "请复核依赖差异 goal 计划 ['a', 'b']，直接引用 ['b']"), ["a", "b"]
            )
        for invalid in (
            row,
            report + "\nmore errors",
            report.replace("Main.b", "Main.other"),
            report.replace("goal ", "child "),
            report.replace("goal=blocked", "error: Main/B.lean:12:2: type mismatch"),
        ):
            self.assertEqual(unused(invalid), [])

    def test_profile_follows_the_exact_model_family_across_api_routes(self):
        for provider in ("deepseek", "opencode-go", "openai"):
            for name in (
                "deepseek-flash",
                "deepseek-v4-flash",
                "deepseek-v4.1-flash",
                "deepseek/DeepSeek-V4.1-Flash",
            ):
                with self.subTest(provider=provider, model=name):
                    cfg = dict(provider=provider, model=name, format="json")
                    with patch.object(flash.connections, "resolve", return_value=cfg):
                        self.assertTrue(flash.selected(None, "api:0123456789abcdef:" + name))
        for name in (
            "gpt-5",
            "deepseek-v4.1-pro",
            "other-deepseek-flash",
            "deepseek-v4.1-flash-preview",
            None,
        ):
            self.assertFalse(flash.enabled(dict(provider="opencode-go", model=name)))
        self.assertFalse(flash.selected(None, "deepseek-flash"))

    def test_profile_is_opt_in_by_route_and_role_override_wins(self):
        model = "api:0123456789abcdef:deepseek-flash"
        cfg = dict(model=model, input="problem")
        api = dict(provider="deepseek", model="deepseek-flash", format="json", efforts=["low", "high", "max"])
        db = Mock()
        db.execute.return_value.fetchone.return_value = [0]

        def choose(role, task, conn=api):
            return role_models.policy(db, cfg, role, task, True, connection=conn)

        self.assertEqual(choose("owner", "intake"), (model, "high"))
        self.assertEqual(choose("owner", "delivery"), (model, "low"))
        self.assertEqual(choose("doctor", "diagnose"), (model, "max"))
        self.assertEqual(choose("prover", "x"), (model, "high"))
        db.execute.return_value.fetchone.return_value = [4]
        self.assertEqual(choose("prover", "x"), (model, "max"))
        for other in (
            dict(model="other"),
            dict(format="schema"),
            dict(format="text"),
            dict(efforts=["low"]),
        ):
            self.assertEqual(choose("manager", "plan", dict(api, **other)), (model, None))
        cfg["role_efforts"] = {"manager": "low"}
        self.assertEqual(choose("manager", "plan", dict(api, provider="opencode-go")), (model, "low"))

    def test_scope_only_serializes_explicitly_shared_interfaces(self):
        scope = dict(items=[{}, {}], request="四个结论共用同一定义")
        self.assertTrue(flash.shared_scope(scope))
        self.assertFalse(flash.shared_scope(dict(scope, items=[{}])))
        self.assertFalse(flash.shared_scope(dict(scope, request="独立交付两道题")))
        self.assertFalse(flash.shared_scope(None))

    def test_route_only_uses_visible_exact_definition_references(self):
        header = (
            "import Main.Other\n-- Main.notUsed\ntheorem Main.t (n : Nat) : _root_.Main.D n = Main.D n := by"
        )
        action = dict(header=header, workspace="main")
        row = dict(id="d", kind="definition", decl="Main.D", state="split")
        target = dict(kind="definition", workspace="main", decl="Main.D")

        def refs(r=row, t=target):
            return flash.definition_inputs(action, dict(manager=dict(reusable=[r])), {"d": t})

        self.assertEqual(refs(), ["d"])
        self.assertEqual(refs(dict(row, state="done")), ["d"])
        for alt in (dict(kind="claim"), dict(id="another")):
            self.assertEqual(refs(dict(row, **alt)), [])
        for alt in (dict(kind="claim"), dict(workspace="other"), dict(decl="Main.d"), dict(refutes="k")):
            self.assertEqual(refs(t=dict(target, **alt)), [])
        for decl in ("D", "Main.notUsed", "Main.Other"):
            self.assertEqual(refs(dict(row, decl=decl), dict(target, decl=decl)), [])

    def test_manager_mandate_keeps_full_request_own_goal_and_scope(self):
        mandate = dict(
            request="用户委托",
            assumptions="原始假设",
            items=[
                dict(goal="a", statement="完整任务"),
                dict(goal="b", short_name="B", statement="其他任务"),
            ],
        )
        view = flash.mandate_view(mandate, {"a": {}})
        self.assertEqual(view, dict(mandate, items=mandate["items"][:1], goal_index={"a": "", "b": "B"}))
        self.assertEqual(mandate["items"][1]["statement"], "其他任务")
        paper = dict(mandate, request=None)
        self.assertIs(flash.mandate_view(paper, {}), paper)

    def test_owner_summary_keeps_every_result_and_all_non_success_details(self):
        data = dict(
            items=[
                dict(goal=n, statement=n, status=n, evidence=[1], header="example", reason=n)
                for n in ("proved", "refuted", "pending")
            ],
            fingerprint="x",
            counts={"proved": 1},
        )
        original = copy.deepcopy(data)
        view = flash.delivery_view(data)
        self.assertEqual(
            view["items"][0], dict(goal="proved", statement="proved", status="proved", reason="proved")
        )
        self.assertEqual(view["items"][1:], data["items"][1:])
        self.assertEqual(view["counts"], data["counts"])
        self.assertEqual(view["fingerprint"], data["fingerprint"])
        self.assertEqual(data, original)

    def test_same_manager_prefix_different_authorized_ids(self):
        mandate = dict(request="full request", items=[dict(goal="A"), dict(goal="B")])

        def plan(key):
            ctx = dict(task=dict(id=key, kind="claim", action="split"), manager=dict(level=0))
            return manager_request(
                dict(state="planning"), {key: ctx}, [], [], [], None, "", mandate=mandate, shared_prefix=True
            )

        first, a = plan("A")
        second, b = plan("B")
        self.assertNotEqual(a, b)
        self.assertNotEqual(first, second)
        self.assertEqual(flash.instructions(a), flash.instructions(b))
        self.assertNotIn("declare_proof", flash.instructions(a))
        self.assertEqual(first.split('"items":')[0], second.split('"items":')[0])
        self.assertIn('"goal_index":{"A":"","B":""}', first)
        self.assertIn("优先 declare", flash.instructions(a))
        self.assertLess(first.index("full request"), first.index('"contexts":'))
        route = next(
            v for v in a["properties"]["action"]["anyOf"] if v["properties"]["kind"]["enum"] == ["route"]
        )
        self.assertEqual(route["properties"]["goal"]["enum"], ["A"])
        self.assertIn("uses", route["properties"]["children"]["items"]["properties"])
        self.assertIn("B.uses", flash.instructions(a))
        self.assertIn("排除 pending_claims", flash.instructions(a))

    def test_definition_published_during_planning_is_offered_once_but_never_merged(self):
        from tenon_runtime.runtime import Supervisor, RouteConflict
        from tenon_runtime.declarations import block_file

        s, session = Mock(), Mock()
        header = "import Init\ndef Main.D : Nat := by"
        published = dict(
            kind="definition",
            decl="Main.D",
            header=header,
            workspace="main",
            file=block_file("Main", "Main.D"),
        )
        s.project.targets = {"dep": published}
        s.project.show.return_value = {"goals": {"dep": {}}}
        visible = dict(id="dep", kind="definition", decl="Main.D")
        session.call.return_value = {"manager": {"reusable": [visible]}}
        child = dict(
            id="local", kind="definition", statement="value", source="", header=header, decl="Main.D"
        )
        route = dict(
            kind="route",
            goal="top",
            decl="",
            header="",
            children=[child],
            reuse=[],
            workspace="main",
            library="Main",
        )
        ctx = {"top": {"manager": {"reusable": []}}}
        offered = Supervisor._act(s, route, "", ctx, session, compact=True)
        self.assertEqual(offered["definitions"], [dict(visible, header=header)])
        with self.assertRaises(RouteConflict):
            Supervisor._act(s, route, "", ctx, session, compact=True)
        session.call.return_value = {"manager": {"reusable": []}}
        ctx = {"top": {"manager": {"reusable": []}}}
        for compact in (False, True):
            with self.assertRaises(RouteConflict):
                Supervisor._act(s, route, "", ctx, session, compact=compact)
        session._model_call.assert_not_called()

    def test_manager_only_sees_declared_candidates_and_exact_duplicates_are_removed(self):
        text = "用户委托范围 · full text"
        keys = [
            dict(id="def", kind="definition", decl="M.d", state="open"),
            dict(id="waiting", kind="claim", decl="M.unproven", state="compose"),
            dict(id="claim", kind="claim", decl="M.c", state="done"),
        ]
        ctx = dict(task=dict(id="x", return_to=dict(id="p", statement=text)), manager=dict(reusable=keys))
        targets = {
            "def": dict(decl="M.d", header="def M.d : Nat := by", file="M/Value.lean"),
            "claim": dict(decl="M.c", header="secret"),
            "hidden": dict(decl="M.h", header="secret"),
        }
        original = copy.deepcopy(ctx)
        report, views = flash.manager_inputs(
            dict(statement=text), {"x": ctx}, dict(request="full text"), targets
        )
        self.assertEqual(ctx, original)
        self.assertNotIn("statement", report)
        self.assertEqual(views["x"]["task"]["return_to"], {"id": "p"})
        self.assertEqual(
            views["x"]["manager"]["definition_headers"],
            {"def": dict(header=targets["def"]["header"], state="open")},
        )
        self.assertEqual(views["x"]["manager"]["pending_claims"], ["waiting"])
        self.assertEqual(list(views["x"])[-1], "task")
        keys[0]["state"] = "done"
        _, published = flash.manager_inputs({}, {"x": ctx}, {}, targets)
        self.assertEqual(published["x"]["manager"]["definition_headers"]["def"]["module"], "M.Value")
        targets["def"]["header"] = "x" * 3996
        _, full = flash.manager_inputs({}, {"x": ctx}, {}, targets)
        self.assertNotIn("module", full["x"]["manager"]["definition_headers"]["def"])
        result, _ = flash.manager_inputs(dict(statement=text + " extra"), {}, dict(request="full text"), {})
        self.assertIn("statement", result)

    def test_manager_reuse_warns_only_on_visible_mixed_type_binders(self):
        items = [dict(id=k, decl="M." + k, kind="claim", state="done") for k in ("a", "b", "c")]
        ctx = dict(task={}, manager=dict(reusable=items))
        targets = {
            k: dict(decl="M." + k, header=f"theorem M.{k} {s} : True := by")
            for k, s in zip(
                "abcd", ("{X : Type}", "(Y : Type _) /- {Z : Type} -/", "{W : Type 0}", "(P : Type)")
            )
        }
        targets["c"]["decl"] = "M.renamed"

        def view():
            return flash.manager_inputs({}, {"task": ctx}, {}, targets)[1]["task"]["manager"]

        self.assertEqual(view()["type_zero_binders"], {"a": "{X : Type}"})
        self.assertNotIn("type_zero_binders", ctx["manager"])
        targets["b"]["header"] = "theorem M.b (Y : Type) : True := by -- {Y : Type _}"
        self.assertNotIn("type_zero_binders", view())

    def test_lookup_pages_only_short_overflows_and_validates_both_before_reading(self):
        calls = []

        def read(tool, **args):
            flash.validate(tool, args)
            self.assertEqual((tool, args["library"]), ("lean.search", "mathlib"))
            terms = args["queries"]
            calls.append(terms)
            return dict(
                results=[dict(query=t, matches=[dict(name=t)]) for t in terms],
                duration_ms=7,
                truncated=len(terms) == 1,
            )

        search = flash.ProofReads()
        terms = [f"M.term{i}" for i in range(13)]
        args = dict(library="mathlib", view="declarations", module="", queries=terms)
        session = Mock()
        session._model_call.side_effect = session.call.side_effect = read
        result = search.lookup(session, args)
        self.assertEqual((session._model_call.call_count, session.call.call_count), (1, 1))
        self.assertEqual(calls, [terms[:12], terms[12:]])
        self.assertEqual([r["query"] for r in result["results"]], terms)
        self.assertEqual(list(search.hits), terms[1:])
        self.assertTrue(result["truncated"])
        self.assertEqual(result["duration_ms"], 14)
        calls.clear()
        for bad in (terms[:12] + [""], terms * 2):
            with self.assertRaises(RunError):
                search.lookup(session, dict(args, queries=bad))
        self.assertFalse(calls)

    def test_proof_snapshot_uses_only_matching_direct_definitions(self):
        short = "def M.d : Nat := by"
        ctx = dict(
            task=dict(
                inputs=[
                    dict(proof="main#d", file="D.lean"),
                    dict(proof="else#z", file="Z.lean"),
                    dict(proof="main#x", file="X.lean"),
                ]
            ),
            interfaces={"d": short, "x": "theorem M.x : True := by", "z": short},
            target={"workspace": "main"},
        )
        read = Mock(return_value=dict(text=short + "\n  exact 0"))
        out = flash.proof_inputs(ctx, read)
        read.assert_called_once_with("file.read", file="D.lean", library="project")
        self.assertIn("exact 0", out["interfaces"]["d"])
        self.assertEqual(ctx["interfaces"]["d"], short)
        for data in (dict(text="other"), dict(text=short, truncated=True), dict(text=short + "a" * 4000)):
            self.assertEqual(flash.proof_inputs(ctx, Mock(return_value=data)), ctx)
        with self.assertRaises(BudgetExhausted):
            flash.proof_inputs(ctx, Mock(side_effect=BudgetExhausted("stop")))

    def test_type_uses_must_have_both_a_direct_import_and_an_exact_reference(self):
        header = "import Main.K\ndef Main.d : Nat := by"
        source = (
            "import Main.D\nimport Main.X\nimport Main.T\n"
            "theorem M.f : Main.d = Main.z ∧ Main.t := by -- Main.x\n"
        )
        context = dict(target=dict(workspace="main", header=source), task={}, interfaces={})
        modules = {
            "Main.d": dict(file="Main/D.lean", header=header),
            "Main.x": dict(file="Main/X.lean", header="def Main.x : Nat := by"),
            "Main.z": dict(file="Main/Z.lean", header="def Main.z : Nat := by"),
            "Main.t": dict(file="Main/T.lean", header="theorem Main.t : True := by"),
        }
        read = Mock(return_value={"text": header + "\n  exact 0"})
        actual = flash.proof_inputs(context, read, available=modules)
        read.assert_called_once_with("file.read", library="project", file="Main/D.lean")
        self.assertEqual(actual["interfaces"], {"Main.d": header + "\n  exact 0"})
        self.assertFalse(context["interfaces"])
        for failure in (RunError("missing"), flash.ProofError("changed")):
            recovered = flash.proof_inputs(context, Mock(side_effect=failure), available=modules)
            self.assertEqual(context, recovered)

    def test_composite_definition_uses_spare_space_without_walking_the_project(self):
        def item(n, *imports):
            prefix = "".join(f"import Main.{s}\n" for s in imports)
            return dict(file=f"Main/{n}.lean", header=prefix + f"def Main.{n} : Nat := by")

        modules = {
            "Main.loop": item("loop", "step", "unused"),
            "Main.unused": item("unused"),
            "Main.step": item("step", "base"),
            "Main.base": item("base"),
            "Main.other": item("other"),
        }
        header = modules["Main.loop"]["header"]
        sources = {
            "Main/loop.lean": header + "\n  exact Main.step -- Main.unused Main.other",
            "Main/step.lean": modules["Main.step"]["header"] + "\n  exact Main.base",
        }
        ctx = dict(
            task=dict(inputs=[dict(file="Main/loop.lean", proof="main#d")]),
            interfaces={"d": header},
            target=dict(workspace="main", header="import Main.loop\ntheorem Main.ok : Main.loop = 0 := by"),
            available_blocks=[dict(decl=n, header=m["header"]) for n, m in modules.items()],
        )
        read = Mock(side_effect=lambda tool, **kw: dict(text=sources[kw["file"]]))
        view = flash.proof_inputs(ctx, read, available=modules)
        self.assertEqual(
            view["interfaces"], {"d": sources["Main/loop.lean"], "Main.step": sources["Main/step.lean"]}
        )
        self.assertEqual(
            {v["decl"] for v in view["available_blocks"]}, {"Main.base", "Main.unused", "Main.other"}
        )
        self.assertEqual(read.call_count, 2)
        for cache in ({}, {"a": "", "b": "", "c": ""}):
            self.assertEqual(
                list(flash.proof_inputs(ctx, read, available=modules, previews=cache)["interfaces"]), ["d"]
            )
            self.assertLessEqual(len(cache), 4)
        self.assertEqual(ctx["interfaces"], {"d": header})

    def test_builtin_library_is_not_an_agent_search_scope(self):
        header = "import Init\ntheorem Main.x : True := by"
        for kind in ("route", "declare", "declare_proof"):
            action = dict(kind=kind, workspace="main", library="project", header=header, decl="Main.x")
            for system in ("basic", "mathlib"):
                self.assertEqual(flash.plan_action(action, system), dict(action, library="Main"))
            self.assertIs(flash.plan_action(action, None), action)
            self.assertEqual(action["library"], "project")
        for kind in ("lean.search", "file.read", "file.search"):
            search = dict(kind=kind, library="project")
            self.assertIs(flash.plan_action(search, "basic"), search)
        with self.assertRaisesRegex(RunError, "Main/"):
            flash.plan_action(dict(kind="declare_bundle", file="project/A.lean"), "basic")

    def test_basic_guard_is_prepublication_and_preserves_literal_text(self):
        for header in ("def M.d : ℕ → ℕ :=", "import Mathlib\ntheorem f : True := by"):
            with self.assertRaises(RunError):
                flash.check_basic({"kind": "declare_bundle", "modules": [{"header": header}]})
        flash.check_basic({"kind": "route", "children": [{"header": "-- ℕ\ndef M.d : Nat := by"}]})

    def test_aligns_complete_initial_tactics_without_reflowing_blocks(self):
        for pad in ("", "  "):
            for newline in ("\n", "\r\n"):
                first = pad + "intro α h'" + newline
                last = pad + "exact Or.inl h'" + newline
                self.assertEqual(flash.align_tactics(first + "  " + last), "  " + first + "  " + last)
        for proof in (
            "intro h x\n  unfold Main.T at h\n  rcases h with ⟨y, hy⟩\n  exact hy",
            "intro x hx\n  dsimp [Main.Box] at hx ⊢\n  intro y hy\n  exact hx y hy",
            "intro h\n  have k : True := by\n    exact h\n  exact k",
            "intro h\n  cases h with\n  | intro h1 h2 =>\n    exact h1",
            "unfold Main.Star\n  exact ⟨1, x, rfl, h⟩",
            "refine ⟨1, ?_⟩\n  exact ⟨x, rfl, h⟩",
        ):
            self.assertEqual(flash.align_tactics(proof), "  " + proof)
        for source in (
            "intro h\nexact h",
            "intro h\n  exact h\n  done",
            "refine ⟨x, by\n  exact h⟩",
            "refine ⟨x, ?_⟩\n  · exact h",
            "intro h\n  have k : True := by\n    exact h\nexact k",
            "intro h\n  rcases h with ⟨y, hy⟩\n    exact hy",
            "intro h -- note\n  exact h",
            "intro h\n  exact\n    h",
            "intro h\n  exact?\n",
            "  intro h\n exact h",
            "by\n  intro h\n    exact h",
            "have h := by\n  exact True.intro",
            "intro (x : X)\n exact x",
        ):
            self.assertEqual(flash.align_tactics(source), source)

    def test_read_preserves_only_matching_errors_for_the_next_snapshot(self):
        draft = dict(revision=2, base="current", proof="exact bad")
        check = dict(task="g", revision=2, base="current", ok=False, diagnostics=[{"message": "wrong"}])
        hint = model_view.with_errors(draft, check, "g")
        self.assertIs(hint["check"], check)
        self.assertNotIn("check", draft)
        for change in (
            dict(ok=True),
            dict(task="other"),
            dict(base="old"),
            dict(revision=1),
            dict(revision=None),
            dict(diagnostics=[]),
        ):
            self.assertIs(model_view.with_errors(draft, dict(check, **change), "g"), draft)
        self.assertNotIn("check", model_view.with_errors(dict(draft, stale=True), check, "g"))

    def test_refresh_never_duplicates_identical_proof_or_diagnostic_data(self):
        check = dict(ok=False, revision=9, diagnostics=[dict(message="error")])
        context = dict(draft=dict(revision=9, proof="body", check=check))
        original = copy.deepcopy(context)
        for payload in (check, dict(check=check)):
            current, previous = model_view.proof_snapshot(context, "body", {"result": payload})
            self.assertFalse(previous)
            self.assertEqual(current, dict(draft=dict(revision=9, proof="body")))
        other = dict(check, diagnostics=[])
        for payload in (other, [check], dict(check=other), None):
            self.assertEqual(
                model_view.proof_snapshot(context, "different", {"result": payload}), (context, "different")
            )
        self.assertEqual(context, original)

    def test_large_initial_goal_can_be_reread_but_error_text_is_never_cut(self):
        error = dict(severity="error", line=82, message="x" * 8000)
        raw = dict(revision=3, check=dict(first_goal="t" * 3500, diagnostics=[error]))
        view = model_view.draft_view(raw, lazy=True)
        self.assertEqual(view, dict(revision=3, check=dict(diagnostics=[error])))
        self.assertIn("first_goal", raw["check"])
        context, _ = model_view.proof_snapshot(dict(draft=raw), "", dict(result=view), lazy=True)
        self.assertEqual(context["draft"], dict(revision=3))
        empty = dict(check=dict(first_goal="t" * 3500, diagnostics=[]))
        self.assertIs(model_view.draft_view(empty), empty)

    def test_equal_local_contexts_share_only_identical_lines_in_the_same_reply(self):
        from tenon_runtime.protocol import bounded_result

        common = "".join(f"h{i} : P (f x y z) = Q (g x y z)\n" for i in range(65))
        rows = [
            dict(line=i, severity="error", message=f"unsolved goals\n{common}u : T {i}\n⊢ target {i}")
            for i in range(19)
        ]
        check = dict(ok=False, diagnostics=rows)
        before = copy.deepcopy(check)
        view = model_view.check_view(check)
        self.assertTrue(bounded_result("lean.check", check)["truncated"])
        self.assertFalse(bounded_result("lean.check", view)["truncated"])
        self.assertEqual(len(view["diagnostics"]), len(rows))
        self.assertEqual(view["diagnostics"][0], rows[0])
        for i, row in enumerate(view["diagnostics"][1:], 1):
            self.assertEqual(row["line"], i)
            restored = row["message"].replace("〔局部上下文同诊断 1 第 2–66 行〕\n", common)
            self.assertEqual(restored, rows[i]["message"])
        self.assertEqual(check, before)
        self.assertEqual(model_view.check_view(dict(diagnostics=[rows[-1]]))["diagnostics"], [rows[-1]])
        context, _ = model_view.proof_snapshot(dict(draft=dict(check=check)), "", {"result": view})
        self.assertNotIn("check", context["draft"])

    def test_batch_only_reads_a_shared_definition_once(self):
        header = "def Main.value : Nat := by"
        ctx = dict(
            interfaces={"v": header},
            task=dict(inputs=[dict(file="V.lean", proof="main#v")]),
            target=dict(workspace="main"),
        )
        read = Mock(return_value=dict(text=header + "\n  exact 0"))
        cache = {}
        for _ in range(3):
            view = flash.proof_inputs(ctx, read, previews=cache)
            self.assertIn("exact 0", view["interfaces"]["v"])
        read.assert_called_once()

    def test_read_overloads_and_unrecognized_schema_fallback(self):
        variants = [
            action("lean.search", query=str),
            action(
                "lean.search",
                queries=array({"type": "string"}),
                view=enum("declarations", "text"),
                module=str,
            ),
        ]
        schema = obj(proof={"anyOf": variants}, message=str, progress=PROGRESS)
        copy_before = copy.deepcopy(schema)
        menu = flash.instructions(schema)
        self.assertEqual(menu.count("lean.search"), 1)
        self.assertIn("queries:[string]", menu)
        self.assertEqual(schema, copy_before)
        variants[-1]["properties"]["module"]["minLength"] = 10
        self.assertIsNone(flash.instructions(schema))

    def test_only_the_first_instance_error_on_the_exact_header_triggers_a_probe(self):
        draft = dict(file="M/T.lean", first_proof_line=4)
        err = "error: M/T.lean:3:12: failed to synthesize instance of type class"
        self.assertTrue(flash.header_instance_error(err, draft))
        for other in (
            None,
            err.replace("T.", "U."),
            err.replace(":3:", ":4:"),
            err.replace(":3:", ":0:"),
            "error: M/T.lean:4:4: tactic failed\n" + err,
            err.replace("failed to synthesize instance", "unsolved goals"),
        ):
            self.assertFalse(flash.header_instance_error(other, draft))

    def test_long_edits_use_existing_proof_edit_only_on_the_current_single_draft(self):
        from tenon_runtime.codex import _matches
        from tenon_runtime.protocol import proof_request

        def request(*tools, draft=None):
            return proof_request(
                dict(task={}, target={}),
                dict(instruction="i"),
                "",
                "",
                tools=[dict(name=k) for k in tools],
                draft=draft,
            )

        body = "intro n\n" + " " * 2000 + "exact n"
        draft = dict(base="dep", proof=body, revision=3)
        reads = flash.ProofReads()
        value = dict(
            message="局部修正",
            progress=None,
            proof=dict(
                kind="proof.edit",
                revision=3,
                changes=[dict(old="intro n", new="intro h"), dict(old="exact n", new="exact h")],
            ),
        )
        r = request("proof.edit", "proof.read")
        offered = request("proof.edit", "proof.read", draft=draft)
        original = copy.deepcopy(offered)
        for count in (0, 5):
            reads.count = count
            _, shape = reads.prepare(offered)
            self.assertIn("changes:[{old:string,new:string}]", flash.instructions(shape))
            self.assertTrue(_matches(value, shape))
            self.assertEqual(reads.prepare(offered, snapshot=True)[1], shape)
            self.assertFalse(_matches(dict(value, proof=dict(value["proof"], proof="second body")), shape))
        self.assertEqual(offered, original)
        self.assertFalse(_matches(value, r[1]))
        reads.count = 0
        for fields in (
            dict(stale=True),
            dict(revision=0),
            dict(base=""),
            dict(proof="short"),
            dict(parts=["a"]),
            dict(modules=["a"]),
            dict(reuse=["a"]),
        ):
            self.assertEqual(request("proof.edit", "proof.read", draft=dict(draft, **fields)), r)
        self.assertEqual(request("proof.read", draft=draft), request("proof.read"))

    def test_local_edits_are_atomic_unique_exact_and_never_cascade(self):
        draft = dict(base="dep", revision=7, proof="aaaa\nsource\n" + " " * 2000 + "target")
        change = dict(old="source", new="target")
        original = copy.deepcopy(draft)
        self.assertEqual(
            model_view.apply_changes(draft, 7, [dict(old="target", new="end"), change]),
            "aaaa\ntarget\n" + " " * 2000 + "end",
        )
        for changes in (
            [],
            [change] * 9,
            [change, change],
            [change, dict(old="missing", new="x")],
            [change, dict(old="our", new="x")],
            [dict(old="aaa", new="x")],
            [dict(old=" ", new="x")],
            [dict(old="source", new="source")],
            [dict(old=draft["proof"], new="")],
        ):
            with self.assertRaises(RunError):
                model_view.apply_changes(draft, 7, changes)
        with self.assertRaises(RunError):
            model_view.apply_changes(draft, 6, [change])
        with self.assertRaisesRegex(RunError, "第 2 处.*未匹配"):
            model_view.apply_changes(draft, 7, [change, dict(old="absent", new="a")])
        with self.assertRaisesRegex(RunError, "第 1 处.*命中多处"):
            model_view.apply_changes(draft, 7, [dict(old="aaa", new="x")])
        self.assertEqual(draft, original)

    def test_read_window_only_narrows_one_turn_and_keeps_normal_proof_and_handoff(self):
        from tenon_runtime.proof_batch import batch_request
        from tenon_runtime.protocol import proof_request

        tools = [dict(name=k) for k in ("lean.search", "proof.edit", "task.propose", "proof.read")]
        ctx = dict(task={}, target={})
        for request, field, handoff, write in (
            (
                proof_request(ctx, dict(instruction="i"), "", "", tools=tools),
                "proof",
                "task.propose",
                "proof.edit",
            ),
            (batch_request(None, tools[:1], None), "action", "task.handoff", "proof.batch"),
        ):
            reads = flash.ProofReads()
            saved = copy.deepcopy(request)
            for kind in ["lean.search", "lean.definition", "lean.types", "file.read", "proof.read"]:
                self.assertIs(reads.prepare(request)[1], request[1])
                reads.observe(kind)
            restricted = reads.prepare(request)[1]
            self.assertNotEqual(restricted, request[1])
            self.assertEqual(restricted, reads.prepare(request, snapshot=True)[1])
            self.assertNotIn("lean.search", str(restricted))
            guide = flash.instructions(restricted)
            self.assertLess(guide.index("message:string"), guide.index("progress:"))
            self.assertLess(guide.index("progress:"), guide.index(field + ":T"))
            for name in (write, handoff):
                self.assertIn(name, guide)
            if field == "proof":
                self.assertIn({"type": "string"}, restricted["properties"][field]["anyOf"])
            reads.observe(write)
            self.assertEqual(reads.prepare(request), saved)
            self.assertEqual(request, saved)

    def test_search_index_is_local_bounded_and_only_repeats_actual_hits_on_refresh(self):
        reads = flash.ProofReads()
        match = dict(
            name="M.N.x",
            file="M/N.lean",
            module="M.N",
            line=13,
            signature="theorem x : True",
            text="theorem x",
        )
        data = dict(results=[dict(query=f"q{k}", matches=[match, match]) for k in range(15)], truncated=True)
        result = reads.search(data)
        self.assertTrue(result["truncated"])
        self.assertIn("text", match)
        self.assertEqual(
            result["results"][0]["matches"][0],
            {k: v for k, v in match.items() if k not in ("text", "module")},
        )
        self.assertEqual(reads.search({"matches": [{"text": "raw"}]}), {"matches": [{"text": "raw"}]})
        self.assertEqual(len(reads.hits), 12)
        self.assertEqual(reads.hits["q14"], ["M.N.x"])
        self.assertEqual(reads.prepare(("prompt", {}))[0], "prompt")
        self.assertIn("M.N.x", reads.prepare(("prompt", {}), snapshot=True)[0])
        self.assertFalse(flash.ProofReads().hits)

    def test_group_limits_are_local_to_automatic_flash_batches(self):
        from tenon_runtime.runtime import Supervisor

        s = Supervisor.__new__(Supervisor)
        s.strategy, s.fixed, s.individual, s.grouped = "auto", set(), set(), set()
        s._pending_reads = {}
        s.config, s.db, s.policy = {"model": "gpt"}, Mock(), Mock(auto=True)
        s.policy.grouping.return_value = ("grouped", 4)
        s.project = SimpleNamespace(targets={k: dict(workspace="main", header="h" * 1550) for k in "ab"})
        plan = SimpleNamespace(
            order="abp",
            validation="lean",
            items={k: {} for k in "abp"},
            premises=lambda k: "ab" if k == "p" else "",
        )
        jobs = [dict(goal=k, agent="prover:" + k, workspace="main", instruction="") for k in "ab"]
        with patch.object(flash, "selected", return_value=True):
            self.assertFalse(s._proof_groups(jobs, plan))
            s.project.targets["a"]["header"] = "short"
            self.assertEqual(len(s._proof_groups(jobs, plan)["a"]), 2)
            s.project.targets["a"]["header"] = "h" * 1550
            s.policy.auto, s.strategy = False, "grouped"
            self.assertEqual(len(s._proof_groups(jobs, plan)["b"]), 2)
        s.policy.auto, s.strategy = True, "auto"
        self.assertEqual(len(s._proof_groups(jobs, plan)["a"]), 2)

    def test_window_preserves_whole_messages_and_does_not_loop_on_large_anchors(self):
        old = ["old", "old"]
        huge = ["x" * 50000, "a"]
        self.assertIsNone(flash.window([huge], False, 2000))
        self.assertEqual(flash.window([old], True, 0), [])
        self.assertEqual(flash.window([old, huge, old], False, 0), [old])
        self.assertEqual(flash.window([old] * 10, False, 0), [old, old])
