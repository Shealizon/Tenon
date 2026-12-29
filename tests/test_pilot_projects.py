"""Home project reads on temporary journals only. Never connect to a model."""

from contextlib import nullcontext
from datetime import datetime, timedelta
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch
from uuid import uuid4

from tenon_runtime import monitor_data, pilot, pilot_projects, pilot_web, references
from tenon_runtime.pilot_tools import PilotTools, _mathlib_hits, search
from tenon_runtime.state import Journal, RunError, encode, now


class HomeProjectTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.db = Journal.new(self.home)
        self.db.init(
            SimpleNamespace(goal="root"),
            "",
            dict(request="prove", title="Sample problem", input="problem", mode="economy", plan="plan.json"),
        )
        self.db.project.mkdir()
        self.goals = dict(
            root=dict(kind="group", statement="Root", children=["a", "b"]),
            a=dict(kind="leaf", statement="My very long private theorem statement", blocked="missing lemma"),
            b=dict(kind="leaf", statement="private@example.org /Users/hidden/path"),
            hidden=dict(kind="leaf", statement="unreachable node"),
        )
        (self.db.project / "plan.json").write_text(encode(dict(goals=self.goals)))
        self.run = self.db.id
        self.tools = PilotTools(self.home, "", [], f"Inspect [{self.run}]", {"access": "read"})

    def op(self, section, key="", query="", start=0):
        return dict(kind="inspect_project", run=self.run, section=section, key=key, query=query, start=start)

    def inspect(self, *args, **kw):
        return self.tools.lookup(self.op(*args, **kw))["result"]

    def test_lean_excerpt_is_bound_to_project_revision_and_actual_negation(self):
        tools = PilotTools(self.home, self.run, [], "Proof")
        tools.view["goals"]["a"].update(proof_status="refuted")
        tools.view["goals"]["a-refutation"] = dict(
            decl="Main.negative", proof="main#a-refutation", children=[]
        )
        source = dict(
            name="Main.negative", file="Main/A.lean", code="theorem Main.negative : True := by trivial"
        )
        with patch.object(pilot_projects.monitor_library.Library, "goal", return_value=source) as read:
            data = tools.lookup(dict(kind="read", key="a"))
            read.assert_called_once_with(self.run, "a-refutation")
            self.assertEqual(data["lean"]["lines"], [source["code"]])
            self.assertIn("Main.negative", tools.private_results[0])
            op = self.op("lean", key="a-refutation")
            for invalid in (dict(run="unrelated"), dict(key="no-such-claim"), dict(section="chat")):
                with self.assertRaises(RunError):
                    tools.lookup(op | invalid)
            read.assert_called_once()
            tools.view["revision"] = 8
            with self.assertRaisesRegex(RunError, "声明已变更"):
                tools.lookup(op)
            with patch.object(monitor_data, "_local_owner", return_value=False):
                with self.assertRaises(RunError):
                    tools.lookup(op)

    def test_indexed_negation_keeps_direction_across_project_scopes(self):
        from tenon_runtime import graph

        goal = dict(kind="leaf", statement="A", proof_status="refuted")
        bound = dict(file="A.lean", decl="Main.neg", workspace="main", refutes="a", kind="leaf")
        (self.db.project / ".proof-project.json").write_text(encode(dict(targets={"a-refutation": bound})))
        view = dict(goal="a", goals={"a": goal, "a-refutation": bound}, integrity="")
        block = dict(
            workspace="main",
            file="A.lean",
            id="block",
            name="Main.neg",
            kind="theorem",
            keyword="theorem",
            status="verified",
            goals=["a-refutation"],
            owners=["a-refutation"],
        )
        view["external_blocks"] = graph.external_blocks(view, graph.number(view), [block])
        with (
            patch.object(monitor_data, "claim_index", return_value=view),
            patch.object(pilot_projects.monitor_library.Library, "read", return_value=dict(blocks=[block])),
        ):
            for scope in ("project", "projects"):
                for query in ("M01", "Main.neg", "neg"):
                    for key in ("a", "removed"):
                        view["goal"] = key
                        (hit,) = search(self.home, self.run, query, scope, view=view, catalog=True)["results"]
                        self.assertEqual(
                            (hit["refutes"], hit["status"], hit["key"]), ("a", "refuted", "block")
                        )
                        self.assertEqual(hit["archived"], key != "a")
        for change in (dict(status="draft"), dict(file="Changed.lean"), dict(stale=True)):
            self.assertFalse(graph.external_blocks(view, graph.number(view), [block | change]))

    def test_search_keeps_math_intact_at_both_excerpt_boundaries(self):
        equation = "$" + "x+" * 50 + "y=0$"
        for statement, query, expected in (
            ("开头" * 300 + equation, "", 0),
            ("开头" * 300 + equation + "命中" + "末尾" * 350, "命中", 0),
            ("开头" * 300 + equation + "末尾" * 350, "y", 2),
            ("$" + "a+" * 500 + "命中$" + "末尾" * 350, "命中", 0),
        ):
            view = dict(goal="a", goals={"a": dict(kind="leaf", statement=statement)}, integrity="")
            (item,) = search(self.home, self.run, query, "project", view=view)["results"]
            self.assertLessEqual(len(item["statement"]), 640)
            self.assertEqual(item["statement"].count("$"), expected)
            self.assertIn(query, item["statement"])

    def test_catalog_titles_and_short_names_only_expose_visible_claims(self):
        self.goals["a"]["statement"] = "每个自然数加倍后都不小于原数。"
        self.goals["hidden"]["statement"] = "隐藏的倍增证据"
        (self.db.project / "plan.json").write_text(encode(dict(goals=self.goals)))
        targets = {
            k: dict(workspace="main", file=f"{k}.lean", decl=f"{namespace}.weak")
            for k, namespace in (("a", "Main"), ("b", "Other"), ("hidden", "Private"))
        }
        targets["a"]["modules"] = [dict(file="Helper.lean", decl="Main.Helper")]
        (self.db.project / ".proof-project.json").write_text(encode(dict(targets=targets)))
        self.db.event("commission", scope=dict(items=[dict(goal="a", short_name="倍增下界")]))

        def hits(q, catalog=True):
            return search(self.home, "", q, "projects", catalog=catalog)["results"]

        for q in ("每个自然数加倍后都不小于原数", "倍增下界", "Main.weak", "MAIN.we", "Main.Helper"):
            self.assertEqual([i["key"] for i in hits(q)], ["a"])
        self.assertEqual({i["decl"] for i in hits("weak")}, {"Main.weak", "Other.weak"})
        self.assertFalse(hits("隐藏的倍增证据"))
        self.assertFalse(hits("weak", catalog=False))
        with patch.object(monitor_data, "_local_owner", return_value=False):
            self.assertFalse(hits("weak"))
            self.assertFalse(hits("倍增下界"))
        with patch.object(monitor_data, "claim_index") as fetch:
            self.assertFalse(hits("no_such_name"))
            self.assertFalse(hits("Unknown.weak"))
            fetch.assert_not_called()

    def test_qualified_search_retains_plan_bindings_without_dynamic_targets(self):
        root = self.db.project
        self.goals["a"]["proof"] = "main#old"
        (root / "plan.json").write_text(encode(dict(goals=self.goals)))
        (root / ".proof-project.json").write_text(encode(dict(targets={})))
        nodes = root / "main/.tenon/nodes.json"
        nodes.parent.mkdir(parents=True)
        nodes.write_text(encode([dict(id="old", lean_decl_name="Earlier.bound")]))
        (hit,) = search(self.home, "", "Earlier.bound", "projects", catalog=True)["results"]
        self.assertEqual((hit["key"], hit["decl"]), ("a", "Earlier.bound"))

    def test_external_inventory_reserves_module_numbers_and_skips_private_declarations(self):
        root = self.db.project
        (root / "main").mkdir()
        (root / "main/A.lean").write_text(
            "def Main.A : Nat := 0\nprivate theorem hiddenResult : True := by trivial\n"
            "theorem Main.available : True := by trivial\n"
        )
        target = dict(
            workspace="main",
            file="Z.lean",
            decl="Main.Z",
            header="theorem Main.Z : True := by",
            modules=[dict(file="Helper.lean", decl="Main.Helper", header="def Main.Helper : Nat := by")],
        )
        (root / ".proof-project.json").write_text(
            encode(
                dict(
                    plan="plan.json",
                    workspaces=["main"],
                    targets={"a": target},
                )
            )
        )
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config, '$.reuse', 'previous')")
        index = monitor_data.claim_index(self.home, self.run)
        sources = {row["decl"]: row["display_id"] for row in index["external_blocks"]}
        self.assertEqual(sources["Main.A"], "D02")
        self.assertIn("Main.available", sources)
        self.assertNotIn("hiddenResult", sources)
        (hit,) = search(self.home, "", "Main.available", "projects", catalog=True)["results"]
        self.assertEqual((hit["kind"], hit["decl"]), ("block", "Main.available"))
        self.assertNotIn(
            "external_blocks", monitor_data.claim_index(self.home, self.run, include_dependencies=False)
        )

    def test_formula_preserves_order_case_repetition_and_visible_scope(self):
        self.goals["a"]["statement"] = "证明 (a + b) + 1 = (b + a) + 1。"
        self.goals["b"]["statement"] = "任意自然数 a 和 b，a + b = b + a。"
        self.goals["hidden"]["statement"] = "a + b = a + b"
        (self.db.project / "plan.json").write_text(encode(dict(goals=self.goals)))
        for scope in ("project", "projects"):

            def keys(q):
                hits = search(self.home, self.run, q, scope, catalog=True)["results"]
                return [v["key"] for v in hits if v["kind"] == "claim"]

            for text in (
                "(a + b) + 1 = (b + a) + 1",
                "(a+b)+1=(b+a)+1",
                "（a＋b）＋1＝（b＋a）＋1",
                "（a＋b）＋１＝（b＋a）＋１",
                "(a＋b）+1=（b+a)+1",
            ):
                self.assertEqual(keys(text), ["a"])
            self.assertEqual(keys("a+b=b+a"), ["b"])
            self.assertEqual(keys("a + b = b + a"), ["b"])
            for q in ("a+b=a+b", "A+b=b+a", "aa+b=b+a", "a+b=b+aa"):
                self.assertFalse(keys(q))
        with patch.object(monitor_data, "claim_index") as fetch:
            search(self.home, "", "a+b=b+a", "projects")
            fetch.assert_not_called()

    def test_visible_lean_signature_search_only_returns_the_matched_header(self):
        header = "theorem Main.swap (a b : Nat) : a + b = b + a"
        targets = {
            key: dict(
                workspace="main", file=f"{key}.lean", decl="Main.swap", header=text + " := by secret_body"
            )
            for key, text in {
                "a": header,
                "b": header.replace("Nat", "Int"),
                "hidden": header.replace("Nat", "Rat"),
            }.items()
        }
        (self.db.project / ".proof-project.json").write_text(encode(dict(targets=targets)))
        for scope in ("project", "projects"):

            def hits(text):
                return search(self.home, self.run, text, scope, catalog=True)["results"]

            for text in (header, "(a b : Nat) : a+b=b+a", "（a b：Nat）：a＋b＝b＋a"):
                (item,) = hits(text)
                self.assertEqual((item["key"], item["statement"]), ("a", header))
                self.assertNotIn("header", item)
                self.assertNotIn("secret_body", encode(item))
            for text in (
                "(a b : Rat) : a+b=b+a",
                "theorem Main.swap (a b : Int) : a+b=a+b",
                "theorem Main.swap (a b : Nat) : a + b = b",
                "(a b : nat) : a+b=b+a",
                "a₁+b=b+a",
            ):
                self.assertEqual(hits(text), [])
            self.assertEqual({i["key"] for i in hits("Main.swap")}, {"a", "b"})
            with patch.object(monitor_data, "_local_owner", return_value=False):
                if scope == "projects":
                    self.assertFalse(hits(header))
        self.assertFalse(search(self.home, self.run, header, "projects")["results"])

    def test_project_catalog_search_respects_ownership_and_model_scope(self):
        index = {
            "goals": {
                "a": dict(decl="Main.answer", display_id="T01", statement="A"),
                "b": dict(decl="Main.answer_refutation", refutes="a"),
            }
        }
        with patch.object(monitor_data, "claim_index", return_value=index) as fetch:

            def query(text):
                return search(self.home, "", text, "projects", catalog=True)["results"]

            self.assertFalse(
                self.tools.lookup(dict(kind="lookup", scope="projects", query="Main.answer"))["results"]
            )
            self.assertFalse(query("ordinary"))
            fetch.assert_not_called()
            for text in ("Main.answer", "Main.answer_refutation", "t01"):
                (item,) = query(text)
                self.assertEqual((item["kind"], item["run"], item["key"]), ("claim", self.run, "a"))
            with patch.object(monitor_data, "_local_owner", return_value=False):
                self.assertFalse(query("Main.answer"))

    def test_catalog_keeps_reused_claims_and_legacy_source_blocks_separate(self):
        pin = dict(name="Natural", version=1)
        index = dict(
            goals={"a": dict(decl="Main.answer", display_id="T01", statement="A")},
            proof_dependencies=dict(nodes={"prior": dict(decl="Main.old", display_id="L01")}),
            external_blocks=[dict(id="lib", display_id="T02", decl="Main.even", preset=pin)],
        )
        with patch.object(monitor_data, "claim_index", return_value=index) as fetch:
            imports = dict(public={"Main.even": {}})
            (self.db.project / ".proof-project.json").write_text(encode(dict(imports=imports)))
            for term in ("t02", "Main.even", "even"):
                (item,) = search(self.home, self.run, term, "projects", catalog=True)["results"]
                self.assertEqual((item["kind"], item["key"], item["preset"]), ("block", "lib", pin))
            (prior,) = search(self.home, self.run, "L01", "projects", catalog=True)["results"]
            self.assertEqual((prior["kind"], prior["key"]), ("claim", "prior"))
            fetch.assert_called_with(self.home, self.run, include_dependencies=True)
            with patch.object(monitor_data, "_local_owner", return_value=False):
                self.assertFalse(search(self.home, self.run, "T02", "projects", catalog=True)["results"])
            fetch.reset_mock()
            self.assertFalse(search(self.home, self.run, "T02", "projects")["results"])
            fetch.assert_not_called()

    def test_mathlib_short_name_confirms_all_candidates_before_substrings(self):
        with patch("tenon_runtime.pilot_tools.LeanTools") as mock:
            tools = mock.return_value
            longer = {"name": "Finset.sum_range_succ_mul_sum_range_succ"}
            tools.search.return_value = dict(
                results=[
                    {"matches": [longer]},
                    {
                        "matches": [
                            dict(name=f"{ns}.prod_range_succ", module="Mathlib.Basic")
                            for ns in ("Finset", "List", "FalseHit")
                        ]
                    },
                ]
            )
            tools.types.return_value = dict(
                diagnostics=[],
                results=[
                    dict(name="Finset.sum_range_succ", type="first"),
                    dict(name="List.sum_range_succ", type="second"),
                    dict(name="FalseHit.sum_range_succ", error="unavailable"),
                ],
            )
            hits = _mathlib_hits(self.home, "sum_range_succ", probe=False)
            self.assertEqual(
                [i["name"] for i in hits], ["Finset.sum_range_succ", "List.sum_range_succ", longer["name"]]
            )
            self.assertEqual(tools.search.call_args.kwargs["queries"], ["sum_range_succ", "prod_range_succ"])
            tools.types.assert_called_once_with(
                self.home,
                ["Finset.sum_range_succ", "List.sum_range_succ", "FalseHit.sum_range_succ"],
                header="import Mathlib.Basic",
            )
            tools.definition.assert_not_called()

    def test_mathlib_short_name_outranks_unqualified_prefix(self):
        hits = [dict(name=name, file=None, line=None, text="x") for name in ("foo_extra", "Finset.foo")]
        with (
            patch("tenon_runtime.pilot_tools.monitor_report.workspace", return_value=self.home),
            patch("tenon_runtime.pilot_tools._mathlib_hits", return_value=hits),
        ):
            results = search(self.home, self.run, "foo", "mathlib")["results"]
            self.assertEqual([r["decl"] for r in results], ["Finset.foo", "foo_extra"])

    def test_exact_mathlib_cache_is_local_success_only_and_tracks_imports(self):
        from concurrent.futures import ThreadPoolExecutor

        query = "Finset.sum_range_succ"
        package = self.home / ".lake/packages/mathlib"
        files = [
            self.home / "lean-toolchain",
            self.home / "lake-manifest.json",
            package / "Mathlib/Basic.lean",
            package / ".lake/build/lib/lean/Mathlib/Basic.olean",
        ]
        for path in files:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("original")
        with patch("tenon_runtime.pilot_tools.LeanTools") as mock:
            tools = mock.return_value
            tools.search.return_value = dict(
                results=[
                    {"matches": []},
                    {"matches": [dict(name="Finset.prod_range_succ", module="Mathlib.Basic")]},
                ]
            )
            tools.definition.return_value = dict(ok=False, matches=[])
            self.assertEqual(_mathlib_hits(self.home, query, probe=False), [])
            tools.definition.return_value = dict(ok=True, type="good", matches=[])
            with ThreadPoolExecutor(max_workers=4) as pool:
                hits = list(pool.map(lambda _: _mathlib_hits(self.home, query), range(4)))
            self.assertEqual(tools.search.call_count, 2)
            self.assertEqual(tools.definition.call_count, 2)
            hits[0][0]["text"] = "altered"
            self.assertEqual(_mathlib_hits(self.home, query)[0]["text"], "good")
            for index, path in enumerate(files, 3):
                path.write_text("updated revision")
                _mathlib_hits(self.home, query)
                self.assertEqual(tools.definition.call_count, index)
            _mathlib_hits(self.home / "other", query)
            self.assertEqual(tools.definition.call_count, 7)

    def test_qualified_mathlib_name_reuses_only_confirmed_signature_for_same_revision(self):
        with (
            patch("tenon_runtime.pilot_tools.LeanTools") as mock,
            patch("tenon_runtime.pilot_tools._mathlib_revision", return_value="v1") as stamp,
        ):
            tools = mock.return_value
            longer = dict(name="Finset.sum_range_succ_long")
            tools.search.return_value = dict(
                results=[
                    dict(matches=[longer]),
                    dict(
                        matches=[
                            dict(name=f"{ns}.prod_range_succ", module="Mathlib." + ns)
                            for ns in ("Finset", "List")
                        ]
                    ),
                ]
            )
            tools.types.return_value = dict(
                diagnostics=[],
                results=[
                    dict(name="Finset.sum_range_succ", type="sum"),
                    dict(name="List.sum_range_succ", type="list"),
                ],
            )
            _mathlib_hits(self.home, "sum_range_succ")
            query = "Finset.sum_range_succ"
            first, suffix = _mathlib_hits(self.home, query)
            self.assertEqual((first["text"], suffix), ("sum", longer))
            tools.definition.assert_not_called()
            stamp.return_value = "v2"
            tools.definition.return_value = dict(ok=True, type="updated", matches=[])
            self.assertEqual(_mathlib_hits(self.home, query)[0]["text"], "updated")
            tools.definition.assert_called_once()

    def test_generated_mathlib_declaration_needs_exact_lean_confirmation(self):
        query = "Finset.sum_range_succ"
        with patch("tenon_runtime.pilot_tools.LeanTools") as mock:
            tools = mock.return_value
            longer = {"name": query + "_mul_sum_range_succ"}

            def results(*args, **kwargs):
                return dict(
                    results=[
                        {"matches": [longer]},
                        {"matches": [dict(name="Finset.prod_range_succ", module="Mathlib.Finset.Basic")]},
                    ]
                )

            tools.search.side_effect = results
            tools.definition.return_value = dict(ok=True, type="checked by Lean", matches=[])
            self.assertEqual(_mathlib_hits(self.home, query, probe=False)[0]["name"], query)
            tools.definition.assert_called_once_with(
                self.home, query, library="mathlib", header="import Mathlib.Finset.Basic"
            )
            tools.definition.return_value = dict(ok=False, type="unusable", matches=[])
            self.assertEqual(_mathlib_hits(self.home, query), [longer])
            tools.definition.reset_mock()
            tools.search.side_effect = None
            tools.search.return_value = dict(results=[dict(matches=[])])
            for text in ("Finset.part", "Bad.name; #check foo"):
                self.assertEqual(_mathlib_hits(self.home, text, probe=False), [])
            tools.definition.assert_not_called()
            tools.close.assert_called()

    def test_installed_mathlib_search_does_not_rebind_workspace(self):
        from tenon_runtime import presets

        with (
            patch("tenon_runtime.pilot_tools.monitor_report.workspace") as project,
            patch.object(presets, "mathlib_environment", side_effect=RunError("missing")),
        ):
            with self.assertRaisesRegex(RunError, "本机 Mathlib"):
                search(self.home, self.run, "Finset.card", "system_mathlib")
            project.assert_not_called()

    def test_scope_readonly_and_sources(self):
        original = self.db.database.read_bytes()
        self.tools.lookup(dict(kind="lookup", scope="projects", query="Sample"))
        self.assertEqual(self.tools.project_sources[0]["run"], self.run)
        self.assertEqual(self.inspect("overview")["goals"], 3)
        self.assertEqual(self.inspect("overview")["blocked"], 1)
        self.assertEqual(self.inspect("claims", "root")["items"][0]["depends"]["items"], ["a", "b"])
        (item,) = self.inspect("claims", "a")["items"]
        self.assertEqual(item["used_by"]["items"], ["root"])
        result = self.inspect("blocked")
        self.assertEqual(result["items"][0]["blocked"], "missing lemma")
        self.assertEqual(self.tools.project_sources[0]["key"], "a")
        self.assertNotIn("hidden", encode(self.inspect("claims")))
        self.assertNotIn("example.org", encode(self.tools.project_sources))
        self.assertFalse([s for s in self.tools.project_sources if s["kind"] == "project"])
        self.assertFalse((self.db.path / "references.sqlite3").exists())
        self.assertEqual(self.db.database.read_bytes(), original)
        with self.assertRaises(RunError):
            pilot_web.check_query("My very long private theorem statement", self.tools, [], [])

    def test_denied_unsupported_and_project_scoped_queries(self):
        for op in [
            self.op("lean", "../config"),
            self.op("delete"),
            self.op("claims", "hidden"),
            self.op("claims", start=True),
            dict(kind="find_verified", run="", query=""),
            dict(kind="project_trends", weeks=13),
            dict(kind="project_trends", weeks=True),
            dict(self.op("overview"), run="../projects"),
        ]:
            with self.subTest(op=op), self.assertRaises(RunError):
                self.tools.lookup(op)
        with patch.object(monitor_data, "_local_owner", return_value=False):
            with self.assertRaises(RunError):
                self.inspect("overview")
            self.assertEqual(self.tools.lookup(dict(kind="project_trends", weeks=1))["weeks"][0]["active"], 0)
        with self.assertRaises(RunError):
            PilotTools(self.home, self.run, [], "Show all").lookup(self.op("overview"))
        self.assertFalse(self.tools.project_sources)

    def test_home_links_are_scoped_to_actual_accessible_reply_sources(self):
        other = Journal.new(self.home)
        other.init(SimpleNamespace(goal="a"), "", {"plan": "plan.json"})
        other.project.mkdir()
        (other.project / "plan.json").write_text(encode(dict(goals={"a": self.goals["a"]})))
        ids = (self.run, other.id)

        def links(text):
            sources = [dict(kind="delivery", run=run) for run in ids]
            m = dict(role="pilot", text=text, card=dict(project_sources=sources))
            pilot_projects.link_claims(self.home, [m])
            return [(r["run"], r["key"]) for r in m.get("claim_refs", [])]

        self.assertEqual(links("[[claim:a]] [[claim:b]] [[claim:hidden]]"), [(self.run, "b")])
        self.assertEqual(links(f"[[project:{other.id}:claim:a]]"), [(other.id, "a")])
        self.assertFalse(links(f"[[project:{other.id}:claim:b]]"))
        self.assertFalse(links("[[project:19990101-000000-0123456789:claim:a]]"))
        with patch.object(monitor_data, "_local_owner", return_value=False):
            self.assertFalse(links(f"[[project:{other.id}:claim:a]] [[claim:b]]"))
        # A deleted source must not silently redirect an ambiguous old link.
        (other.project / "plan.json").unlink()
        self.assertFalse(links("[[claim:a]]"))
        self.assertEqual(links(f"[[project:{self.run}:claim:a]]"), [(self.run, "a")])

    def test_inline_targets_survive_source_limit_and_follow_up_without_tool_replay(self):
        self.inspect("claims", "a")
        self.tools._cite(
            {}, [dict(kind="claim", run=f"20000101-000000-{i:010x}", key="a") for i in range(12)]
        )
        self.assertEqual(len(self.tools.project_sources), 10)
        text = f"[[project:{self.run}:claim:a]]"
        card = pilot_projects.claim_scope(
            dict(project_sources=self.tools.project_sources), text, self.tools.project_runs, []
        )
        self.assertEqual(card["claim_runs"], [self.run])
        new = pilot_projects.claim_scope(None, text, set(), [dict(card=card), dict(role="user")])
        m = dict(role="pilot", text=text, card=new)
        pilot_projects.link_claims(self.home, [m])
        self.assertEqual(m["claim_refs"][0]["run"], self.run)
        self.assertIsNone(pilot_projects.claim_scope(None, text, set(), []))

    def test_references_have_real_lines_without_indexing(self):
        self.assertEqual(self.inspect("papers")["items"], [])
        self.assertFalse((self.db.path / "references.sqlite3").exists())
        article = "Test manuscript\nTheorem 1. A theorem\nArgument at line three\npassword=my-secret"
        info = references.dispatch(
            self.home,
            dict(run=self.run, action="upload", file=dict(name="memo.txt", content=article), auto=False),
        )
        path = self.db.path / "references.sqlite3"
        before = path.read_bytes()
        with patch.object(references, "_upgrade", side_effect=AssertionError):
            (record,) = self.inspect("papers", query="Argument")["items"]
            self.assertEqual(record["line"], 3)
            result = self.inspect("papers", key=record["id"], start=3)
            self.assertEqual(result["lines"][0], "Argument at line three")
            self.assertNotIn("my-secret", encode(result))
            ref = self.tools.project_sources[0]
            self.assertEqual((ref["kind"], ref["key"], ref["line"]), ("reference", info["id"], 3))
            self.assertEqual(ref["digest"], info["files"][0]["digest"])
            edition = info["id"] + ":" + ref["digest"]
            self.assertEqual(self.inspect("papers", key=edition, start=3)["lines"], result["lines"])
            with self.assertRaises(RunError):
                self.inspect("papers", key=info["id"] + ":" + "a" * 64, start=3)
        self.assertEqual(before, path.read_bytes())
        path.rename(path.with_suffix(".old"))
        path.symlink_to(path.with_suffix(".old"))
        with self.assertRaises(RunError):
            self.inspect("papers")

    def test_chat_permission_is_scoped_to_user_request_thread_and_connection(self):
        with pilot._store(self.home) as db:
            for run, archived, route, text in [
                (self.run, False, None, "allowed /Users/someone/private"),
                (self.run, False, "api:0123456789abcdef:other", "unrelated-api"),
                (self.run, True, None, "archived"),
                ("", False, None, "other chat"),
            ]:
                thread = pilot._thread(db, run, "", create=True)["id"]
                db.execute(
                    "UPDATE threads SET archived=?,session_model=? WHERE id=?", (archived, route, thread)
                )
                db.execute(
                    "INSERT INTO messages(thread,time,role,text,files) VALUES(?,?,?,?,?)",
                    (thread, now(), "user", text, encode([dict(name="secret", content="private file")])),
                )
        for text in [
            f"Review progress [{self.run}]",
            f"不要查看对话 [{self.run}]",
            "show project chat",
            f"Do not read chat for {self.run}",
            f"> read chat {self.run}",
            f"阅读以下内容：`查看对话 {self.run}`",
        ]:
            with self.subTest(text=text), self.assertRaises(RunError):
                PilotTools(self.home, "", [], text).lookup(self.op("chat"))
        for text in [f"查看项目对话 [{self.run}]", "Show chat for Sample problem"]:
            tools = PilotTools(self.home, "", [], text)
            (item,) = tools.lookup(self.op("chat"))["result"]["items"]
            self.assertEqual(item["excerpt"], "allowed …")
            self.assertEqual(tools.project_sources[0]["message"], 1)
            self.assertNotIn("private file", encode(tools.private_results))

    def test_local_weeks_use_deltas_and_partial_coverage(self):
        today = datetime.now().astimezone()
        monday = today - timedelta(days=today.weekday())
        with self.db.connect(write=True) as db:
            db.execute("DELETE FROM events")
            for days, kind, data in [
                (-15, "token_usage", dict(thread_id="sample", total=100)),
                (-7, "model_request", {}),
                (-7, "token_usage", dict(thread_id="sample", total=150)),
                (0, "model_request", {}),
                (0, "token_usage", dict(thread_id="sample", total=160)),
                (0, "token_usage", dict(thread_id="sample", total=160)),
                (0, "accepted", {}),
                (0, "state", dict(state="completed")),
                (0, "state", dict(state="completed")),
            ]:
                day = (monday + timedelta(days=days)).isoformat()
                db.execute("INSERT INTO events(kind,time,data) VALUES(?,?,?)", (kind, day, encode(data)))
        result = self.tools.lookup(dict(kind="project_trends", weeks=2))
        first, second = result["weeks"]
        self.assertEqual((first["tokens"], second["tokens"]), (50, 10))
        self.assertEqual((second["created"], second["calls"], second["accepted_events"]), (1, 1, 1))
        self.assertEqual(second["completed"], 1)
        self.assertEqual(second["projects"][0]["run"], self.run)
        self.assertNotIn("thread_id", encode(result))

    def test_examples_are_excluded_until_explicitly_named_by_id(self):
        trend = dict(kind="project_trends", weeks=1)
        search = dict(kind="find_verified", run="", query="missing")
        for manifest in ({"imports": {"demo": self.run}}, {"exampleHistory": [self.run]}):
            (self.home / "collections.json").write_text(
                encode(dict(version=1, groups=[], members={}, **manifest))
            )
            for message in ("Review my work", f"[[{self.run}]]", f"wrong ID [{self.run}x]"):
                tools = PilotTools(self.home, "", [], message)
                self.assertNotIn("requested_projects", tools.context([], fresh=True))
                self.assertEqual(tools.lookup(trend)["weeks"][0]["active"], 0)
                self.assertEqual(tools.lookup(search)["scanned"], 0)
                with self.assertRaises(RunError):
                    tools.lookup(dict(search, run=self.run))
            explicit = PilotTools(self.home, "", [], f"Review Sample problem [{self.run} ]")
            self.assertEqual(explicit.context([], fresh=True)["requested_projects"], [self.run])
            self.assertEqual(explicit.lookup(trend)["weeks"][0]["active"], 1)
            self.assertEqual(explicit.lookup(search)["scanned"], 1)

    def test_connection_bound_material_is_not_forwarded_to_a_new_provider(self):
        (self.home / "connections.json").write_text(
            encode(
                dict(
                    connections=[],
                    defaults={"model": "api:0123456789abcdef:other"},
                    version=1,
                )
            )
        )
        self.assertEqual(self.inspect("overview")["goals"], 3)
        for section in ("chat", "lean", "papers"):
            with self.subTest(section=section), self.assertRaisesRegex(RunError, "连接"):
                self.inspect(section)

    def test_loop_attaches_server_targets_to_the_final_reply(self):
        with pilot._store(self.home) as db:
            key = pilot._thread(db, "", "", create=True)["id"]
            req = pilot._Request(self.home, "", key, {}, language="en")
            db.execute("UPDATE threads SET pending=?,pid=? WHERE id=?", (req.token, os.getpid(), key))
            db.execute(
                "INSERT INTO messages(thread,time,role,text,request_id) VALUES(?,?,?,?,?)",
                (key, now(), "user", f"Review Sample problem [{self.run}]", uuid4().hex),
            )
        replies = [
            ("session", dict(message="", action=self.op("claims", "a"))),
            ("session", dict(message="A missing lemma.", action=dict(kind="reply", suggestions=[]))),
        ]
        with (
            patch.object(pilot, "_client", return_value=nullcontext(SimpleNamespace())),
            patch.object(req, "_turn", side_effect=replies) as turn,
        ):
            reply, card, _ = req._answer()
            self.assertIn("inspect_project", turn.call_args_list[0].args[3])
        self.assertEqual(reply, "A missing lemma.")
        self.assertEqual(card["type"], "research")
        (source,) = card["project_sources"]
        self.assertEqual((source["kind"], source["run"], source["key"]), ("claim", self.run, "a"))
        self.assertNotIn("missing lemma", encode(card))
