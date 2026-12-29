"""End-to-end boundaries for model-selected, versioned lookup tools."""

import json
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.cli import parser
from tenon_runtime.codex import _matches
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import (
    bounded_result,
    manager_request,
    new_input,
    owner_request,
    proof_request,
    tool_actions,
)
from tenon_runtime.report import review, markdown
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal, RunError, encode
from tenon_runtime.tool_cli import _params
from tenon_runtime.tools import TOOLS, validate


class PresetTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = db = Journal.new(Path(tmp.name).resolve())
        self.paper = db.path / "sample.tex"
        self.paper.write_text("\\begin{lemma}\\label{sample}\nprivate sample content\n\\end{lemma}\n")
        source = new_input(db.path / "input", "root", self.paper, "problem", "leanprover/lean4:v4.35.0")
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=15,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.runner = Supervisor(db)
        self.runner.project = project

    def test_manager_reads_use_shared_guard_and_keep_trace_free_of_contents(self):
        runner = self.runner
        ready = runner.project.next()["ready"]
        report = dict(state="open", ready=ready)
        seen = []

        def respond(prompt):
            data = json.loads(prompt.splitlines()[-1])
            seen.append(data)
            if len(seen) == 1:
                return dict(message="lines", action=dict(kind="read", start=2, end=2))
            if len(seen) == 2:
                return dict(
                    message="label",
                    action=dict(
                        kind="source.read", label="sample", section="", include=["statement"], cursor=""
                    ),
                )
            return dict(message="end", action=dict(kind="reply"))

        # Only a successful send on the same thread acknowledges the paper.
        # Mock the transport so the normal delivery checks actually run.
        class Client:
            def __init__(self, directory, *, model, on_event, **kwargs):
                self.cwd, self.model, self.emit = directory, model, on_event

            def turn(self, prompt, schema, *, thread_id, **kwargs):
                if not thread_id:
                    self.emit("thread_started", dict(thread_id="fixture"))
                return thread_id or "fixture", respond(prompt)

        with (
            runner._session("manager:problem") as session,
            patch("tenon_runtime.runtime.Codex", Client),
            patch.object(runner.queue, "commit", wraps=runner.queue.commit) as writer,
        ):
            runner._plan(session, report, ready, 3)
        self.assertEqual(writer.call_count, 1)  # only the final control action
        self.assertIn("excerpt", seen[0]["manuscript"])
        self.assertTrue(seen[1]["manuscript"]["unchanged"])
        self.assertNotIn("excerpt", seen[2]["manuscript"])
        self.assertEqual(seen[1]["feedback"]["result"]["excerpt"], [[2, "private sample content"]])
        self.assertEqual(seen[2]["feedback"]["result"]["statement"], dict(start=1, end=3))
        logged = [e["data"] for e in self.db.events() if e["kind"] == "tool_call"]
        reads = [e for e in logged if e["origin"] == "model"]
        self.assertEqual([e["view"] for e in reads], ["lines", "label"])
        self.assertNotIn("private sample content", encode(logged))
        for event in reads:
            for field in ("outer_wait_ms", "queue_ms", "auth_ms", "load_ms", "execute_ms", "result_bytes"):
                self.assertGreaterEqual(event[field], 0)
        summary = review(self.db)
        self.assertEqual(summary["requested_tools"]["source.read"]["calls"], 2)
        self.assertNotIn("task.context", summary["requested_tools"])
        self.assertIn("模型主动调用的工具", markdown(summary))

    def test_manager_type_query_releases_reader_and_reports_lean_wait(self):
        runner = self.runner
        ready = runner.project.next()["ready"]
        report = dict(state="open", ready=ready)
        actions = [
            dict(
                message="type",
                action=dict(
                    kind="lean.definition", task="problem", workspace="main", name="Nat", mode="type"
                ),
            ),
            dict(message="end", action=dict(kind="reply")),
        ]

        def lookup(*args, **kwargs):
            self.assertEqual(runner.queue.active, 0)
            return dict(name="Nat", type="Type", ok=True, matches=[])

        with (
            patch.object(runner.agents, "turn", side_effect=actions),
            patch("tenon_runtime.lean.LeanTools.definition", side_effect=lookup) as definition,
        ):
            runner._direct(report, ready, "problem")
        definition.assert_called_once()
        self.assertEqual(runner.queue.active, 0)
        summary = review(self.db)
        metrics = summary["requested_tools"]["lean.definition"]
        for field in ("lean_wait_ms", "lean_queue_ms", "lean_close_ms", "lean_hold_ms", "lean_relock_ms"):
            self.assertGreaterEqual(metrics[field], 0)
        self.assertEqual(metrics["lean_shared"], 0)
        self.assertIn("Lean 等待 ms", markdown(summary))

    def test_outline_isolated_by_actor_and_version(self):
        agents = self.runner.agents
        first = agents.manuscript("owner", self.paper)
        self.assertEqual(agents.manuscript("manager:a", self.paper), first)
        # Preparing a preview does not acknowledge delivery.
        self.assertEqual(agents.manuscript("owner", self.paper), first)
        self.paper.write_text("new")
        changed = agents.manuscript("owner", self.paper)
        self.assertNotEqual(first["version"], changed["version"])
        self.assertEqual(changed["excerpt"], [[1, "new"]])

    def test_immutable_upload_does_not_queue_behind_workspace_commit(self):
        runner = self.runner
        runner.config["input"] = "paper"
        ready = runner.project.next()["ready"]
        turns = [
            dict(message="read", action=dict(kind="read", start=1, end=2)),
            dict(message="done", action=dict(kind="reply")),
        ]
        with (
            runner._session("manager:problem") as session,
            patch.object(runner.agents, "turn", side_effect=turns),
            patch.object(runner.queue, "read", wraps=runner.queue.read) as read,
            patch.object(runner.queue, "commit", wraps=runner.queue.commit) as commit,
        ):
            runner._plan(session, dict(state="open", ready=ready), ready, 3)
        self.assertEqual(read.call_count, 1)  # initial planning context
        self.assertEqual(commit.call_count, 1)  # final control action
        self.assertEqual(
            len(
                [
                    e
                    for e in self.db.events()
                    if e["kind"] == "tool_call" and e["data"]["tool"] == "source.read"
                ]
            ),
            1,
        )

    def test_submit_passes_exact_revision_without_reopening_preview(self):
        runner = self.runner
        runner.project.declare(
            "problem",
            dict(
                workspace="main",
                file="Main/Test.lean",
                decl="Main.sample",
                header="import Init\ntheorem Main.sample : True := by",
            ),
        )
        (job,) = self.db.assign(
            [dict(agent="prover:problem", goal="problem", workspace="main", instruction="test")]
        )
        turns = [
            dict(message="edit", proof=dict(kind="proof.edit", proof="sentinel", check=True)),
            dict(message="submit", proof=dict(kind="proof.submit")),
        ]
        with (
            patch.object(runner.agents, "turn", side_effect=turns) as model,
            patch("tenon_runtime.lean.LeanTools.check", return_value=dict(ok=True, diagnostics=[])),
        ):
            runner._propose(job)
        payload = json.loads(model.call_args.args[2][0].splitlines()[-1])
        self.assertEqual(payload["tool_result"]["result"]["check"]["revision"], 1)
        self.assertNotIn("text", payload["context"]["draft"])
        self.assertEqual(self.db.pending()[0]["result"]["revision"], 1)
        self.assertEqual(
            len(
                [
                    e
                    for e in self.db.events()
                    if e["kind"] == "tool_call" and e["data"]["tool"] == "proof.read"
                ]
            ),
            1,
        )

    def test_mathlib_read_during_commit_keeps_live_assignment_checks(self):
        runner = self.runner
        (job,) = self.db.assign(
            [dict(agent="prover:problem", goal="problem", workspace="main", instruction="test")]
        )
        package = runner.project._workspace("main") / ".lake/packages/mathlib/Mathlib"
        package.mkdir(parents=True)
        (package / "Sample.lean").write_text("def Sample.one := 1\n")
        with runner._session(job["agent"], job) as s, ThreadPoolExecutor(2) as pool:
            s._queue = runner.queue
            with runner.queue.commit(), patch.object(runner.project, "show", side_effect=AssertionError):
                future = pool.submit(
                    s._model_call,
                    "lean.search",
                    queries=["Sample.one"],
                    library="mathlib",
                    view="declarations",
                )
                found = future.result(timeout=3)
                self.assertEqual(found["results"][0]["matches"][0]["name"], "Sample.one")
                self.assertEqual(
                    [e["kind"] for e in self.db.events() if e["data"].get("tool") == "lean.search"],
                    ["tool_started", "tool_call"],
                )
                self.db.job(job, "released")
                with self.assertRaises(RunError):
                    s._model_call("lean.search", query="Sample.one", library="mathlib")
            with patch.object(runner.queue, "read", wraps=runner.queue.read) as guard:
                for name, kwargs in [
                    ("lean.search", {"library": "all"}),
                    ("file.read", {"library": "project"}),
                    ("lean.definition", {"library": "mathlib", "mode": "type"}),
                    ("lean.check", {}),
                ]:
                    with self.assertRaises(RunError):
                        s._model_call(name, **kwargs)
                self.assertEqual(guard.call_count, 4)

    def test_legacy_and_extended_model_actions(self):
        tools = [v.public() for v in TOOLS.values() if "prover" in v.roles]
        _, schema = proof_request({}, {"instruction": ""}, None, None, tools=tools)

        def ok(kind, **args):
            return _matches(dict(message="test", proof=dict(kind=kind, **args)), schema)

        self.assertTrue(ok("lean.search", query="one", library="mathlib"))
        self.assertTrue(
            ok("lean.search", queries=["one", "two"], library="mathlib", view="declarations", module="")
        )
        self.assertTrue(ok("lean.definition", name="Main.x", mode="source", depth=2, library="project"))
        self.assertTrue(ok("proof.edit", proof="sentinel", check=True))
        self.assertFalse(ok("proof.edit", proof="sentinel", check=1))
        self.assertFalse(ok("lean.search", queries=[1], library="project", view="text", module=""))
        self.assertFalse(ok("proof.edit", proof="sentinel", check=True, task="other"))
        choose = {"anyOf": tool_actions([TOOLS["task.context"].public()], planning=True)}
        self.assertTrue(
            _matches(dict(kind="task.context", task="other", view="interfaces", since=""), choose)
        )
        _, owner = owner_request(self.runner.config, {}, {"lines": 3}, {}, [], [], None, phase="intake")
        self.assertTrue(
            _matches(
                dict(
                    message="",
                    action=dict(
                        kind="source.read",
                        label="sample",
                        section="",
                        include=["statement", "proof", "refs"],
                        cursor="",
                    ),
                ),
                owner,
            )
        )
        self.assertFalse(_matches(dict(message="", action=dict(kind="proof.edit", proof="x")), owner))

    def test_internal_context_skips_walk_without_losing_explicit_file_access(self):
        project = self.runner.project
        (project.root / "main" / "Sample.lean").write_text("-- source")
        with self.runner._session("manager:problem") as manager:
            with patch("tenon_runtime.proof.os.walk", side_effect=AssertionError("walk")):
                ctx = manager.call("task.context", task="problem")
            self.assertNotIn("files", ctx["workspaces"]["main"])
            self.assertIn("lean_lib", ctx["workspaces"]["main"]["config"])
            found = manager._model_call("file.list", workspace="main", library="project")
            self.assertIn("Sample.lean", found["files"])
        self.assertIn("Sample.lean", project.context("problem")["workspaces"]["main"]["files"])

    def test_named_blocks_without_repeating_inputs_or_recent_unrelated_signatures(self):
        checked = {"Main." + k: dict(header=k) for k in ("one", "two", "three", "oneMore")}
        checked.update({f"Main.other{i}": dict(header="unrelated") for i in range(1000)})
        ctx = dict(task=dict(statement="Main.one", steps=["three"]), interfaces={"shared": "three"})
        result = self.runner.project.block_hints(checked, ctx, "re-use Main.two.", "call one")
        self.assertEqual([item["decl"] for item in result], ["Main.one", "Main.two"])

    def test_prover_continuation_does_not_echo_draft_or_repeat_static_inputs(self):
        draft = dict(
            revision=7,
            base="hash",
            text="x" * 50000,
            proof="saved",
            stale=False,
            check=dict(ok=False, revision=7, diagnostics=["fix"]),
        )
        feedback = bounded_result("proof.edit", draft)
        self.assertFalse(feedback["truncated"])
        self.assertEqual(feedback["result"]["check"], draft["check"])
        self.assertNotIn("proof", feedback["result"])
        self.assertIn("proof", bounded_result("proof.read", draft)["result"])
        context = dict(
            task=dict(id="a", action="prove"),
            target=dict(header="fixed target"),
            interfaces={"q": "signature"},
            submit_checked=True,
            draft={k: draft[k] for k in ("revision", "base", "stale")},
        )
        args = (context, dict(instruction="current"), "old", "earlier")
        brief, shape = proof_request(*args, result=feedback, continuation=True)
        payload = json.loads(brief.splitlines()[-1])
        self.assertEqual(payload["context"]["task"]["id"], "a")
        self.assertEqual(payload["context"]["draft"]["revision"], 7)
        self.assertNotIn("fixed target", brief)
        self.assertNotIn("earlier", brief)
        self.assertEqual(payload["tool_result"], feedback)
        full, after = proof_request(dict(context, draft=draft), *args[1:], result=feedback)
        self.assertEqual(shape, after)
        self.assertIn("fixed target", full)
        self.assertIn("saved", full)
        self.assertIn("signature", full)
        self.assertLess(len(full), len(draft["text"]))

    def test_manager_projection_preserves_controls_and_contract(self):
        task = dict(id="a", action="split", statement="unique text")
        shared = [dict(id="f", decl="Main.value", kind="definition", statement="irrelevant")]
        ctx = dict(task=task, manager=dict(level=0, reusable=shared))
        args = (dict(state="open", ready=[task]), {"a": ctx}, [], [], [], None, {"note": "read"})
        full, shape = manager_request(
            *args,
            proposals=[dict(goal="other", message="unrelated"), dict(keep="other", message="rename helper")],
        )
        brief, after = manager_request(*args, continuation=True)
        self.assertEqual(shape, after)
        self.assertEqual(full.count("unique text"), 1)
        self.assertNotIn("unique text", brief)
        self.assertIn("Main.value", full)
        self.assertNotIn("irrelevant", full)
        self.assertIn("rename helper", full)
        self.assertNotIn("unrelated", full)
        self.assertEqual(json.loads(brief.splitlines()[-1])["feedback"], {"note": "read"})
        self.assertEqual(ctx["manager"]["reusable"][0]["id"], "f")
        route = next(
            x["properties"]
            for x in shape["properties"]["action"]["anyOf"]
            if x["properties"]["kind"]["enum"] == ["route"]
        )
        self.assertIn("hint", route["children"]["items"]["required"])

    def test_only_root_receives_whole_inventory_and_outline(self):
        paper = dict(outline=True, excerpt=[[1, "paper-outline"]], version="v1", lines=5000)
        scope = dict(
            request="requested",
            instruction="shared constraint",
            assumptions="given",
            items=[dict(goal="x", statement="other deliverable")],
        )

        def prompt(level):
            task = dict(id="a", action="prove", source="paper line 25")
            ctx = dict(task=task, manager=dict(level=level))
            return manager_request(dict(state="open"), {"a": ctx}, [], [], [], paper, "", mandate=scope)[0]

        root, child = prompt(0), prompt(1)
        self.assertIn("paper-outline", root)
        self.assertIn("other deliverable", root)
        self.assertNotIn("paper-outline", child)
        self.assertNotIn("other deliverable", child)
        self.assertIn("paper line 25", child)
        self.assertIn("shared constraint", child)
        self.assertIn("given", child)

    def test_batch_feedback_is_bounded_structured_and_fair(self):
        rows = [
            dict(query=str(i), truncated=False, matches=[dict(line=n, text="字" * 500) for n in range(100)])
            for i in range(12)
        ]
        response = bounded_result("lean.search", dict(results=rows, truncated=False))
        self.assertTrue(response["truncated"])
        data = response["result"]
        self.assertLessEqual(len(encode(data)), 24000)
        self.assertEqual([r["query"] for r in data["results"]], [str(i) for i in range(12)])
        self.assertTrue(all(r["matches"] and r["truncated"] for r in data["results"]))
        self.assertFalse(rows[0]["truncated"])
        self.assertEqual(bounded_result("simple", {"v": 0})["result"], {"v": 0})

    def test_cli_shares_validated_parameters(self):
        cli = parser()
        for argv, expected in [
            (
                ["lean", "search", "--queries", '["q","p"]', "--view", "declarations", "--module", "A"],
                dict(queries=["q", "p"], view="declarations", module="A"),
            ),
            (
                ["lean", "definition", "--name", "A.B", "--mode", "source", "--depth", "1"],
                dict(name="A.B", mode="source", depth=1),
            ),
            (
                ["source", "read", "--label", "sample", "--include", '["statement","refs"]'],
                dict(label="sample", include=["statement", "refs"]),
            ),
            (["proof", "edit", "--proof", "sentinel", "--check"], dict(proof="sentinel", check=True)),
            (["task", "context", "--view", "interfaces", "--since", "v"], dict(view="interfaces", since="v")),
        ]:
            args = cli.parse_args(argv)
            self.assertEqual(_params(args), expected)
            validate(args.tool_name, expected)
        for args in ({}, {"query": "a", "queries": ["b"]}, {"queries": []}, {"queries": [1]}):
            with self.assertRaises(RunError):
                validate("lean.search", args)
        with self.assertRaises(RunError):
            validate("source.read", {"include": ["bad"]})
