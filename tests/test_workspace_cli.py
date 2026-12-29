"""No Panel, model calls or server required for this round trip."""

import ast
from contextlib import redirect_stdout, redirect_stderr
from importlib.metadata import PackageNotFoundError
import io
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import zipfile

from tenon_runtime import Workspace, RunError, cli
from tenon_runtime.graph import graph, number, verdict


class VersionTests(TestCase):
    def test_core_version_without_a_profile_or_panel(self):
        from tenon_runtime.version import __version__

        with TemporaryDirectory() as folder:
            home = Path(folder) / "unused"
            with patch.dict(os.environ, TENON_HOME=str(home)), redirect_stdout(io.StringIO()) as output:
                with self.assertRaises(SystemExit) as stop:
                    cli.main(["--version"])
            self.assertEqual(stop.exception.code, 0)
            self.assertEqual(output.getvalue().strip(), f"Tenon {__version__}")
            self.assertFalse(home.exists())


class WorkspaceTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        env = patch.dict(os.environ, TENON_CODEX=sys.executable, TENON_FEEDBACK_HOME="local")
        env.start()
        self.addCleanup(env.stop)
        os.environ.pop("TENON_TOKEN_FILE", None)
        self.ws = Workspace.open(self.root / "data")

    def invoke(self, *args, data=None, error=False):
        stdout, stderr = io.StringIO(), io.StringIO()
        argv = ["--home", str(self.ws.home), "--json", *args]
        if data is not None:
            argv.extend(["--input", "-"])
        with (
            patch("sys.stdin", io.StringIO(json.dumps(data))),
            redirect_stdout(stdout),
            redirect_stderr(stderr),
        ):
            rc = cli.main(argv)
        if error:
            self.assertNotEqual(rc, 0, stdout.getvalue())
            return json.loads(stderr.getvalue())["error"]
        self.assertEqual(rc, 0, stderr.getvalue())
        return json.loads(stdout.getvalue())

    def test_core_package_has_no_panel_dependency(self):
        src = Path(cli.__file__).parent
        for path in src.glob("*.py"):
            tree = ast.parse(path.read_text(encoding="utf-8"))
            for node in ast.walk(tree):
                if isinstance(node, ast.ImportFrom):
                    self.assertFalse((node.module or "").startswith("tenon_panel"), path)
                elif isinstance(node, ast.Import):
                    self.assertFalse(any(a.name.startswith("tenon_panel") for a in node.names), path)
        with (
            patch("importlib.metadata.distribution", side_effect=PackageNotFoundError),
            redirect_stdout(io.StringIO()) as out,
        ):
            self.assertEqual(cli.main([]), 0)
        self.assertIn("project", out.getvalue())

    def test_workspace_round_trip(self):
        settings = dict(preset="economy", max_agents=1, lean_slots=1, max_turns=10)
        self.invoke("settings", "save", data=settings)
        self.assertEqual(self.ws.call("settings.show")["max_turns"], 10)
        params = dict(problem="证明 True", system_env="basic", request_id="stable_request_id")
        run = self.invoke("project", "create", data=params)["id"]
        self.assertEqual(self.ws.call("project.create", **params)["id"], run)
        args = ["--run", run]
        view = self.invoke("project", "snapshot", *args)
        self.assertEqual((view["state"], view["max_agents"]), ("paused", 1))
        self.assertEqual(
            self.ws.call("project.edit", run=run, problem="证明 1 = 1", system_env="basic")["id"], run
        )
        self.invoke("project", "update", *args, data={"favorite": True})
        self.assertTrue(self.invoke("project", "list")[0]["favorite"])
        current = self.ws.call("project.snapshot", run=run)
        version = current["budget"]["version"]
        change = dict(version=version, changes=dict(max_turns=15))
        self.invoke("project", "budget", *args, data=change)
        self.invoke("project", "budget", *args, data=change, error=True)
        self.invoke("project", "budget", *args, data=dict(change, version=True), error=True)
        self.invoke(
            "project", "control", *args, data=dict(request="resume", expected_state="completed"), error=True
        )
        self.assertEqual(self.ws.call("project.snapshot", run=run)["state"], "paused")
        root = current["goal"]
        label = self.invoke("project", "index", *args)["goals"][root]["display_id"]
        result = self.invoke("graph", *args, "--node", label, "--depth", "0")
        self.assertEqual(result["nodes"][0]["id"], root)
        self.assertIn("blocks", self.invoke("library", "list", *args))
        path = self.root / "report.zip"
        self.invoke("export", *args, "--format", "report", "--output", str(path))
        with zipfile.ZipFile(path) as f:
            self.assertIn("delivery.json", f.namelist())
        self.invoke("export", *args, "--format", "report", "--output", str(path), error=True)
        self.invoke(
            "export", *args, "--format", "project", "--output", str(self.root / "invalid"), error=True
        )
        self.assertFalse((self.root / "invalid").exists())
        self.invoke("delivery", "axioms", *args, error=True)

    def test_owner_operations_reject_delegation(self):
        for option in ("--actor", "--role", "--token-file"):
            self.invoke("project", "list", option, "delegated", error=True)
        with patch.dict(os.environ, TENON_TOKEN_FILE="/no/credentials"):
            with self.assertRaises(RunError):
                Workspace.open(self.ws.home)
            with self.assertRaises(RunError):
                self.ws.call("project.list")
            self.invoke("reference", "shelf", error=True)

    def test_wait_validation_precedes_side_effects(self):
        with patch.object(Workspace, "call") as call:
            self.invoke("preset", "publish", "--wait", "--token", "ticket", error=True)
            call.assert_not_called()
            call.return_value = {"state": "ready"}
            self.invoke("preset", "audit", "--id", "basic", "--version", "4.35.0", "--wait")
            call.assert_called_once_with("preset.audit", id="basic", version="4.35.0")
            call.reset_mock()
            self.invoke("preset", "audit_status", "--id", "basic", "--version", "4.35.0", "--receipt", "4")
            call.assert_called_once_with("preset.audit_status", id="basic", version="4.35.0", receipt=4)
            call.reset_mock()
            self.ws.wait(
                "preset.audit", dict(state="running", receipt=7), id="basic", version="4.35.0", interval=0
            )
            call.assert_called_once_with("preset.audit_status", id="basic", version="4.35.0", receipt=7)

    def test_shared_dag_roles_and_depth(self):
        goals = {
            k: dict(children=list(v), kind="claim", statement=k, proof_status="pending")
            for k, v in dict(a="bc", b="d", c="d", d="e", e="").items()
        }
        view = dict(goals=goals, goal="a", id="run", state="paused", integrity=None, jobs=[])
        number(view)

        def keys(**options):
            return [g["id"] for g in graph(view, node="L03", **options)["nodes"]]

        self.assertEqual(keys(dependents=True, dependencies=True, depth=1), ["b", "c", "d", "e"])
        self.assertEqual(keys(dependents=True), ["a", "b", "c", "d"])
        self.assertEqual(keys(dependents=True, depth=0), ["d"])
        with self.assertRaises(RunError):
            keys(depth=-1)
        self.assertEqual(verdict("a", goals, {}, "refuted", {}, None), "pending")
        goals["b"]["proof"] = "main#b"
        self.assertEqual(verdict("b", goals, {}, None, {}, "changed"), "pending")

    def test_reuse_does_not_rebind_or_duplicate_current_goals(self):
        from tenon_runtime.graph import _trace

        goals = {
            "root": dict(children=["new", "old"]),
            "new": dict(proof="main#new", decl="Main.new", workspace="main", file="New.lean", children=[]),
            "old": dict(proof="main#kept", decl="Main.kept", workspace="main", file="Kept.lean", children=[]),
        }
        records = {
            "main#new": dict(decl="Main.new", file="New.lean", calls=["main#before", "main#kept"]),
            "main#kept": dict(decl="Main.kept", file="Kept.lean", calls=[]),
            "main#before": dict(decl="Main.before", node="before", calls=["main#kept"]),
        }
        args = (goals, "root", {"main#before": "Main.before"}, {"old"}, {"main#before": "old"}, records)
        extra, edges = _trace(*args)
        self.assertEqual(extra, {"prior-old": ("main#before", "old")})
        self.assertEqual(edges, {"new": ["prior-old", "old"], "prior-old": ["old"]})
        # A public claim reached through its enclosing private proof helper
        # stays visible. A different owner must never introduce this edge.
        records["main#new"]["calls"] = ["main#core:new", "main#kept"]
        records["main#core:new"] = dict(
            node="core:new", decl="Main.Core", binding=dict(parent_id="new"), calls=["main#before"]
        )
        self.assertEqual(_trace(*args)[1]["new"], ["old", "prior-old"])
        records["main#core:new"]["binding"]["parent_id"] = "another"
        self.assertEqual(_trace(*args)[1]["new"], ["old"])
        records["main#new"]["calls"] = ["main#before", "main#kept"]
        goals["new"]["children"].append("old")
        self.assertEqual(_trace(*args)[1]["new"], ["prior-old"])
        records["main#before"]["calls"] = ["main#new"]
        with self.assertRaises(ValueError):
            _trace(*args)
        goals["new"]["file"] = "Other.lean"
        self.assertEqual(_trace(*args), ({}, {}))
