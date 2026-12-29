"""Exercise planning from a new question to audited, reusable Lean declarations."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases.prepare import TOOLCHAIN
from tenon.kernel_gate import attest, verify
from tenon.models import Node, Workspace
from tenon.plan import Plan
from tenon.store import Store


ROOT = Path(__file__).resolve().parents[1]


def split(*children):
    return {"via": "Apply the subresults in the stated order.", "children": list(children)}


def leaf(key, statement):
    return {"id": key, "statement": statement, "kind": "leaf"}


class PlanTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.file = self.base / "proof.json"

    def cli(self, *args, data=None, code=0):
        res = subprocess.run(
            [sys.executable, "-m", "tenon", *args], cwd=ROOT, input=data, text=True, capture_output=True
        )
        self.assertEqual(res.returncode, code, res.stderr + res.stdout)
        return res.stderr if code == 2 else res.stdout

    def plan(self, action, *args, **kwargs):
        return self.cli("plan", action, self.file, *args, **kwargs)

    def test_start_expand_share_block_resume(self):
        self.plan("init", "all", "Both claims", "--kind", "group")
        self.assertEqual(json.loads(self.plan("next", "--json"))["ready"][0]["action"], "split")
        self.plan(
            "split", "all", data=json.dumps(split({"id": "a", "statement": "First"}, leaf("b", "Second")))
        )
        self.plan("split", "a", data=json.dumps(split(leaf("c", "Shared step"))))
        # A tentative leaf may need further decomposition after trying to prove it.
        self.plan("split", "b", data=json.dumps(split("c", leaf("d", "Other step"))))
        tasks = json.loads(self.plan("next", "--all", "--json"))["ready"]
        self.assertEqual([t["id"] for t in tasks], ["c", "d"])
        self.assertEqual(tasks[0]["path"], ["all", "a", "c"])
        self.assertEqual(tasks[0]["parents"], ["a", "b"])
        self.assertEqual(tasks[0]["return_to"]["statement"], "First")
        self.assertEqual(tasks[0]["return_to"]["via"], split()["via"])
        self.assertEqual(len(json.loads(self.plan("next", "--json"))["ready"]), 1)
        self.assertIn("复用", self.plan("show"))
        data = json.loads(self.plan("show", "--goal", "b", "--depth", "0", "--json"))
        self.assertEqual(list(data["goals"]), ["b"])
        self.assertNotIn("Shared step", self.plan("show", "--depth", "1"))
        self.plan("block", "a", "Unavailable assumption")
        self.assertEqual(json.loads(self.plan("next", "--json"))["ready"][0]["path"], ["all", "b", "c"])
        self.plan("block", "c", "Missing argument")
        tasks = json.loads(self.plan("next", "--json"))
        self.assertEqual(tasks["ready"][0]["id"], "d")
        self.assertEqual(
            [b["reason"] for b in tasks["blocked"]], ["Unavailable assumption", "Missing argument"]
        )
        self.plan("block", "d", "Investigate")
        tasks = json.loads(self.plan("check", "--json", code=1))
        self.assertEqual((tasks["state"], tasks["ready"]), ("blocked", []))
        self.plan("resume", "c")
        self.assertEqual(Plan.load(self.file).report()["ready"][0]["id"], "c")

    def test_bad_edits_leave_last_valid_file_untouched(self):
        self.plan("init", "root", "Question")
        self.plan("split", "root", data=json.dumps(split(leaf("q", "Smaller question"))))
        before = self.file.read_bytes()
        for edit in (
            split("root"),
            split("lost"),
            split("q"),
            split(),
            split("missing#q"),
            split(leaf("b", "Question  ")),
            split(leaf("q", "More")),
            split(leaf("same", "A"), "same"),
            split({"id": "x", "statement": ""}),
            split({"id": "x", "statement": "A", "state": "done"}),
            {"children": ["root"]},
            {"via": "", "children": ["q"]},
        ):
            with self.subTest(edit=edit):
                self.plan("split", "q", data=json.dumps(edit), code=2)
        self.plan("split", "q", data='{"via":"a","via":"b","children":["q"]}', code=2)
        self.plan("split", "root", data="{}", code=2)
        self.plan("init", "root", "Overwritten", code=2)
        self.plan("show", "--goal", "unknown", code=2)
        self.plan("show", "--depth", "-1", code=2)
        self.plan("resume", "root", code=2)
        self.plan("bind", "q", "/absolute#x", code=2)
        self.assertEqual(self.file.read_bytes(), before)

    def test_invalid_graphs_are_rejected_on_load(self):
        root = {"statement": "The claim"}
        for goals in (
            {"r": root, "lost": {"statement": "Not attached"}},
            {"r": dict(root, kind="lemma")},
            {"r": dict(root, blocked=True)},
            {"r": dict(root, via="empty")},
            {"r": dict(root, kind="leaf", **split("x")), "x": {"statement": "x"}},
            {"r": dict(root, kind="group", proof="p#x")},
            {"r": dict(root, children="bad", via="wrong")},
            {"r": dict(root, **split("x")), "x": dict(statement="x", **split("r"))},
        ):
            with self.subTest(goals=goals), self.assertRaises(ValueError):
                Plan(self.file, {"root": "r", "goals": goals})

    def test_extend_preserves_work_and_depth_uses_shorter_route(self):
        self.plan("init", "r", "Goal")
        self.plan("split", "r", "--extend", data=json.dumps(split("unknown")), code=2)
        for key, child in (("r", "first"), ("first", "shared"), ("shared", "middle"), ("middle", "last")):
            self.plan("split", key, data=json.dumps(split(leaf(child, child))))
        original = Plan.load(self.file).goals["first"]
        extra = {"via": "Also use the shared result directly.", "children": ["shared"]}
        self.plan("split", "r", "--extend", data=json.dumps(extra))
        updated = Plan.load(self.file)
        self.assertEqual(updated.goals["first"], original)
        self.assertEqual(updated.goals["r"]["children"], ["first", "shared"])
        self.assertEqual(updated.goals["r"]["via"], extra["via"])
        self.assertEqual(len(updated.report()["ready"]), 1)
        self.assertIn("last", json.loads(self.plan("show", "--depth", "3", "--json"))["goals"])
        before = self.file.read_bytes()
        self.plan("split", "r", "--extend", data=json.dumps(extra), code=2)
        self.plan("split", "middle", "--extend", data=json.dumps(split("r")), code=2)
        self.assertEqual(before, self.file.read_bytes())

    def test_report_paths_backtrack_across_shared_nodes_and_extra_roots(self):
        chain = [f"n{i}" for i in range(2048)]
        goals = {key: dict(statement=key, **split(child)) for key, child in zip(chain, chain[1:])}
        goals[chain[-1]] = dict(statement="shared", kind="leaf")
        goals["root"] = dict(statement="root", **split("left", "right"))
        goals["left"] = dict(statement="left", **split(chain[0], "sibling"))
        goals["right"] = dict(statement="right", **split(chain[-1], "stop"))
        goals["sibling"] = dict(statement="sibling", kind="leaf")
        goals["stop"] = dict(statement="stop", blocked="missing input")
        plan = Plan(self.file, dict(root="root", goals=goals))
        report = plan.report("left", extra_roots=["right"])
        self.assertEqual([task["path"] for task in report["ready"]], [["left", *chain], ["left", "sibling"]])
        self.assertEqual(report["ready"][0]["return_to"]["id"], chain[-2])
        self.assertEqual(report["blocked"][0]["path"], ["right", "stop"])
        self.assertEqual(report["blocked"][0]["return_to"]["id"], "right")

    def test_empty_collection_does_not_complete(self):
        self.plan("init", "paper", "Collect results", "--kind", "group")
        self.plan("check", code=1)
        self.plan("draft", "paper", "project#a", "--file", "A.lean", "--decl", "T.a", code=2)

    def test_team_scopes_persist_through_splits_and_share_once(self):
        self.plan("init", "paper", "Paper", "--kind", "group")
        self.plan(
            "split",
            "paper",
            data=json.dumps(split(leaf("a", "First"), leaf("b", "Second"), leaf("c", "Third"))),
        )
        self.plan("split", "a", data=json.dumps(split(leaf("x", "Shared"), leaf("y", "Local"))))
        self.plan("split", "b", data=json.dumps(split("x", leaf("z", "Other"))))
        team = {"p": {"workspace": "P", "goals": ["a", "c"]}, "q": {"workspace": "Q", "goals": ["b"]}}

        def queue(*args):
            return json.loads(
                self.plan("next", "--team", "-", "--all", "--json", *args, data=json.dumps(team))
            )["ready"]

        before = self.file.read_bytes()
        self.assertEqual([t["id"] for t in queue("--worker", "p")], ["y", "c"])
        self.assertEqual([t["id"] for t in queue("--worker", "q")], ["z"])
        self.assertEqual(queue()[0]["shared_by"], ["p", "q"])
        self.assertIsNone(queue()[0]["worker"])
        self.assertEqual(before, self.file.read_bytes())
        team["q"]["goals"].append("x")
        self.plan("split", "x", data=json.dumps(split(leaf("xx", "Deeper"))))
        self.assertEqual([t["id"] for t in queue("--worker", "q")], ["xx", "z"])
        self.plan("block", "x", "Missing")
        self.assertEqual([t["id"] for t in queue("--worker", "q")], ["z"])
        self.plan("next", "--worker", "p", code=2)
        self.plan("next", "--team", "-", "--worker", "unknown", data=json.dumps(team), code=2)
        for extra in (
            dict(workspace="P", goals=["b"]),
            dict(workspace="Q/../P", goals=["b"]),
            dict(workspace="Q", goals=["a"]),
            dict(workspace="Q", goals=["missing"]),
            dict(workspace="/Q", goals=["b"]),
            dict(workspace="Q", goals=[]),
        ):
            self.plan("next", "--team", "-", data=json.dumps(dict(team, q=extra)), code=2)

    def test_batch_handoff_and_workspace_checks(self):
        ws = self.workspace(
            "Tiny",
            "theorem T.a : True := True.intro\n",
            [Node("a", "theorem", "Title", None, [], "Library", "Tiny.lean", "T.a")],
        )
        self.plan("init", "p", "Paper", "--kind", "group", "--lean-only")
        self.plan("split", "p", data=json.dumps(split("Tiny#a", leaf("r", "Result"), leaf("c", "Other"))))
        self.plan("split", "r", data=json.dumps(split(leaf("b", "Lemma"))))
        args = ("batch", "Tiny", "--file", "Tiny.lean")
        self.plan(*args, data='{"r":"T.r"}', code=2)
        self.plan(*args, data='{"r":"T.r","b":"T.r"}', code=2)
        self.plan(*args, data='{"p":"T.p"}', code=2)
        self.plan(*args, data='{"lost":"T.p"}', code=2)
        payload = self.plan(*args, data='{"r":"T.r","b":"T.b"}')
        self.assertEqual(json.loads(payload)[1]["depends_on"], ["b"])
        self.cli("tree", ws.root, "--add", "-", data=payload)
        for key in ("b", "r"):
            self.plan("bind", key, "Tiny#" + key)
        team = {"w": {"workspace": "Tiny", "goals": ["r"]}, "x": {"workspace": "Else", "goals": ["c"]}}

        def view(name):
            return json.loads(
                self.plan("next", "--json", "--team", "-", "--worker", name, data=json.dumps(team))
            )

        self.assertEqual(view("w")["ready"], [])
        self.assertEqual([job["workspace"] for job in view("w")["workspace_checks"]], ["Tiny"])
        self.assertEqual(view("x")["workspace_checks"], [])
        self.assertEqual(view("x")["ready"][0]["id"], "c")
        self.plan("check", "--goal", "r", code=1)
        (ws.root / "Tiny.lean").write_text(
            "theorem T.a : True := True.intro\ntheorem T.b : True := T.a\ntheorem T.r : True := T.b\n"
        )
        verify(ws)
        self.plan("check", "--goal", "r")
        self.assertEqual(view("w")["workspace_checks"], [])
        self.plan("check", code=1)

    def test_lean_mode_preserves_reviews_and_checks_actual_use(self):
        path = self.workspace(
            "Proofs",
            "theorem X.a : True := True.intro\ntheorem X.b : True := True.intro\n",
            [
                Node("a", "lemma", "A", None, [], "A", "Proofs.lean", "X.a"),
                Node("b", "lemma", "B", None, ["a"], "B", "Proofs.lean", "X.b"),
            ],
        )
        self.plan("init", "b", "B", "--lean-only")
        self.plan("split", "b", data=json.dumps(split("Proofs#a")))
        self.plan("bind", "b", "Proofs#b")
        self.plan("check", code=1)
        verify(path)
        self.assertEqual(Plan.load(self.file).states["b"], "connect")
        self.plan("check", code=1)
        self.cli("tree", path.root, "--pending", "--lean-only")
        self.cli("tree", path.root, "--pending", code=1)
        self.cli("tree", path.root, "--lean-only", code=2)
        source = path.root / "Proofs.lean"
        source.write_text("theorem X.a : True := True.intro\ntheorem X.b : True := X.a\n")
        self.assertEqual(Plan.load(self.file).states["Proofs#a"], "verify")
        verify(path)
        original = self.file.read_bytes()
        self.assertEqual(json.loads(self.plan("check", "--json"))["validation"], "lean")
        self.assertEqual(
            json.loads(self.plan("check", "--reviewed", "--json", code=1))["ready"][0]["action"], "review"
        )
        self.assertEqual(self.file.read_bytes(), original)
        attest(path, {"a": "A", "b": "B"}, True)
        self.plan("check", "--reviewed")
        source.write_text("theorem X.a : True := by sorry\ntheorem X.b : True := X.a\n")
        verify(path)
        self.plan("check", code=1)
        self.cli("tree", path.root, "--pending", "--lean-only", code=1)

    def test_bootstrap_workspace_and_resume_from_different_directory(self):
        project = self.base / "New"
        project.mkdir()
        self.plan("init", "theorem", "The target", "--source", "Text")
        self.plan("split", "theorem", data=json.dumps(split(leaf("child", "Smaller"))))
        data = self.plan(
            "draft",
            "child",
            "New#first",
            "--file",
            "New.lean",
            "--decl",
            "New.first",
            "--init-workspace",
            "New case",
        )
        self.assertFalse((project / ".tenon").exists())
        self.cli("tree", project, "--add", "-", data=data)
        self.plan("bind", "child", "New#first")
        task = json.loads(self.plan("next", "--goal", "child", "--json"))["ready"][0]
        self.assertEqual(task["declaration"]["decl"], "New.first")
        self.assertEqual(task["return_to"]["id"], "theorem")
        self.assertEqual(task["action"], "verify")
        self.assertEqual(Store(project).load()[0].title, "New case")
        self.plan("bind", "theorem", "New#first", code=2)
        self.plan("draft", "theorem", "New#main", "--file", "New.lean", "--decl", "New.main", code=2)

    def test_duplicate_reference_cannot_count_twice(self):
        self.workspace(
            "Prior",
            "theorem Old.t : True := True.intro\n",
            [Node("a", "theorem", "Title", None, [], "Previous", "Prior.lean", "Old.t")],
        )
        self.plan("init", "all", "Collection", "--kind", "group")
        self.plan("split", "all", data=json.dumps(split("Prior#a", leaf("p", "Previous"))))
        self.plan("bind", "p", "Prior#a", code=2)
        self.plan("bind", "p", "Prior/../Prior#a", code=2)
        self.assertNotIn("proof", Plan.load(self.file).goals["p"])

    def workspace(self, name, body, nodes, config=""):
        root = self.base / name
        root.mkdir()
        (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (root / "lakefile.toml").write_text(
            f'name = "{name}"\ndefaultTargets = ["{name}"]\n[[lean_lib]]\nname = "{name}"\n' + config
        )
        (root / (name + ".lean")).write_text(body)
        store = Store(root)
        store.init(Workspace(name, name, ".", nodes[0].id), nodes)
        return store

    def test_real_lean_composition_review_and_regression(self):
        body = "theorem Tiny.base : True := True.intro\n"
        ws = self.workspace(
            "Tiny",
            body,
            [
                Node(
                    "b",
                    "lemma",
                    "Base",
                    None,
                    [],
                    "Base claim",
                    "Tiny.lean",
                    "Tiny.base",
                    source="Paper, Lemma 1",
                )
            ],
        )
        self.plan("init", "root", "Main result", "--source", "Paper, Theorem 1")
        self.plan(
            "split", "root", data=json.dumps(split(dict(leaf("base", "Base claim"), source="Paper, Lemma 1")))
        )
        self.plan("bind", "root", "Tiny#b", code=2)
        self.plan("bind", "base", "Tiny#b")
        self.assertEqual(Plan.load(self.file).states["base"], "verify")
        verify(ws)
        self.assertEqual(Plan.load(self.file).states["base"], "review")
        attest(ws, {"b": "Checked statement"}, True)
        report = json.loads(self.plan("check", "--json", code=1))
        self.assertEqual(report["state"], "compose")
        self.assertEqual(report["ready"][0]["inputs"][0]["decl"], "Tiny.base")
        self.plan("check", "--goal", "base")
        draft = self.plan(
            "draft", "root", "Tiny#r", "--file", "Tiny.lean", "--decl", "Tiny.main", "--kind", "theorem"
        )
        self.assertEqual(json.loads(draft)[0]["depends_on"], ["b"])
        self.assertEqual(Plan.load(self.file).states["root"], "compose")
        self.cli("tree", ws.root, "--add", "-", data=draft)
        self.plan("bind", "root", "Tiny#r")
        file = ws.root / "Tiny.lean"
        # A planned edge plus two accepted proofs is insufficient.
        file.write_text(body + "theorem Tiny.main : True := True.intro\n")
        verify(ws)
        attest(ws, {"r": "Individually correct"}, True)
        self.assertEqual(Plan.load(self.file).states["root"], "connect")
        self.plan("check", code=1)
        file.write_text(body + "theorem Tiny.main : True := Tiny.base\n")
        self.assertEqual(Plan.load(self.file).report()["ready"][0]["action"], "verify")
        verify(ws)
        self.assertEqual(Plan.load(self.file).states["root"], "review")
        attest(ws, {"r": "Uses base"}, True)
        self.plan("check")
        reopened = Plan.load(self.file).change("root", "extend", split(leaf("extra", "New gap")))
        self.assertEqual(reopened.goals["root"]["proof"], "Tiny#r")
        self.assertEqual(reopened.states["base"], "done")
        self.assertEqual(reopened.report()["ready"][0]["id"], "extra")
        self.assertEqual(reopened.states["root"], "waiting")
        attest(ws, {"b": "Reject the base claim"}, False)
        self.assertEqual(Plan.load(self.file).report()["ready"][0]["action"], "repair")
        attest(ws, {"b": "Rechecked"}, True)
        self.plan("check")
        _, nodes = ws.load()
        nodes[0].source = "Another lemma"
        ws.save_nodes(nodes, "change", "change source")
        self.assertEqual(Plan.load(self.file).states["base"], "mismatch")
        self.plan("check", code=1)

    def test_two_projects_check_imported_header_and_real_use(self):
        up = self.workspace(
            "Up",
            "theorem Up.a : True := True.intro\n",
            [Node("a", "theorem", "Up", None, [], "External claim", "Up.lean", "Up.a")],
        )
        down = self.workspace(
            "Down",
            "import Up\ntheorem Down.main : True := True.intro\n",
            [Node("r", "theorem", "Down", None, [], "Conclusion", "Down.lean", "Down.main")],
            '[[require]]\nname = "Up"\npath = "../Up"\n',
        )
        verify(up)
        attest(up, {"a": "External claim checked"}, True)
        self.plan("init", "root", "Conclusion")
        self.plan("split", "root", data=json.dumps(split("Up#a")))
        self.plan("bind", "root", "Down#r")
        verify(down)
        attest(down, {"r": "Correct by itself"}, True)
        self.assertEqual(Plan.load(self.file).states["root"], "verify")
        self.cli("verify", down.root, "--plan", self.file, "--brief")
        self.assertEqual(Plan.load(self.file).states["root"], "connect")
        (down.root / "Down.lean").write_text("import Up\ntheorem Down.main : True := Up.a\n")
        self.cli("verify", down.root, "--plan", self.file, "--brief")
        attest(down, {"r": "Uses the external proof"}, True)
        self.plan("check")
        # An independently re-verified theorem at the same name with a changed
        # type must not match the old downstream import.
        (up.root / "Up.lean").write_text("theorem Up.a : id True := True.intro\n")
        verify(up)
        attest(up, {"a": "Definitionally equal new statement"}, True)
        self.assertEqual(Plan.load(self.file).states["root"], "connect")
        self.cli("verify", down.root, "--plan", self.file, "--brief")
        self.assertEqual(Plan.load(self.file).states["root"], "review")
        attest(down, {"r": "Rechecked import after header change"}, True)
        self.plan("check")

    def test_shared_proof_hidden_dependency_and_legacy_records(self):
        s = self.workspace(
            "CoreTest",
            "theorem X.a : True := True.intro\ntheorem X.b : True := X.a\ntheorem X.c : True := X.b\n",
            [Node(key, "theorem", key, None, [], key, "CoreTest.lean", "X." + key) for key in "abc"],
        )
        verify(s)
        attest(s, {k: "OK" for k in "abc"}, True)
        p = Plan(
            self.file,
            {
                "root": "r",
                "goals": {
                    "r": dict(statement="c", proof="CoreTest#c", **split("support")),
                    "support": dict(statement="Library", kind="group", **split("CoreTest#a")),
                },
            },
        )
        p.save()
        self.plan("check")
        attest(s, {"b": "Changed assessment of unplanned dependency"}, False)
        task = Plan.load(self.file).report()["ready"][0]
        self.assertEqual((task["action"], task["target"]), ("repair", "CoreTest#b"))
        attest(s, {"b": "Corrected assessment"}, True)
        history = s.state / "verifications.jsonl"
        rows = [json.loads(line) for line in history.read_text().splitlines()]
        for row in rows:
            row.pop("direct_refs", None)
        history.write_text("".join(json.dumps(row) + "\n" for row in rows))
        self.assertEqual(Plan.load(self.file).states["r"], "verify")
        self.plan("check", "--goal", "support")
        verify(s)
        self.plan("check")
        # A workspace-wide stale audit is one job, not one per referenced node.
        (s.root / "CoreTest.lean").write_text("theorem X.a : True := by sorry\n")
        batch = Plan(
            self.file,
            {
                "root": "r",
                "goals": {"r": dict(statement="Library", kind="group", **split("CoreTest#a", "CoreTest#b"))},
            },
        )
        tasks = batch.report()["ready"]
        self.assertEqual(len(tasks), 1)
        self.assertEqual(tasks[0]["also_for"], ["CoreTest#b"])
        self.plan("check", code=1)
