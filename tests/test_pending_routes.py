"""Isolated layered Manager route changes. Only synthetic Init declarations are used."""

from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.proof import META, PENDING, ProofError, ProofProject, UnusedInputs
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.session import Session
from tenon_runtime.state import Journal, RunError


def target(key, statement="True"):
    return dict(
        workspace="main",
        file=f"Main/{key}.lean",
        decl=f"Main.{key}",
        header=f"import Init\ntheorem Main.{key} : {statement} := by",
    )


def child(key):
    return dict(id=key, statement=key, target=target(key))


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
class PendingRouteTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        cls.source = new_input(root / "input", "synthetic", None, None, "leanprover/lean4:v4.35.0")
        cls.seed = root / "project"
        p = ProofProject.prepare(cls.source, cls.seed, timeout=90)
        result = " ∧ ".join(["True"] * 8)
        parent = dict(child("parent"), target=target("parent", result))
        p.route("problem", "call parent", [parent], steps=[], target=target("root", result))
        cls.pending = [f"todo{i}" for i in range(5)]
        cls.done = [f"step{i}" for i in range(6)]
        cls.all = cls.pending + cls.done
        p.route("parent", "initial", [child(k) for k in cls.all], steps=["original"])
        for k in cls.done:
            p.submit(k, "trivial")

    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        shutil.copytree(self.seed, db.project)
        self.p = p = ProofProject.open(db.project, timeout=90)
        db.init(
            p,
            self.source,
            dict(
                management="layered",
                max_agents=4,
                max_turns=10,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=90,
                plan="plan.json",
            ),
        )
        self.manager = self.session()
        self.assertEqual(p.premises("parent"), self.pending)

    def session(self, key="parent"):
        s = Session._internal(self.db, self.p, "manager:" + key)
        self.addCleanup(s.close)
        return s

    def read(self, s=None, task="parent"):
        return (s or self.manager).call("task.context", task=task)

    def route(self, children, *, s=None, task="parent", **options):
        return (s or self.manager).call(
            "plan.route",
            task=task,
            via="keep the remaining inputs",
            steps=["next"],
            children=children,
            **dict({"reason": "revised direct inputs"}, **options),
        )

    def evidence(self):
        root = self.p.root / "main"
        paths = [root / f"Main/{k}.lean" for k in self.done]
        paths.extend(root / ".tenon" / f for f in ("nodes.json", "verifications.jsonl", "operations.jsonl"))
        return [f.read_bytes() if f.exists() else None for f in paths]

    def snapshot(self):
        return (
            self.p.plan.read_bytes(),
            (self.p.root / META).read_bytes(),
            self.evidence(),
            self.db.conditions(),
        )

    def refuse(self, children, pattern=".", **options):
        before = self.snapshot()
        with self.assertRaisesRegex((RunError, ProofError), pattern):
            self.route(children, **options)
        self.assertEqual(self.snapshot(), before)
        self.assertFalse((self.p.root / PENDING).exists())

    def test_mixed_route_keeps_history_and_early_composition_until_real_use(self):
        p = self.p
        keep = self.pending + self.done[3:]
        old = p.load_plan()
        base = p.base("parent")
        facts = self.evidence()
        original = p.targets["parent"]["header"].split("theorem ")[1]
        self.read()
        result = self.route(keep)
        self.assertEqual(result["removed"], self.done[:3])
        self.assertEqual(result["detached"], self.done[:3])
        self.assertEqual(self.evidence(), facts)
        p = ProofProject.open(p.root)
        plan = p.load_plan()
        self.assertNotEqual(base, p.base("parent"))
        self.assertEqual(p.targets["parent"]["header"].split("theorem ")[1], original)
        self.assertEqual(plan.items["parent"]["routes"][-1]["children"], self.all)
        self.assertEqual(plan.items["parent"]["children"], keep)
        for key in self.all:
            self.assertEqual(plan.items[key], old.items[key])
        self.assertTrue(all(plan.states[k] == "done" for k in self.done))
        self.assertEqual(p.premises("parent"), self.pending)
        ready = next(r for r in p.next(early=True)["ready"] if r["id"] == "parent")
        self.assertEqual(ready["action"], "compose")
        self.assertEqual(ready["premises"], self.pending)
        for key in self.pending:
            p.submit(key, "trivial")
        with self.assertRaises(UnusedInputs) as error:
            p.submit("parent", "exact ⟨" + ", ".join(["True.intro"] * len(keep)) + "⟩")
        self.assertEqual(set(error.exception.inputs), {"main#" + k for k in keep})
        p.submit("parent", "exact ⟨" + ", ".join("Main." + k for k in keep) + "⟩")
        p.submit("problem", "exact Main.parent")
        p.verify("main")
        plan = ProofProject.open(p.root).load_plan()
        self.assertEqual(plan.states["problem"], "done")
        ws = plan.projects["main"]
        self.assertEqual(set(ws.closure("parent", actual=True)), {"parent", *keep})
        self.assertIn("parent", ws.states["problem"].direct)

    def test_single_and_shared_input_retain_bindings(self):
        p = self.p
        p.route("problem", "add sibling", ["parent", child("other")], steps=[], reason="branch")
        p.route("other", "shared", ["step0"], steps=[])
        self.read()
        change = self.route([k for k in self.all if k != "step1"])
        self.assertEqual(change["detached"], ["step1"])
        self.read()
        change = self.route([k for k in self.all if k not in ("step0", "step1", "step2")])
        self.assertEqual(change["detached"], ["step2"])
        plan = p.load_plan()
        self.assertEqual(plan.parents["step0"], ["other"])
        self.assertEqual(plan.items["step0"]["proof"], "main#step0")
        self.assertEqual(plan.states["step0"], "done")
        other = self.session("other")
        self.read(other, "other")
        self.refuse([], "保留已绑定", s=other, task="other")
        self.read()
        self.route(self.all)
        self.assertEqual(self.p.load_plan().items["parent"]["children"], self.all)

    def test_no_mixed_bypass_for_other_replacements(self):
        self.read()
        for bad in ([], self.all[1:-1], [*self.all[:-1], child("new")], list(reversed(self.all[:-1]))):
            with self.subTest(children=bad):
                self.refuse(bad, "保留已绑定")
        self.refuse(self.all[:-1], "路线变更原因", reason="")
        self.refuse(self.all[:-1], "保留已绑定", target=target("parent"))
        self.refuse(self.all[:-1], "超出授权", s=self.session("step0"))
        self.p.block("parent", "unresolved report")
        self.refuse(self.all[:-1], "受阻")

    def test_current_read_concurrency_and_rollback(self):
        self.manager.call("task.context", task="parent", view="interfaces")
        self.refuse(self.all[:-1], "task.context")
        with self.assertRaisesRegex(ProofError, "保留已绑定"):
            self.p.route("parent", "direct", self.all[:-1], steps=[], reason="no Manager")
        self.read()
        self.p.route("parent", "new version", self.all, steps=[], reason="other Manager")
        self.refuse(self.all[:-1], "task.context")
        self.read()
        with patch.object(self.p, "_save", side_effect=ProofError("write interrupted")):
            self.refuse(self.all[:-1], "interrupted")
        self.assertEqual(self.p.targets, ProofProject.open(self.p.root).targets)
        self.read()
        self.route(self.all[:-1])

    def test_missing_or_modified_input_and_stale_pending(self):
        self.read()
        root = self.p.root / "main"
        for f in (root / "Main/step5.lean", root / ".tenon/verifications.jsonl"):
            raw = f.read_bytes()
            try:
                f.write_bytes(b"" if f.suffix == ".jsonl" else raw.replace(b"trivial", b"skip   "))
                self.refuse(self.all[:-1])
            finally:
                f.write_bytes(raw)
        self.p.submit("todo0", "trivial")
        self.refuse(self.all[:-1], "task.context")

    def test_mandatory_reuse_and_active_work(self):
        self.read()
        info = self.db.info()
        for mode in ("required", "direct"):
            source = dict(proof="main#step5", decl="Main.step5", mode=mode)
            info["config"]["revision_contract"] = dict(sources=[source])
            with patch.object(self.db, "info", return_value=info):
                self.refuse(self.all[:-1], "委托指定")
        info["config"].pop("revision_contract")
        with patch("tenon_runtime.session.mandate", return_value=dict(items=[dict(goal="step5")])):
            self.refuse(self.all[:-1], "受保护")
        info["config"]["fixed"] = ["step5"]
        with patch.object(self.db, "info", return_value=info):
            self.refuse(self.all[:-1], "受保护")
        for key in ("parent", "todo0", "step5"):
            (job,) = self.db.assign(
                [dict(goal=key, workspace="main", agent="prover:" + key, instruction="test")]
            )
            self.refuse(self.all[:-1], "分工|在途")
            for stage in ("delivered", "applying"):
                self.db.job(job, stage)
                self.refuse(self.all[:-1], "分工|在途")
            self.db.job(job, "released")

    def test_type_reference_cannot_be_hidden_by_open(self):
        p = self.p
        for key, ref in (("explicit", "Main.step5"), ("shortName", "step5"), ("quoted", "Main.«step5»")):
            typed = target(key, f"{ref} = {ref}")
            if key == "shortName":
                typed["header"] = typed["header"].replace("theorem", "open Main\ntheorem")
            keys = list(p.load_plan().items["problem"]["children"])
            p.route("problem", "new", [*keys, dict(child(key), target=typed)], steps=[], reason="typed")
            p.route(key, "read", ["step5", "todo0"], steps=[])
            s = self.session(key)
            self.read(s, key)
            self.refuse(["todo0"], "保留已绑定", s=s, task=key)

    def test_one_winner_and_stale_replay(self):
        rival = self.session()
        self.read()
        self.read(rival)
        self.route(self.all[:-1])
        self.refuse(self.all[:-1], "task.context", s=rival)
        self.refuse(self.all[:-2], "task.context", s=rival)
        self.refuse(self.all[:-2] + self.all[-1:], "task.context", s=rival)
        self.read(rival)
        self.route(self.all[:-2], s=rival)

    def test_proof_lock_and_old_condition_cannot_certify_a_new_route(self):
        self.read()
        with self.p._locked():
            self.refuse(self.all[:-1], "active")
        (job,) = self.db.assign(
            [dict(goal="parent", workspace="main", agent="prover:parent", instruction="test")]
        )
        self.db.job(job, "conditional", result=dict(premises=self.pending, condition_key="old"))
        self.route(self.all[:-1])
        self.assertEqual(self.db.conditions(), [])
        states = self.db.rows("SELECT state,result FROM jobs WHERE id=?", (job["id"],))
        self.assertEqual(states[0]["state"], "invalidated")
        self.assertNotIn("retry_route", states[0]["result"])
        self.assertNotIn("proof", self.p.load_plan().items["parent"])

    def test_frozen_pair_and_definition_cannot_be_removed(self):
        p = self.p
        value = dict(child("number"), kind="definition")
        value["target"]["header"] = "import Init\ndef Main.number : Nat := by"
        p.route("parent", "add value", [*self.all, value], steps=[], reason="setup")
        p.submit("number", "exact 0")
        self.read()
        self.refuse(self.all[:-1], "保留已绑定")
        p.refute("todo0", "synthetic check")
        self.read()
        self.refuse(self.all[1:-1] + ["number"], "保留已绑定")
        self.assertIn("todo0-refutation", p.targets)
        self.assertEqual(p.load_plan().states["todo0"], "blocked")

    def test_supervisor_can_reuse_only_the_ordered_remaining_inputs(self):
        supervisor = Supervisor(self.db)
        supervisor.project = self.p
        keep = self.all[:-3]
        ctx = {"parent": self.read()}
        action = dict(
            kind="route",
            goal="parent",
            via="retain the open inputs",
            workspace="main",
            library="Main",
            decl="",
            header="",
            steps=["next"],
            children=[],
            reason="change direct inputs",
            instruction="",
            reuse=keep,
        )
        supervisor._act(action, "", ctx, self.manager)
        plan = self.p.load_plan()
        self.assertEqual(plan.items["parent"]["children"], keep)
        self.assertTrue(all(plan.states[k] == "done" for k in self.done))
        self.assertEqual(self.p.premises("parent"), self.pending)

    def test_order_report_only_for_a_reordered_subset_without_missing_open_children(self):
        tools = {row["name"]: row for row in self.manager.tools()}
        self.assertIn("task.children", tools["plan.route"]["description"])
        self.assertIn("原顺序", tools["plan.route"]["description"])
        ordered = self.all[:-1]
        swapped = [*ordered[:-2], ordered[-1], ordered[-2]]
        self.assertEqual(self.read()["task"]["children"], self.all)
        self.refuse(swapped, "相对顺序.*task.context.*task.children.*plan.route.*其余条件")
        self.refuse(swapped[1:], "^改换路线须保留已绑定")
        self.refuse([*swapped, child("extra")], "^改换路线须保留已绑定")
        self.p.route("parent", "elsewhere", self.all, steps=[], reason="changed")
        self.refuse(swapped, "^本层路线或前提已变化")
        self.read()
        self.route(ordered)
        self.assertEqual(self.p.load_plan().items["parent"]["children"], ordered)

    def test_order_message_reaches_manager_after_rejection_and_context_read(self):
        import json
        from tenon_runtime.codex import _matches

        class Captured(Exception):
            pass

        before = self.snapshot()
        s = Supervisor(self.db)
        s.project = self.p
        report = self.p.next(early=True)
        ready = [row for row in report["ready"] if row["id"] == "parent"]
        keep = self.all[:-2]
        proposal = dict(
            kind="route", goal="parent", via="alternative", workspace="main", library="Main",
            decl="", header="", steps=["next"], children=[], reason="different inputs",
            instruction="", reuse=[*keep[:-2], keep[-1], keep[-2]],
        )
        for compact, native in ((False, True), (True, False), (False, False)):
            with self.subTest(compact=compact, native=native):
                calls = []

                def turn(name, kind, request, *, refresh, **kwargs):
                    text, schema = request
                    guide, raw = text.rsplit("\n", 1)
                    view = json.loads(raw)
                    calls.append(view)
                    self.assertIn("task.children 的原顺序", guide)
                    self.assertIn("未结项必须全留", guide)
                    self.assertNotIn("step0", guide)
                    self.assertEqual(self.snapshot(), before)
                    if len(calls) == 1:
                        self.assertEqual(view["contexts"]["parent"]["task"]["children"], self.all)
                        action = proposal.copy()
                    elif len(calls) == 2:
                        self.assertNotIn("plan", view)
                        self.assertIn("相对顺序", view["feedback"])
                        self.assertIn("其余条件", view["feedback"])
                        rebuilt = refresh()[0]
                        self.assertIn("task.children 的原顺序", rebuilt)
                        self.assertEqual(json.loads(rebuilt.splitlines()[-1])["feedback"], view["feedback"])
                        action = dict(kind="task.context", task="parent")
                    else:
                        self.assertEqual(view["feedback"]["tool"], "task.context")
                        self.assertEqual(view["feedback"]["result"]["task"]["children"], self.all)
                        raise Captured
                    response = dict(action=action, message="fixture", progress=None)
                    self.assertTrue(_matches(response, schema))
                    return response

                with (
                    patch("tenon_runtime.runtime.flash.selected", return_value=compact),
                    patch("tenon_runtime.runtime.connections.is_api", return_value=not native),
                    patch.object(s.agents, "turn", side_effect=turn),
                    self.assertRaises(Captured),
                ):
                    s._plan(self.manager, report, ready, None)
                self.assertEqual(len(calls), 3)
                self.assertEqual(proposal["reuse"][-2:], [keep[-1], keep[-2]])
                self.assertEqual(before, self.snapshot())
