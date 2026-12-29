"""Role selection, task authority, handoff and the public tool interface."""

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon_runtime import ProofError, RunError, Session
from tenon_runtime.proof import ProofProject, VerificationLimit
from tenon_runtime.protocol import new_input, tool_actions
from tenon_runtime.report import review
from tenon_runtime.roles import TOOLS
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal, encode


CLI = Path(__file__).resolve().parents[1] / "bin" / "tenon"


class SessionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tenon session ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.home = self.root / "home"
        self.db = self.new()
        self.owner = self.open()

    def new(self, case="compose", agents=3):
        db = Journal.new(self.home)
        source = db.path / "input"
        if case == "paper":
            original = self.root / "paper.tex"
            original.write_text("Example\nLemma one\nLemma two\n")
            source = new_input(source, "", original, "", "leanprover/lean4:v4.35.0")
        else:
            prepare(case, source)
        project = ProofProject.prepare(source, db.project)
        db.init(
            project,
            source,
            dict(
                plan="plan.json",
                max_agents=agents,
                max_turns=10,
                attempts=2,
                codex="invalid-peer",
                timeout=10,
                lean_timeout=60,
                fixed=list(project.targets),
            ),
        )
        db.frontier(project.next())
        return db

    def open(self, db=None, **kwargs):
        session = Session.open((db or self.db).id, home=self.home, **kwargs)
        self.addCleanup(session.close)
        return session

    def cli(self, *args, data="", code=0):
        env = {k: v for k, v in os.environ.items() if not k.startswith("TENON_")}
        cmd = [
            sys.executable,
            str(CLI),
            "--home",
            str(self.home),
            "--run",
            self.db.id,
            "--json",
            *map(str, args),
        ]
        proc = subprocess.run(
            cmd, cwd=self.root, capture_output=True, env=env, text=True, input=data, timeout=75
        )
        self.assertEqual(code, proc.returncode, proc.stdout + proc.stderr)
        return json.loads(proc.stdout if code == 0 else proc.stderr)

    def grant(self, role, task=None, name="local", **kwargs):
        return self.owner.call("role.grant", name=name, grant=role, task=task, **kwargs)

    def test_select_one_role_and_recheck_grants_on_open_session(self):
        self.grant("prover", "left")
        self.grant("observer", "right")
        self.grant("director")
        prover = self.open(role="prover", task="left")
        observer = self.open(role="observer", task="right")
        self.assertIn("proof.edit", {t["name"] for t in prover.tools()})
        self.assertFalse(any(t["writes"] for t in observer.tools()))
        for session in (self.owner, self.open(role="director"), observer):
            with self.assertRaises(RunError):
                session.call("proof.edit", task="left", proof="some body")
            with self.assertRaises(RunError):
                session.call("verify.run")
        self.assertEqual(prover.call("proof.edit", proof="rfl")["revision"], 1)
        self.owner.call("role.revoke", name="local", grant="prover", task="left")
        with self.assertRaises(RunError):
            prover.call("proof.read")
        self.assertTrue(self.owner.call("log.query", outcome="denied", tool="proof.read"))
        self.assertEqual(7, sum(i["denied"] for i in review(self.db)["tool_usage"]))

    def test_authority_uses_actual_target_and_blocks_sibling_access(self):
        self.grant("prover", "left")
        prover = self.open(role="prover", task="left")
        for name in ("plan.next", "plan.check", "plan.show", "verify.status"):
            data = encode(prover.call(name))
            self.assertNotIn('"right"', data)
        context = prover.call("task.context")
        self.assertEqual(list(context["workspaces"]), ["left"])
        self.assertNotIn("check", context["target"])
        for name, args in (
            ("file.list", dict(workspace="right")),
            ("file.read", dict(task="right", file="Fake.lean")),
            ("task.context", dict(task="right", workspace="left")),
            ("proof.edit", dict(proof="bad", task="right")),
            ("proof.edit", dict(actor="local", role="owner", proof="bad")),
            ("plan.next", dict(task="compose")),
            ("shell", {}),
        ):
            with self.subTest(name=name), self.assertRaises(RunError):
                prover.call(name, **args)
        self.assertEqual(0, self.owner.call("proof.read", task="right")["revision"])
        self.assertTrue(all(r["task"] == "left" for r in prover.call("log.query")))
        self.assertEqual(len(self.owner.call("log.query", outcome="denied")), 6)
        self.assertFalse((self.db.project / "left" / ".tenon").exists())

    def test_empty_full_edit_cannot_replace_a_nonblank_draft(self):
        from tenon_runtime.session import DraftChanged

        self.grant("prover", "left")
        worker = self.open(role="prover", task="left")
        first = worker.call("proof.edit", proof="", revision=0)
        self.assertEqual(first["proof"], "")
        with patch.object(ProofProject, "build"), patch.object(
            worker._lean, "check", side_effect=lambda *a, **kw: dict(ok=False, diagnostics=[])
        ) as check:
            worker.call("proof.edit", proof="skip", revision=1, check=True)
            saved = worker._saved("left")
            self.assertTrue(saved["diagnostics"])
            with self.assertRaises(DraftChanged):
                worker.call("proof.edit", proof="", revision=1)
            with self.assertRaises(DraftChanged):
                worker.call("proof.edit", proof="", revision=2, base="expired")
            for blank, checking in (("", True), ("", False), (" \r\n\t", True), ("　", False)):
                with self.subTest(blank=blank, checking=checking):
                    with self.assertRaisesRegex(RunError, "清空"):
                        worker.call("proof.edit", proof=blank, revision=2, base=saved["base"], check=checking)
                    self.assertEqual(saved, worker._saved("left"))
            check.assert_called_once()
            worker.call("lean.check", proof="")
            self.assertEqual(saved, worker._saved("left"))
        edited = worker.call("proof.edit", revision=2, proof="skip\n-- next")
        self.assertEqual(edited["revision"], 3)
        self.assertIsNone(worker._saved("left")["diagnostics"])

    def test_edit_rejects_serialized_patch_without_changing_saved_draft(self):
        from tenon_runtime import model_view

        self.grant("prover", "left")
        prover = self.open(role="prover", task="left")
        body = "-- " + "x" * 2000 + "\n{ skip }"
        with patch.object(ProofProject, "build"), patch.object(
            prover._lean, "check", side_effect=lambda *a, **kw: dict(ok=False, diagnostics=[])
        ) as check:
            saved = prover.call("proof.edit", proof=body, revision=0, check=True)
            self.assertFalse(saved["check"]["ok"])
            before = prover._saved("left")
            patch_data = dict(revision=1, changes=[dict(old="skip", new="rfl")])
            for data in (patch_data, dict(patch_data, kind="proof.edit")):
                with self.assertRaisesRegex(RunError, "局部修改"):
                    prover.call("proof.edit", proof="  " + json.dumps(data), revision=1, check=True)
                self.assertEqual(prover._saved("left"), before)
            check.assert_called_once()
        changed = model_view.apply_changes(saved, **patch_data)
        edited = prover.call("proof.edit", proof=changed, revision=1, base=saved["base"])
        self.assertEqual((edited["revision"], edited["proof"]), (2, body.replace("skip", "rfl")))
        braced = "{ skip }\n-- " + json.dumps(patch_data)
        from tenon_runtime.draft_intent import ReplacementRequired

        # Syntax is valid, but this edit also replaces almost the entire draft.
        previous = prover._saved("left")
        with self.assertRaises(ReplacementRequired) as required:
            prover.call("proof.edit", proof=braced, revision=2)
        self.assertEqual(prover._saved("left"), previous)
        replaced = prover.call("proof.edit", proof=braced, **required.exception.review)
        self.assertEqual((replaced["proof"], replaced["revision"]), (braced, 3))

    def test_assignment_handoff_preserves_draft_and_does_not_spawn_external_worker(self):
        self.grant("director")
        self.grant("prover", "left")
        token = self.owner.call("actor.register", name="robot", kind="program")["token"]
        self.grant("prover", "left", "robot", workspace="left")
        planner = self.open(role="director")
        me = self.open(role="prover", task="left")
        robot = self.open(role="prover", actor="robot", token=token, task="left")
        planner.call("task.assign", task="left", agent="local", instruction="write draft")
        me.call("proof.edit", proof="exact Nat.add_comm x y", revision=0)
        with self.assertRaises(RunError):
            robot.call("proof.edit", proof="old")
        with self.assertRaises(RunError):
            planner.call("task.assign", task="left", agent="robot", instruction="conflict")
        planner.call("task.release", task="left")
        planner.call("task.assign", task="left", agent="robot", instruction="finish")
        with self.db.lock():
            self.db.start()
            Supervisor(self.db).run()
        self.assertEqual(self.db.info()["state"], "paused")
        self.assertIn("robot", self.db.info()["detail"])
        self.assertEqual(self.db.agents(), [])
        with self.assertRaises(RunError):
            me.call("proof.edit", proof="other")
        self.assertEqual(robot.call("proof.read")["author"], "local")
        with self.assertRaises(RunError):
            robot.call("proof.edit", proof="old", revision=0)
        edit = robot.call("proof.edit", proof="exact Nat.add_comm _ _", revision=1)
        self.assertEqual((edit["revision"], edit["author"]), (2, "robot"))
        robot.call("task.propose", message="use commutativity")
        report = dict(category="premise", message="cannot use hypothesis")
        self.assertTrue(robot.call("task.propose", **report)["proposed"])
        self.assertTrue(robot.call("task.propose", **report)["duplicate"])
        self.assertTrue(robot.call("task.propose", **dict(report, message="another reason"))["proposed"])
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='proposal'")), 3)
        self.assertEqual(self.db.pending()[0]["agent"], "robot")
        self.assertTrue(self.owner.call("log.query", by="robot", outcome="success"))
        self.assertNotIn(token, encode(self.db.events()))

    def test_writes_are_exclusive_and_reads_do_not_do_recovery(self):
        self.grant("prover", "left")
        me = self.open(role="prover", task="left")
        with self.db.lock():
            with self.assertRaises(RunError):
                me.call("proof.edit", proof="rfl")
            self.assertEqual(me.call("proof.read")["revision"], 0)
        marker = self.db.project / ".proof-pending.json"
        marker.write_text("{}")
        with self.assertRaises(ProofError):
            me.call("plan.next")
        self.assertTrue(marker.exists())
        marker.unlink()
        self.db.state("stopped")
        with self.assertRaises(RunError):
            me.call("proof.edit", proof="rfl")
        self.assertTrue(self.owner.call("role.list"))

    def test_token_is_per_run_and_never_printed_or_logged(self):
        key = self.root / "robot.key"
        args = ["actor", "register", "--name", "runner", "--kind", "program", "--token-out", key]
        out = self.cli(*args)
        token = key.read_text().strip()
        self.assertEqual(stat.S_IMODE(key.stat().st_mode), 0o600)
        self.assertNotIn(token, encode(out))
        self.cli(*args, code=2)
        self.assertEqual(token, key.read_text().strip())
        self.cli("role", "grant", "--grant", "prover", "--name", "runner", "--task", "left")
        ident = ["--actor", "runner", "--role", "prover", "--token-file", key]
        a = self.cli(*ident, "tools", "--task", "left")
        self.assertNotIn("verify.run", {t["name"] for t in a})
        self.assertEqual(self.cli(*ident, "call", "role.tools", "--task", "left"), a)
        result = self.cli(
            *ident,
            "call",
            "proof.edit",
            "--input",
            "-",
            data=encode(dict(task="left", proof="exact Nat.add_comm x y")),
        )
        self.assertEqual(result, self.cli("proof", "read", "--task", "left", *ident))
        self.cli(*ident, "resume", code=2)
        self.cli("--token-file", key, "tools", code=2)
        self.cli("--actor", "runner", "--role", "prover", "tools", code=2)
        self.cli(*ident, "call", "verify.run", "--task", "left", code=2)
        other = self.new()
        with self.assertRaises(RunError):
            self.open(other, actor="runner", role="prover", token=token)
        self.assertNotIn(token, encode(self.db.events()))
        self.assertNotIn(token.encode(), self.db.database.read_bytes())
        self.assertEqual(self.owner.call("log.query", by="runner", tool="proof.edit")[0]["channel"], "cli")
        self.assertEqual(self.open(other).call("proof.read", task="left")["revision"], 0)

    def test_protocol_catalogue_contains_only_the_active_role(self):
        catalogue = self.cli("tools", "--all")
        self.assertEqual({t["name"] for t in catalogue}, set(TOOLS))
        self.grant("prover", "left")
        session = self.open(role="prover", task="left")
        actions = tool_actions(session.tools())
        names = set()
        for action in actions:
            props = action["properties"]
            names.add(props["kind"]["enum"][0])
            self.assertNotIn("role", props)
            self.assertNotIn("actor", props)
            self.assertNotIn("task", props)
            self.assertNotIn("workspace", props)
            self.assertFalse(action["additionalProperties"])
        self.assertTrue({"proof.submit", "lean.goals", "lean.definition", "file.read"} <= names)
        self.assertFalse(names & {"task.assign", "actor.register", "verify.run", "proof.declare"})

    def test_planning_from_source_and_immutable_declaration(self):
        paper = self.new("paper")
        owner = self.open(paper)
        owner.call("role.grant", name="local", grant="director")
        planner = self.open(paper, role="director")
        self.assertEqual(planner.call("source.search", query="Lemma")["matches"][1]["line"], 3)
        self.assertEqual(planner.call("source.read", start=2, end=2)["excerpt"], [[2, "Lemma one"]])
        with self.assertRaises(RunError):
            planner.call("source.read", start=0, end=400)
        with self.assertRaises(RunError):
            planner.call(
                "plan.split",
                task="paper",
                via="manual",
                children=[{"id": "first", "statement": "identity", "proof": "main#known"}],
            )
        planner.call(
            "plan.split",
            task="paper",
            via="two lemmas",
            children=[
                dict(id="first", kind="leaf", statement="identity", source="2"),
                dict(id="second", kind="leaf", statement="also identity", source="3"),
            ],
        )
        split = next(
            e
            for e in paper.events()
            if e["kind"] == "tool_call"
            and e["data"].get("tool") == "plan.split"
            and e["data"]["outcome"] == "success"
        )
        self.assertEqual(split["data"]["children"], ["first", "second"])
        planner.call("task.block", task="second", reason="need an assumption")
        block = next(e for e in paper.events() if e["data"].get("tool") == "task.block")
        self.assertEqual(block["data"]["reason"], "need an assumption")
        planner.call("task.resume", task="second")
        planner.call(
            "proof.declare",
            task="first",
            workspace="main",
            file="Main/First.lean",
            decl="Main.first",
            header="import Init\ntheorem Main.first (x : Nat) : x = x := by",
        )
        fixed = planner.call("task.context", task="first")["target"]
        self.assertEqual(fixed["decl"], "Main.first")
        self.assertNotIn("check", fixed)
        with self.assertRaises(ProofError):
            planner.call(
                "proof.declare",
                task="first",
                workspace="main",
                file="Main/First.lean",
                decl="Main.first",
                header="import Init\ntheorem Main.first : True := by",
            )
        self.assertEqual(planner.call("plan.next")["goal"], "paper")

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_manual_resource_limit_keeps_same_assignment_for_retry(self):
        db = self.new("nat")
        owner = self.open(db)
        token = owner.call("actor.register", name="robot", kind="program")["token"]
        owner.call("role.grant", name="robot", grant="prover", task="nat")
        p = self.open(db, actor="robot", token=token, role="prover", task="nat")
        draft = p.call("proof.edit", proof="rfl")
        with patch.object(Session, "_integrate", side_effect=VerificationLimit("timeout")):
            for _ in range(2):
                with self.assertRaises(VerificationLimit):
                    p.call("proof.submit", revision=draft["revision"])
                (job,) = db.pending()
                self.assertEqual((job["state"], job["result"]["proof"]), ("assigned", "rfl"))
        self.assertEqual(len(db.rows("SELECT id FROM jobs")), 1)
        self.assertFalse(db.rows("SELECT 1 FROM events WHERE kind IN ('rejected','accepted','verified')"))

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_live_lean_diagnostics_revisions_and_external_completion(self):
        db = self.new("nat")
        owner = self.open(db)
        token = owner.call("actor.register", name="robot", kind="program")["token"]
        owner.call("role.grant", name="robot", grant="prover", task="nat")
        p = self.open(db, actor="robot", token=token, role="prover", task="nat")
        self.assertEqual(p.call("proof.read")["revision"], 0)
        for body in ("sorry", "#eval 14", "rfl\ntheorem other : True := by trivial"):
            with self.assertRaises(ProofError):
                p.call("proof.edit", proof=body)
        self.assertEqual(p.call("proof.edit", proof="exact Nat.succ")["revision"], 1)
        bad = p.call("lean.check")
        self.assertFalse(bad["ok"])
        self.assertEqual(owner.call("lean.diagnostics", task="nat")["result"], bad)
        with self.assertRaises(ProofError):
            p.call("proof.submit", revision=1)
        self.assertFalse((db.project / "main/Demo/Main.lean").exists())
        p.call("proof.edit", proof="rfl", revision=1)
        self.assertIsNone(p.call("lean.diagnostics")["result"])
        self.assertTrue(p.call("lean.definition", name="Nat.add_zero")["ok"])
        self.assertIn("n + 0 = n", str(p.call("lean.goals")["goals"]))
        good = p.call("lean.check")
        self.assertTrue(good["ok"] and good["reused"])
        self.assertNotEqual(p.call("verify.status")["state"], "done")
        self.assertFalse((db.project / "main/.tenon").exists())
        self.assertEqual(p.call("proof.submit", revision=2)["state"], "completed")
        self.assertEqual(owner.call("verify.status")["state"], "done")
        self.assertEqual(review(db)["counts"], {"accepted": 1, "rejected": 1})
        submission, accepted = owner.call("log.query", tool="proof.submit")
        self.assertEqual(submission["outcome"], "failed")
        self.assertEqual(submission["operations"], [])
        self.assertEqual((accepted["actor"], accepted["actor_type"]), ("robot", "program"))
        self.assertIn("system:verifier", {x["actor"] for x in accepted["operations"]})
        [final] = owner.call("log.query", tool="verify.run")
        self.assertEqual((final["actor"], final["role"]), ("system:verifier", "verifier"))
        logs = (db.project / "main/.tenon/operations.jsonl").read_text().splitlines()
        self.assertEqual({json.loads(x)["call_id"] for x in logs}, {accepted["call_id"], final["call_id"]})
        self.assertFalse(db.pending())
        self.assertEqual(db.agents(), [])
        self.assertEqual(p.call("file.list")["files"], ["Demo/Main.lean"])
        self.assertIn("rfl", p.call("file.read", file="Demo/Main.lean")["text"])
        self.assertTrue(p.call("file.search", query="addZero")["matches"])
        with self.assertRaises(RunError):
            p.call("proof.edit", proof="skip")

    def test_role_and_log_queries_leave_active_work_visible(self):
        db = self.db
        job = db.assign([dict(agent="worker-1", goal="left", workspace="left", instruction="prove")])[0]
        with db.lock():
            db.start()
            db.state("running")
            db.event("tenon", text="lake build +LeftPart.Commute")
            actors = {r["name"]: r for r in self.owner.call("role.list")}
            self.assertEqual(actors["worker-1"]["grants"][0]["task"], "left")
            self.assertEqual(actors["worker-1"]["assignments"][0]["job_id"], job["id"])
            self.assertEqual(actors["worker-2"]["grants"], [])
            self.assertEqual(actors["system:verifier"]["grants"][0]["role"], "verifier")
            [entry] = self.owner.call("log.query", as_role="owner", tool="role.list")
            self.assertEqual(self.owner.call("log.query", call_id=entry["call_id"]), [entry])
            self.assertEqual(db.info()["activity"], "lake build +LeftPart.Commute")
            with self.assertRaises(RunError):
                self.owner.call("run.control", request="resume")
            db.state("paused")
            with self.assertRaises(RunError):
                self.owner.call("run.control", request="stop")
        db.job(job, "accepted")
        actors = {r["name"]: r for r in self.owner.call("role.list")}
        self.assertEqual(actors["worker-1"]["grants"], [])

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_external_recovery_before_and_after_commit_keeps_review(self):
        db = self.new("nat")
        plan = db.project / "plan.json"
        plan.write_text(encode(dict(json.loads(plan.read_text()), validation="reviewed")))
        owner = self.open(db)
        owner.call("actor.register", name="workerA", kind="program")
        owner.call("role.grant", name="workerA", grant="prover", task="nat")
        job = db.assign([dict(agent="workerA", goal="nat", workspace="main", instruction="finish")])[0]
        candidate = dict(proof="rfl", message="test")
        db.job(job, "applying", result=candidate)
        with db.lock():
            db.start()
            Supervisor(db).run()
        self.assertEqual(db.pending()[0]["state"], "assigned")
        self.assertEqual(db.info()["state"], "paused")
        db.job(job, "applying", result=candidate)
        ProofProject.open(db.project).submit("nat", "rfl")
        with db.lock():
            db.start()
            Supervisor(db).run()
        self.assertEqual(db.agents(), [])
        self.assertFalse(db.pending())
        self.assertEqual(review(db)["counts"], {"awaiting_review": 1})
        self.assertEqual(db.info()["progress"]["state"], "review")
        self.assertNotEqual(db.info()["state"], "completed")
