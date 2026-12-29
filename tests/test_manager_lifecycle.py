"""A scope survives pauses and route changes. The Lean tests cover final admission."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import layered_frontier, manager_context, management_log
from tenon_runtime.state import Journal, RunError


class ManagerLifecycleTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.p = p = ProofProject.prepare(source, db.project)
        db.init(
            p,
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
        self.supervisor = Supervisor(db)
        self.supervisor.project = p

    @staticmethod
    def target(key):
        return dict(
            workspace="main",
            file=f"Main/{key}.lean",
            decl=f"Main.{key}",
            header=f"import Init\ntheorem Main.{key} (n : Nat) : n = n := by",
        )

    def child(self, key):
        return dict(id=key, statement=key, kind="claim", target=self.target(key))

    def layer(self):
        return [
            t["id"]
            for t in layered_frontier(
                self.db, self.p, self.p.next(early=True), self.db.pending(), self.db.conditions(), set()
            )
        ]

    def test_alternative_reopens_every_waiting_caller_once_including_on_restore(self):
        from tenon_runtime.blocked import revisit_waits

        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "both",
            [self.child("a"), self.child("b")],
            steps=["compose"],
            target=self.target("problem"),
        )
        p.route("a", "first", [self.child("alt"), self.child("gap")], steps=["compose"])
        p.route("b", "shared", ["alt", "gap"], steps=["compose"])
        p.route("alt", "first", ["gap"], steps=["use gap"])
        with s._session("manager:gap") as child:
            child.call("task.block", task="gap", reason="not established")
        for caller in ("a", "b"):
            db.event("issue_handled", "manager:" + caller, goal=caller, source="gap", action="wait")
        revisit_waits(db, p, p.load_plan())
        self.assertFalse([i for i in management_log(db)[1] if i["goal"] in ("a", "b")])
        with s._session("manager:alt") as manager:
            manager.call(
                "plan.route",
                task="alt",
                via="new",
                children=[self.child("leaf")],
                steps=["use leaf"],
                reason="direct argument",
            )
        self.assertEqual({i["goal"] for i in management_log(db)[1] if i.get("reopened")}, {"a", "b"})
        # Simulate a crash after recording the route but before notifying b.
        with db.connect(write=True) as conn:
            conn.execute("""DELETE FROM events WHERE kind='issue_opened'
                AND json_extract(data,'$.reopened') AND json_extract(data,'$.goal')='b'""")
        db.event("issue_handled", "manager:a", goal="a", source="gap", action="wait")
        for _ in range(2):
            revisit_waits(db, p, p.load_plan())
        self.assertEqual([i["goal"] for i in management_log(db)[1] if i.get("reopened")], ["b"])
        self.assertEqual(
            len(
                db.rows("SELECT 1 FROM events WHERE kind='issue_opened' AND json_extract(data,'$.reopened')")
            ),
            2,
        )
        self.assertEqual(p.load_plan().states["gap"], "blocked")
        self.assertEqual(p.load_plan().items["a"]["children"], ["alt", "gap"])

    def test_blocked_premise_removal_rechecks_body_without_old_verdict(self):
        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "first",
            [self.child("keep"), self.child("gap")],
            steps=["compose"],
            target=self.target("problem"),
        )
        assignment = dict(goal="problem", workspace="main", instruction="compose", agent="prover:problem")
        with s._session("manager:problem") as manager:
            (job,) = manager._assign_batch([assignment])
        db.job(
            job,
            "conditional",
            result=dict(
                proof="exact Main.keep n", premises=["keep", "gap"], core={"fake": "old"}, condition_key="old"
            ),
        )
        with s._session("manager:gap") as child:
            child.call("task.block", task="gap", reason="not established")
        with s._session("manager:problem") as manager:
            manager.call(
                "plan.route",
                task="problem",
                via="new",
                children=["keep"],
                steps=["keep"],
                reason="use remaining input",
            )
            (retry,) = manager._assign_batch([assignment])
        with patch.object(s.agents, "turn", side_effect=AssertionError("unnecessary request")):
            s._propose(retry)
        (delivered,) = db.pending()
        self.assertEqual(delivered["state"], "delivered")
        self.assertEqual(delivered["result"]["premises"], ["keep"])
        self.assertEqual(delivered["result"]["proof"], "exact Main.keep n")
        self.assertNotIn("core", delivered["result"])
        self.assertNotIn("condition_key", delivered["result"])
        self.assertFalse(db.conditions())
        self.assertNotIn("proof", p.load_plan().items["problem"])
        with patch.object(p, "check_conditional", return_value={}) as check:
            s._conditional(delivered, ["keep"])
        check.assert_called_once()
        self.assertNotEqual(db.conditions()[0]["result"]["condition_key"], "old")

    def test_priority_only_filters_new_admissions_and_survives_restart(self):
        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "compose",
            [self.child("a"), self.child("b")],
            steps=["use both"],
            target=self.target("problem"),
        )
        db.event(
            "brief",
            "pilot",
            pilot="choose",
            goal="a",
            operation="priority",
            actor="pilot",
            role="pilot",
            approved_by="local",
        )
        original = p.plan.read_bytes()
        available = [{"id": "a"}, {"id": "b"}]
        for sup in (s, Supervisor(db)):
            sup.project = p
            sup._planning_requests({})
            self.assertEqual(sup._prioritize(p.load_plan(), available, {}, [], None), available[:1])
            self.assertFalse(sup._prioritize(p.load_plan(), available[1:], {"a": 1}, [], None))
        self.assertEqual(original, p.plan.read_bytes())
        p.submit("a", "rfl")
        self.assertEqual(sup._prioritize(p.load_plan(), available[1:], {}, [], None), available[1:])
        self.assertIsNone(sup._priority)
        self.assertEqual(
            [e["data"]["status"] for e in db.events() if e["kind"] == "brief_status"], ["active", "finished"]
        )
        sup = Supervisor(db)
        sup.project = p
        sup._planning_requests({})
        self.assertIsNone(sup._priority)

    def test_replanning_preserves_priority_until_explicit_release(self):
        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "compose",
            [self.child("a"), self.child("b")],
            steps=["use both"],
            target=self.target("problem"),
        )

        def request(key, op, goal=""):
            db.event("brief", "user", pilot=key, approved_by="local", operation=op, goal=goal)
            s._planning_requests({})

        request("choose", "priority", "a")
        request("again", "replan")
        request("bad", "priority", "missing")
        self.assertEqual(s._priority["goal"], "a")
        request("next", "priority", "b")
        self.assertEqual(s._priority["goal"], "b")
        request("clear", "release")
        s = Supervisor(db)
        s.project = p
        s._planning_requests({})
        self.assertIsNone(s._priority)

    def test_replan_requires_confirmation_and_cannot_replay(self):
        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "compose",
            [self.child("a"), self.child("b")],
            steps=["use both"],
            target=self.target("problem"),
        )
        p.block("a", "hold")
        p.block("b", "manual")
        db.event(
            "tool_call",
            "manager:a",
            actor_type="llm",
            role="manager",
            task="a",
            tool="task.block",
            reason="hold",
            outcome="success",
        )
        db.event(
            "brief", "pilot", actor="pilot", role="pilot", pilot="not-approved", operation="replan", goal="a"
        )
        s._planning_requests({})
        self.assertEqual(self.layer(), [])
        db.event(
            "brief",
            "user",
            actor="local",
            pilot="confirmed",
            approved_by="local",
            operation="replan",
            goal="problem",
        )
        # A failure before scheduler startup does not count as processing the brief.
        db.event("resume_failed", operation="replan", detail="连接未就绪")
        s._planning_requests({})
        (receipt,) = [e["data"] for e in db.events() if e["kind"] == "brief_status"]
        self.assertEqual((receipt["operation"], receipt["status"]), ("replan", "applied"))
        self.assertEqual(self.layer(), ["a"])
        self.assertEqual(p.load_plan().items["b"]["blocked"], "manual")
        self.assertEqual([i["goal"] for i in management_log(db)[1]], ["a"])
        s = Supervisor(db)
        s.project = p
        s._planning_requests({})
        self.assertEqual(len(db.rows("SELECT id FROM events WHERE kind='branch_reopened'")), 1)
        db.event(
            "brief", "user", actor="local", pilot="held", approved_by="local", operation="replan", goal="b"
        )
        s._planning_requests({})
        skipped = db.events()[-1]["data"]
        self.assertEqual(skipped["status"], "skipped")
        self.assertIn("仍受阻：b", skipped["detail"])
        self.assertEqual(p.load_plan().items["b"]["blocked"], "manual")

    def test_operator_reopens_only_the_requested_branch(self):
        from tenon_runtime.runtime import _check_plan_task

        p, db, s = self.p, self.db, self.supervisor
        p.route(
            "problem",
            "compose",
            [self.child("a"), self.child("b")],
            steps=["use both"],
            target=self.target("problem"),
        )
        p.block("problem", "parent is blocked")
        original = p.plan.read_bytes()
        self.assertEqual(self.layer(), [])
        for key in ("problem", "missing"):
            with self.assertRaises(RunError):
                _check_plan_task(db, db.info()["config"], key)
        _check_plan_task(db, db.info()["config"], "a")
        db.start(plan_task="a")
        db.event(
            "issue_opened",
            "manager:b",
            goal="b",
            source="b",
            reopened=True,
            isolated=True,
            detail="not operator",
        )
        s._open()
        self.p = s.project
        self.assertEqual(self.layer(), ["a"])
        self.assertEqual(s._pruned(self.p.load_plan()), {"b", "problem"})
        self.assertEqual(self.p.plan.read_bytes(), original)
        self.assertEqual(self.p.next()["state"], "blocked")
        self.assertEqual(self.p.next()["ready"], [])
        with s._session("manager:a") as manager:
            manager._assign_batch([dict(goal="a", workspace="main", agent="prover:a", instruction="prove")])
        with self.assertRaises(RunError):
            _check_plan_task(db, db.info()["config"], "a")
        db.event(
            "manager_state",
            "manager:a",
            goal="a",
            status="abandoned",
            level=1,
            parent="problem",
            parents=["problem"],
            version=1,
        )
        s._open()
        self.assertFalse(s.project.reopened_scopes)

    def test_broken_joint_child_returns_to_caller_without_changing_frozen_header(self):
        p, db, s = self.p, self.db, self.supervisor
        child = self.child("a")
        child["target"]["header"] = "import Init\ntheorem Main.a : MissingType True := by"
        p.route(
            "problem", "compose", [child, self.child("b")], steps=["use both"], target=self.target("problem")
        )
        db.event("route", "manager:problem", goal="problem", declared=["a", "b"])
        with s._session("manager:a") as manager:
            manager._queue = s.queue
            (job,) = manager._assign_batch(
                [dict(goal="a", workspace="main", instruction="prove", agent="prover:a")]
            )
            db.job(job, "rejected", "handoff", dict(outcome="handoff", base=p.base("a")))
            db.event("issue_opened", goal="a", source="a", detail="handoff")
            ctx = manager.call("task.context", task="a")
            s._plan(manager, {}, [{"id": "a"}], None)
            self.assertIn("blocked", p.load_plan().items["a"])
            self.assertFalse(s._return_child_interface(manager, "a", ctx, {}))
            self.assertIn("MissingType", p.targets["a"]["header"])
            self.assertNotIn("blocked", p.load_plan().items["b"])
            self.assertEqual([(i["goal"], i["source"]) for i in management_log(db)[1]], [("problem", "a")])

    def diagnosed_root(self, manager, *, malformed=True):
        s = self.supervisor
        manager._queue = s.queue
        s.scope = {"items": [{"goal": "problem"}]}
        spec = self.target("problem")
        if malformed:
            spec["header"] = "import Init\ntheorem Main.problem {X : Type} (R : X → X → Prop) : R ≤ R := by"
        manager._model_call("proof.declare", task="problem", **spec)
        (job,) = manager._assign_batch(
            [dict(goal="problem", workspace="main", instruction="prove", agent="prover:problem")]
        )
        self.db.job(job, "rejected", "Lean error")
        version = s._diagnosis_version("problem", self.p.load_plan())
        record = dict(goal="problem", decision="replan", fingerprint="fp")
        self.db.event("doctor_decision", "doctor:problem", **record, version=version, detail="review")
        self.db.event("doctor_applied", "doctor:problem", **record)

    def test_only_same_deterministic_rejection_is_skipped(self):
        test = self.supervisor._same_rejection
        draft = dict(file="Main/P.lean", base="a", proof="rfl")
        error = "error: Main/P.lean:5:2: Type mismatch"
        self.assertTrue(test(draft, error, draft, "rfl"))
        for change in (dict(base="b"), dict(parts=["x"]), dict(modules=["x"]), dict(stale=True)):
            self.assertFalse(test(draft, error, {**draft, **change}, "rfl"))
        self.assertFalse(test(dict(draft, premises=["pending"]), error, draft, "rfl"))
        self.assertFalse(test(draft, error, draft, "simp"))
        for reason in ("timeout", error.replace("P.", "Other."), error.replace("Type mismatch", "timeout")):
            self.assertFalse(test(draft, reason, draft, "rfl"))

    def test_handled_does_not_mean_proved_until_the_caller_and_source_are_done(self):
        from types import SimpleNamespace

        db = self.db
        db.event("issue_opened", goal="problem", source="child", detail="gap")
        db.event("issue_handled", goal="problem", source="child", action="wait")
        plan = SimpleNamespace(states={"child": "done", "problem": "split"}, detached=set(), retired=set())
        self.assertFalse(management_log(db, verified=plan)[1])
        plan.states["problem"] = "done"
        plan.detached.add("child")
        management_log(db, verified=plan)
        self.assertFalse(db.rows("SELECT id FROM events WHERE kind='issue_resolved'"))
        plan.detached.clear()
        for _ in range(2):
            management_log(db, verified=plan)
        (resolution,) = [e["data"] for e in db.events() if e["kind"] == "issue_resolved"]
        self.assertEqual(resolution["action"], "verified")

    def test_only_the_first_located_header_error_on_the_exact_header_triggers_a_probe(self):
        from tenon_runtime.runtime import header_error

        draft = dict(file="M/T.lean", first_proof_line=4)
        err = "error: M/T.lean:3:12: failed to synthesize instance of type class"
        self.assertTrue(header_error(err, draft))
        for other in (
            None,
            err.replace("T.", "U."),
            err.replace(":3:", ":4:"),
            err.replace(":3:", ":0:"),
            "error: M/T.lean:4:4: tactic failed\n" + err,
            err.replace("failed to synthesize instance", "unsolved goals"),
        ):
            self.assertFalse(header_error(other, draft))

    def test_local_header_incident_can_return_a_broken_solo_interface(self):
        s = self.supervisor
        with s._session("manager:problem") as manager:
            self.diagnosed_root(manager)
            with self.db.connect(write=True) as conn:
                conn.execute("DELETE FROM events WHERE kind IN ('doctor_applied','doctor_decision')")
            self.assertFalse(s._retry_header(manager, "problem"))
            incident = {"location": {"decl": "Main.problem"}}
            self.assertTrue(s._retry_header(manager, "problem", incident=incident))
            self.assertNotIn("problem", self.p.targets)

    def test_manager_replans_only_an_unusable_model_interface_once(self):
        s = self.supervisor
        original = self.p.plan.read_bytes()
        with s._session("manager:problem") as manager:
            self.diagnosed_root(manager)
            check = manager._lean.check

            def probe(*args, **kwargs):
                self.assertEqual(s.queue.active, 0)
                self.assertEqual(s.queue.lean_snapshot()["active"], 1)
                return check(*args, **kwargs)

            with patch.object(manager._lean, "check", side_effect=probe):
                self.assertTrue(s._retry_header(manager, "problem"))
            self.assertEqual(s.queue.active, 0)
            self.assertNotIn("problem", self.p.targets)
            self.assertEqual(original, self.p.plan.read_bytes())
            _, issues = management_log(self.db)
            self.assertTrue(issues[-1]["reopened"])
            self.assertIn("LE", issues[-1]["detail"])
            self.diagnosed_root(manager)
            self.assertFalse(s._retry_header(manager, "problem"))
            self.assertIn("problem", self.p.targets)

    def test_flash_keeps_valid_declaration_after_proof_error(self):
        with self.supervisor._session("manager:problem") as manager:
            self.diagnosed_root(manager, malformed=False)
            self.assertFalse(self.supervisor._retry_header(manager, "problem"))
            self.assertIn("problem", self.p.targets)

    def test_manager_keeps_pinned_stale_and_already_referenced_declarations(self):
        s = self.supervisor
        with s._session("manager:problem") as manager:
            self.diagnosed_root(manager)
            with patch.object(manager._lean, "check", side_effect=AssertionError("unexpected probe")):
                s.fixed.add("problem")
                self.assertFalse(s._retry_header(manager, "problem"))
                s.fixed.clear()
                s.given["problem"] = "original"
                self.assertFalse(s._retry_header(manager, "problem"))
                s.given.clear()
                self.p.targets["dependent"] = dict(
                    self.target("other"), header="import Main.problem\ntheorem Main.other : True := by"
                )
                self.assertFalse(s._retry_header(manager, "problem"))
                self.p.targets.pop("dependent")
                with patch.object(s, "_diagnosis_version", return_value="different"):
                    self.assertFalse(s._retry_header(manager, "problem"))
            self.assertIn("problem", self.p.targets)

    def test_checked_handoff_requires_current_task_version_and_success(self):
        context = {"task": {"id": "child"}, "submit_checked": True}
        draft = dict(base="hash", revision=3, proof="rfl")
        ok = dict(task="child", revision=3, base="hash", ok=True)
        eligible = self.supervisor._submit_checked
        self.assertTrue(eligible(context, draft, ok))
        for bad in [dict(revision=1), dict(base="changed"), dict(ok=False), dict(task="other")]:
            self.assertFalse(eligible(context, draft, dict(ok, **bad)))
        for bad in [dict(stale=True), dict(proof="sorry"), dict(proof=""), dict(revision=4)]:
            self.assertFalse(eligible(context, dict(draft, **bad), ok))
        self.assertFalse(eligible(dict(context, submit_checked=False), draft, ok))

    def test_spare_slots_admit_only_fixed_direct_premises(self):
        p, db = self.p, self.db
        p.route(
            "problem",
            "compose",
            [self.child("a"), self.child("b")],
            steps=["use both"],
            target=self.target("problem"),
        )
        p.route("a", "derive", [self.child("leaf")], steps=["use leaf"])

        def early(slots=4):
            tasks = layered_frontier(
                db, p, p.next(early=True), db.pending(), db.conditions(), set(), slots=slots
            )
            return {t["id"] for t in tasks if t.get("early_parent") == "problem"}

        self.assertFalse(early())
        with self.supervisor._session("manager:problem") as manager:
            (job,) = manager._assign_batch(
                [dict(goal="problem", workspace="main", instruction="compose", agent="prover:problem")]
            )
        self.assertFalse(early(1))
        self.assertEqual(len(early(2)), 1)
        self.assertEqual(early(), {"a", "b"})
        self.assertEqual(self.layer(), ["problem"])
        db.job(job, "rejected", "interface changed")
        db.event("issue_opened", goal="problem", source="problem", detail="replan")
        self.assertFalse(early())

    def test_assigned_early_child_retains_level_but_does_not_unlock_next_level(self):
        p, db = self.p, self.db
        p.route("problem", "compose", [self.child("a")], steps=["use a"], target=self.target("problem"))
        p.route("a", "derive", [self.child("leaf")], steps=["use leaf"])
        db.assign(
            [
                dict(goal=k, workspace="main", instruction="compose", agent="prover:" + k)
                for k in ("problem", "a")
            ]
        )
        tasks = layered_frontier(db, p, p.next(early=True), db.pending(), [], set(), slots=4)
        self.assertEqual({t["id"]: t["level"] for t in tasks}, {"problem": 0, "a": 1})

    def test_parent_can_delegate_leaf_without_manager_turn_then_escalate(self):
        s = self.supervisor
        s.branch_context = True
        with s._session("manager:problem") as manager:
            contexts = {"problem": manager.call("task.context", task="problem")}
            child = dict(
                id="child",
                statement="child",
                source="",
                kind="claim",
                decl="Main.child",
                header=self.target("child")["header"],
                hint="use the interface",
            )
            action = dict(
                kind="route",
                goal="problem",
                via="combine",
                workspace="main",
                library="Main",
                decl="Main.problem",
                header="import Init\ntheorem Main.problem (n : Nat) : n = n ∧ n = n := by",
                steps=["one"],
                children=[child],
                reason="",
                instruction="",
                reuse=[],
            )
            s._act(action, "route", contexts, manager)
        (job,) = self.db.pending()
        self.assertEqual(job["goal"], "problem")
        self.db.job(job, "conditional", result=dict(premises=["child"]))
        s = Supervisor(Journal(self.db.path))
        s._open()
        s.branch_context = True
        ready = [t for t in s.project.next(early=True)["ready"] if t["id"] == "child"]
        self.assertFalse(s._dispatch_known([dict(ready[0], revising=True)]))
        self.assertTrue(s._dispatch_known(ready))
        (child,) = self.db.pending()
        self.assertEqual(child["instruction"], "use the interface")
        s.db.job(child, "rejected", "needs a new plan")
        self.assertFalse(s._dispatch_known(ready))
        self.assertFalse(s.db.agents())

    def test_parked_parent_revises_in_same_thread_after_child_escalation(self):
        db = self.db
        with self.supervisor._session("manager:problem") as manager:
            manager.call(
                "plan.route",
                task="problem",
                target=self.target("problem"),
                via="old",
                children=[self.child("child")],
                steps=["use child"],
            )
            self.assertEqual(self.layer(), ["problem"])
            db.begin_turn("manager:problem", "plan")
            db.thread("manager:problem", "thread")
            db.end_turn("manager:problem", 1, True)
            job = manager._assign_batch(
                [dict(goal="problem", workspace="main", instruction="compose", agent="prover:problem")]
            )[0]
        db.job(job, "conditional", result=dict(premises=["child"]))
        self.assertIn("child", self.layer())
        with self.supervisor._session("manager:child") as child:
            with self.assertRaises(RunError):
                child.call("plan.route", task="problem", via="foreign", children=[], steps=[])
            db.event("issue_opened", goal="child", source="child", category="definition", detail="bad source")
            child.call("task.block", task="child", reason="interface gap")
        self.assertEqual(self.layer(), ["problem"])
        saved = Supervisor(Journal(db.path))
        saved._open()
        self.assertEqual(db.begin_turn("manager:problem", "plan")[0], "thread")
        db.end_turn("manager:problem", 1, True)
        with saved._session("manager:problem") as manager:
            info = manager.call("task.context", task="problem")["manager"]
            self.assertEqual(info["issues"][0]["detail"], "interface gap")
            self.assertEqual(info["issues"][0]["category"], "definition")
            manager.call(
                "plan.route",
                task="problem",
                via="new",
                children=[self.child("other")],
                steps=["use other"],
                reason="correct interface",
            )
        self.p = saved.project
        self.assertFalse(db.conditions())
        self.assertEqual(self.layer(), ["problem"])
        scopes, issues = management_log(db)
        self.assertFalse(issues)
        self.assertEqual(scopes["child"]["status"], "abandoned")
        self.assertEqual(scopes["problem"]["version"], 2)
        self.assertEqual(len(db.rows("SELECT id FROM events WHERE kind='invalidated'")), 1)

    def test_shared_scope_has_one_thread_and_reports_to_both_parents(self):
        p, db = self.p, self.db
        p.split("problem", "use both", [dict(id=k, statement=k) for k in ("a", "b")])
        p.route("a", "first", [self.child("shared")], steps=["one"], target=self.target("a"))
        p.route("b", "second", ["shared"], steps=["two"], target=self.target("b"))
        scope = manager_context(db, p, "shared")
        self.assertEqual(scope["level"], 2)
        self.assertEqual(scope["parents"], ["a", "b"])
        with self.supervisor._session("manager:shared") as manager:
            manager.call("task.block", task="shared", reason="missing hypothesis")
        self.assertEqual({i["goal"] for i in management_log(db)[1]}, {"a", "b"})
        self.assertCountEqual(self.layer(), ["a", "b"])
        with self.supervisor._session("manager:shared") as manager:
            manager.call("task.resume", task="shared")
        db.event("issue_opened", goal="shared", source="shared", detail="inspect", reopened=True)
        self.layer()
        scopes, issues = management_log(db)
        self.assertEqual([(i["goal"], i["source"]) for i in issues], [("shared", "shared")])
        for key in ("a", "b"):
            self.assertNotEqual(scopes[key]["status"], "revising")
            self.assertEqual(scopes[key]["version"], 1)

    def test_concurrent_plans_can_reuse_a_just_published_definition(self):
        p = self.p
        p.split("problem", "two outputs", [dict(id=k, statement=k) for k in ("a", "b")])
        with self.supervisor._session("manager:b") as manager:
            contexts = {"b": manager.call("task.context", task="b")}
            shared = dict(
                id="shared",
                kind="definition",
                statement="A shared value",
                target=dict(
                    workspace="main",
                    file="Main/Value.lean",
                    decl="Main.value",
                    header="import Init\ndef Main.value : Nat := by",
                ),
            )
            p.route("a", "prepare shared", [shared], steps=["prepare"])
            child = dict(
                id="second",
                source="",
                statement="Another value",
                kind="definition",
                decl="Main.another",
                header="import Init\ndef Main.another : Nat := by",
            )
            action = dict(
                kind="route",
                goal="b",
                via="prepare",
                steps=["prepare"],
                decl="",
                header="",
                library="Main",
                workspace="main",
                reuse=[],
                children=[child],
                reason="",
                instruction="",
            )
            result = self.supervisor._act(action, "", contexts, manager)
            self.assertEqual(result["definitions"][0]["id"], "shared")
            self.assertNotIn("second", p.targets)
            self.supervisor._act(dict(action, children=[], reuse=["shared"]), "", contexts, manager)
            self.assertEqual(set(p.targets), {"shared"})
            self.assertEqual(manager_context(self.db, p, "shared")["parents"], ["a", "b"])
            self.assertEqual(self.layer(), ["shared"])

    def test_second_parallel_definition_and_bad_child_read_do_not_block_parent(self):
        from unittest.mock import patch
        from tenon_runtime.scheduling import Policy

        s, p = self.supervisor, self.p
        s.policy = Policy("auto", 4)
        p.split("problem", "three outputs", [dict(id=k, statement=k) for k in ("a", "b", "c")])

        def define(key):
            return dict(
                id=key,
                kind="definition",
                statement=key,
                target=dict(
                    workspace="main",
                    file=f"Main/{key}.lean",
                    decl=f"Main.{key}",
                    header=f"import Init\ndef Main.{key} : Nat := by",
                ),
            )

        child = dict(
            id="copy",
            kind="definition",
            statement="shared",
            decl="Main.shared",
            source="",
            header=define("shared")["target"]["header"],
        )
        route = dict(
            kind="route",
            goal="b",
            via="prepare",
            steps=["prepare"],
            decl="",
            header="",
            library="Main",
            workspace="main",
            reuse=[],
            children=[child],
            reason="",
            instruction="",
        )

        def actions():
            yield dict(kind="task.context", task="notRegistered")
            yield dict(kind="task.context", task="b")
            p.route("a", "first", [define("first")], steps=["first"])
            yield route
            p.route("c", "shared", [define("shared")], steps=["shared"])
            yield route
            yield dict(kind="task.context", task="copy")
            yield dict(route, children=[], reuse=["shared"])

        calls = (dict(message="planning", action=act) for act in actions())
        report = p.next(early=True)
        with (
            patch.object(s.agents, "turn", side_effect=calls),
            patch.object(
                s.agents, "diagnose", side_effect=AssertionError("unrelated failures counted together")
            ),
        ):
            s._direct(report, [t for t in report["ready"] if t["id"] == "b"], "b")
        self.assertNotIn("copy", p.targets)
        self.assertEqual(set(manager_context(self.db, p, "shared")["parents"]), {"b", "c"})
        failures = [e["data"] for e in self.db.events() if e["kind"] == "invalid_action"]
        self.assertEqual(failures[-2]["owner"], "shared")
        self.assertEqual(failures[-1]["resource"], "copy")
        self.assertIn("copy", failures[-1]["reason"])

    def test_scope_evidence_and_targeted_wakeup_survive_restart(self):
        from unittest.mock import patch
        from tenon_runtime.scheduling import Policy

        s, p = self.supervisor, self.p
        s.policy = Policy("auto", 4)
        p.split("problem", "two outputs", [dict(id=k, statement=k) for k in ("a", "b")])
        report = p.next(early=True)
        with (
            patch.object(
                s.agents,
                "turn",
                return_value=dict(message="read", action=dict(kind="task.context", task="pending")),
            ),
            patch.object(
                s.agents, "diagnose", return_value=dict(decision="stop", message="missing task")
            ) as doctor,
        ):
            s._direct(report, [t for t in report["ready"] if t["id"] == "b"], "b")
        key, evidence = doctor.call_args.args
        self.assertEqual(key, "b")
        self.assertTrue(evidence["in_scope"])
        self.assertEqual(evidence["planning"][0]["resource"], "pending")
        s._retry_changed({})
        self.assertTrue(p.show()["goals"]["b"]["blocked"])
        p.route("a", "provide", [self.child("pending")], steps=["prepare"], target=self.target("a"))
        s = Supervisor(self.db)
        s._open()
        s._retry_changed({"b"})
        self.assertTrue(p.show()["goals"]["b"]["blocked"])
        s._retry_changed({})
        self.assertFalse(p.show()["goals"]["b"].get("blocked"))
        self.assertFalse(self.db.pending())
        s._retry_changed({})
        self.assertEqual(len(self.db.rows("SELECT id FROM events WHERE kind='doctor_reopened'")), 1)

    def test_changed_reference_only_reopens_matching_doctor_block(self):
        from unittest.mock import patch
        from tenon_runtime import references
        from tenon_runtime.scheduling import Policy

        s, p = self.supervisor, self.p
        s.policy = Policy("auto", 4)
        p.split("problem", "two outputs", [dict(id=k, statement=k) for k in ("a", "b")])
        with (
            s._session("manager:b") as session,
            patch.object(s.agents, "diagnose", return_value=dict(decision="stop", message="missing paper")),
        ):
            self.assertEqual(session.call("reference.search", id="", query="SpecialLemma")["total"], 0)
            s._rescue(session, "b", {"missing_references": ["SpecialLemma"]}, "absent", forced=True)
        with s._session("manager:a") as session:
            session.call("task.block", task="a", reason="manual")
        for content in ("Unrelated lemma", "SpecialLemma"):
            references.dispatch(
                self.db.home,
                dict(run=self.db.id, action="upload", file=dict(name="source.md", content=content)),
            )
            s._retry_changed({})
            goals = p.show()["goals"]
            self.assertEqual(goals["a"]["blocked"], "manual")
            self.assertEqual(bool(goals["b"].get("blocked")), content != "SpecialLemma")
        self.assertFalse(self.db.pending() or self.db.conditions())

    def test_issue_from_prover_wakes_same_scope_before_lower_layer(self):
        p, db = self.p, self.db
        p.route(
            "problem",
            "call child",
            [self.child("helper")],
            steps=["call helper"],
            target=self.target("problem"),
        )
        job = db.assign(
            [dict(goal="problem", workspace="main", instruction="compose", agent="prover:problem")]
        )[0]
        self.supervisor._reject(dict(job, result=dict(proof="")), "interface missing")
        self.assertEqual(self.layer(), ["problem"])
        context = manager_context(db, p, "problem")
        self.assertEqual(
            context["issues"], [dict(goal="problem", source="problem", detail="interface missing")]
        )
        self.assertEqual(management_log(db)[0]["problem"]["status"], "revising")

    def test_named_prior_dependencies_survive_context_limit_without_authorizing_aliases(self):
        p, db = self.p, self.db
        p.route("problem", "use child", [self.child("child")], target=self.target("problem"), steps=["apply"])
        prior = {"main#old": "Main.old", "main#hidden": "Main.hidden", "elsewhere#alt": "Alt.x"}
        prior.update({f"main#n{i}": f"Main.n{i}" for i in range(75)})
        sources = [
            dict(proof="main#hidden", decl="Main.hidden", goal="hidden", mode="exclude"),
            dict(proof="main#keep", decl="Main.keep", goal="keep", mode="prefer"),
        ]
        info = db.info()
        info["config"].update(prior_proofs=prior, revision_contract=dict(sources=sources))
        with (
            self.supervisor._session("manager:child") as manager,
            patch.object(db, "info", return_value=info),
            patch.object(p, "_historical_modules", return_value={"Main.old": {"ref": "main#old"}}) as lookup,
        ):
            context = manager_context(db, p, "child", reusable=True)
            lookup.assert_not_called()
            self.assertNotIn("reuse_hint", context)
            db.event("issue_opened", goal="child", source="child", detail="Main.old Main.hidden Alt.x")
            context = manager_context(db, p, "child", reusable=True)
            lookup.assert_called_once_with("main", {"Main.old"}, hints=True)
            self.assertEqual(len(context["prior_proofs"]), 60)
            self.assertNotIn("main#hidden", context["prior_proofs"])
            self.assertEqual(context["prior_proofs"]["main#old"], "Main.old")
            self.assertEqual(context["prior_proofs"]["main#keep"], "Main.keep")
            self.assertIn("leanblock.use", context["reuse_hint"])
            for alias in ("Main.old", "old"):
                with self.assertRaisesRegex(RunError, "main#old"):
                    manager._authorize(p, "plan.route", "child", None, dict(children=[alias]))
            with self.assertRaisesRegex(RunError, "未登记"):
                manager._authorize(p, "plan.route", "child", None, dict(children=["Main.hidden"]))
            # A suggestion alone cannot authorize an absent ledger entry.
            with self.assertRaisesRegex(RunError, "未登记"):
                manager._authorize(p, "plan.route", "child", None, dict(children=["main#old"]))

    def test_kernel_audit_failure_returns_the_route_without_removing_the_dependency(self):
        from tenon.kernel_gate import DISCARDED_REFERENCE

        p, db = self.p, self.db
        p.route("problem", "use child", [self.child("child")], target=self.target("problem"), steps=["apply"])
        before = p.plan.read_bytes()
        (job,) = db.assign(
            [dict(agent="prover:problem", goal="problem", workspace="main", instruction="use child")]
        )
        reason = f"tenon verify failed (1)\nproblem {DISCARDED_REFERENCE}Main.child"
        with patch("tenon_runtime.flash.selected", return_value=False):
            self.supervisor._reject(dict(job, result={"proof": "rfl"}), reason)
        self.assertEqual(db.pending(), [])
        self.assertEqual(p.plan.read_bytes(), before)
        (issue,) = manager_context(db, p, "problem")["issues"]
        self.assertIn("未实际使用 child", issue["detail"])
        self.assertIn(DISCARDED_REFERENCE, issue["detail"])

    def test_drain_closes_admission_and_persists_both_inflight_replies(self):
        self._finish_turns("drain")

    def test_call_budget_exhaustion_preserves_already_admitted_turns(self):
        self._finish_turns("budget")

    def _finish_turns(self, reason):
        import json
        from threading import Barrier, Event
        from types import SimpleNamespace
        from unittest.mock import patch

        db, supervisor = self.db, self.supervisor
        # The supervisor refreshes its live limit from the journal at each frontier.
        config = dict(supervisor.config, max_agents=2)
        if reason == "budget":
            config["max_turns"] = 2
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (json.dumps(config),))
        self.p.split("problem", "three independent inputs", [dict(id=k, statement=k) for k in "abc"])
        admitted, ready, requested = [], Barrier(2), Event()

        def client(name, slot, proof, model):
            def turn(prompt, schema, *, cancel, **options):
                goal = name.split(":")[1]
                admitted.append(goal)
                self.assertLessEqual(len(admitted), 2)
                if ready.wait(timeout=5) == 0:
                    if reason == "drain":
                        db.control("drain")
                    requested.set()
                else:
                    self.assertTrue(requested.wait(5))
                    self.assertFalse(cancel.cancel_workers.wait(0.3))
                    self.assertFalse(cancel.is_set())
                return name, dict(
                    message="declare",
                    action=dict(
                        kind="declare",
                        goal=goal,
                        workspace="main",
                        library="Main",
                        decl="Main." + goal,
                        header=self.target(goal)["header"],
                        instruction="compose",
                    ),
                )

            return SimpleNamespace(turn=turn)

        with db.lock(), patch.object(supervisor.agents, "_client", client):
            db.start()
            db.state("running")
            supervisor.run()
        self.assertEqual(db.info()["state"], "paused")
        self.assertEqual(len(admitted), 2)
        self.assertCountEqual([job["goal"] for job in db.pending()], admitted)
        self.assertEqual(len(db.rows("SELECT * FROM events WHERE kind='model_request'")), 2)
        self.assertFalse(supervisor.agents.active)
