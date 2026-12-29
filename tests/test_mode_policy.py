"""Offline scheduling decisions and the durable Prover/Manager feedback path."""

import json
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from tenon_runtime.codex import DEFAULT_MODEL
from tenon_runtime.role_models import policy as role_policy
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scheduling import DEFAULT_MODE, MODES, Policy, SingleProgress
from tenon_runtime.state import Journal, RunError, encode

if __package__:
    from . import test_runtime_conditional as conditional
else:
    import test_runtime_conditional as conditional


ADVICE = dict(priority="normal", difficulty="high", alternatives=False, reason="多处分支共用")
NOTE = dict(completed="找到接口", remaining="核对参数", obstacle="math", recommendation="replan")


class PolicyTests(unittest.TestCase):
    def test_manual_strategies_and_priority_invariants_hold_in_every_mode(self):
        self.assertEqual(DEFAULT_MODE, "economy")
        self.assertCountEqual(MODES, ("economy", "fast"))
        self.assertEqual(Policy("auto", 4).mode, DEFAULT_MODE)
        with self.assertRaises(RunError):
            Policy("auto", 4, "unknown")
        for mode in MODES:
            with self.subTest(mode=mode):
                for strategy in ("solo", "direct", "grouped", "hierarchical"):
                    p = Policy(strategy, 4, mode)
                    self.assertEqual(p.grouping("solo", 4, False)[0], strategy)
                    self.assertEqual(p.window, 1 if strategy in ("solo", "direct") else 8)
                    self.assertEqual(p.lookahead, 0)
                p = Policy("auto", 4, mode)
                task = dict(level=1, action="prove")
                critical = dict(ADVICE, priority="critical")
                self.assertEqual(p.rank(dict(task, revising=True), hint=critical), 0)
                self.assertEqual(p.rank(dict(task, action="replan"), ("g", 4), critical), 0)
                self.assertLess(p.rank(dict(task, parents=["a", "b"])), p.rank(task))
                self.assertLess(p.rank(dict(task, kind="definition")), p.rank(task))
                self.assertLess(p.rank(dict(task, action="compose")), p.rank(task))
                self.assertLess(p.rank(task, hint=critical), p.rank(task))
                self.assertLess(p.rank(dict(level=0)), p.rank(task, hint=critical))

    def test_backpressure_only_reduces_new_admissions(self):
        policy = Policy("auto", 8, "fast")
        lean = dict(waiting=[], limit=3)
        self.assertEqual(policy.admission(lean), 11)
        lean["waiting"] = ["prove:c"] * 4
        self.assertEqual(policy.admission(lean), 8)
        self.assertTrue(policy.busy(lean))
        lean.update(pressure=True, limit=1)
        self.assertEqual(policy.admission(lean), 2)
        self.assertEqual(Policy("solo", 8).admission(lean), 1)

    def test_optimization_targets_affect_only_eligible_decisions(self):
        economy, fast = (Policy("auto", 4, m) for m in ("economy", "fast"))
        self.assertEqual((economy.lookahead, fast.lookahead), (0, 4))
        self.assertEqual(economy.review_limit(5), 2)
        self.assertEqual(fast.review_limit(5), 5)
        self.assertEqual(economy.grouping("solo", 8, False)[0], "solo")
        self.assertEqual(fast.grouping("solo", 8, False), ("grouped", 2))
        self.assertEqual(Policy("auto", 1, "fast").grouping("solo", 8, False)[0], "solo")
        self.assertEqual(economy.grouping("solo", 5, True), ("grouped", 3))
        task = dict(action="prove")
        self.assertEqual(fast.rank(task, hint=ADVICE), fast.rank(task))
        self.assertEqual(economy.rank(task, hint=ADVICE), economy.rank(task))

    def test_auto_caps_widen_only_for_simple_fixed_frontiers(self):
        keys = [f"k{i}" for i in range(64)]
        jobs = [
            dict(workspace="main", goal=k, instruction="", agent="prover:" + k, first_attempt=True)
            for k in keys
        ]
        items = {k: dict(header="lemma", workspace="main") for k in keys}
        edges = {k: [] for k in keys}
        edges["root"] = keys
        plan = SimpleNamespace(
            validation="lean",
            root="root",
            order=[*keys, "root"],
            items={**items, "root": {}},
            premises=edges.__getitem__,
            parents={k: ["root"] for k in keys},
        )

        def peak(
            strategy="auto", slots=4, mode="fast", model="gpt-6.3-astra", revision=1, split=False, goal="root"
        ):
            host = SimpleNamespace(
                strategy=strategy,
                policy=Policy(strategy, slots, mode),
                db=SimpleNamespace(home=None),
                config=dict(model=model, revision=revision),
                project=SimpleNamespace(targets=items, goal=goal),
                _pending_reads={},
                fixed=set(keys),
                individual=set(),
                grouped=set(keys) if split else set(),
            )
            groups = Supervisor._proof_groups(host, jobs, plan)
            self.assertTrue(all(sum(j["goal"] == key for j in group) == 1 for key, group in groups.items()))
            return max(map(len, groups.values()))

        self.assertEqual(peak(), 8)
        for k in keys[:8]:
            plan.parents[k].append("other")
        self.assertEqual(peak(), 13)
        self.assertEqual(peak(slots=8), 8)
        for case in (
            dict(mode="economy"),
            dict(slots=1),
            dict(strategy="grouped"),
            dict(revision=2),
            dict(goal=keys[-1]),
            dict(split=True),
            dict(model="other"),
        ):
            with self.subTest(case=case):
                self.assertEqual(peak(**case), 6)
        jobs[0]["first_attempt"] = False
        self.assertEqual(peak(), 6)
        jobs[0]["first_attempt"] = True
        jobs[0]["instruction"] = "a" * 500
        self.assertEqual(peak(), 8)
        jobs[0]["instruction"] = "a" * 800
        self.assertEqual(peak(), 6)
        jobs[0]["instruction"] = ""
        for i in range(1, 30):
            edges[keys[i]] = [keys[i - 1]]
        self.assertEqual(peak(), 6)

    def test_only_current_lean_progress_resets_the_stall_counter(self):
        progress = SingleProgress(3)

        def review(line, base="v1", **changes):
            draft = dict(task="p", base=base, first_proof_line=4, revision=1)
            check = dict(draft, ok=False, diagnostics=[dict(line=line, severity="error", message="missing")])
            check.update(changes)
            return progress.review(draft, check, ("test",), {})

        review(4)
        review(6, revision=None)
        self.assertEqual(progress.best, (4, -1))
        review(5)
        self.assertEqual(progress.best, (5, -1))
        self.assertEqual(progress.steps, 1)
        review(7, base="v2")
        self.assertEqual(progress.repeats, 1)
        review(7, base="v2")
        self.assertTrue(review(7, base="v2"))
        self.assertEqual(progress.outcome, "stalled")
        review(2, base="v3")
        self.assertTrue(review(2, base="v3"))
        self.assertEqual(progress.outcome, "interface")

    def test_unsolved_goal_on_by_is_not_a_header_error_or_a_repeated_prefix(self):
        watch = SingleProgress(3)
        draft = dict(task="p", revision=2, base="abc", first_proof_line=20)

        def review(goal, *others):
            error = dict(
                line=19,
                column=11,
                severity="error",
                message="unsolved goals\n" + ("a : Nat\n" * 70) + "⊢ " + goal,
            )
            check = dict(draft, ok=False, diagnostics=[error, *others])
            return watch.review(draft, check, ("task",), {})

        self.assertIsNone(review("P"))
        self.assertIsNone(review("Q"))
        self.assertEqual(watch.repeats, 1)
        self.assertIsNone(review("Q"))
        self.assertIn("⊢ Q", review("Q"))
        self.assertEqual(watch.outcome, "stalled")
        self.assertIsNone(review("Q", dict(line=22, severity="error", message="unknown tactic")))
        self.assertEqual(watch.best, (22, -1))
        self.assertEqual(watch.repeats, 1)
        for target in ("R", "S"):
            remaining = dict(line=39, severity="error", message="unsolved goals\n⊢ " + target)
            self.assertIsNone(review("Q", remaining))
            self.assertEqual(watch.best, (39, -1))
            self.assertEqual(watch.repeats, 1)

    def test_feedback_cannot_force_replanning_without_repeated_evidence(self):
        draft = dict(task="p", revision=2, base="abc", first_proof_line=4)
        for check, note, expected in [
            (dict(error="LSP error"), dict(NOTE, obstacle="engineering"), "engineering"),
            (dict(diagnostics=[dict(line=5, message="unknown", severity="error")]), NOTE, "stalled"),
        ]:
            watch = SingleProgress(5)
            result = dict(draft, ok=False, **check)
            self.assertIsNone(watch.review(draft, result, ("task",), {}, note=note))
            self.assertTrue(watch.review(draft, result, ("task",), {}, note=note))
            self.assertEqual(watch.outcome, expected)


class SchedulingJournalTests(unittest.TestCase):
    def setUp(self):
        conditional.ConditionalRuntimeTests.setUp(self)
        config = dict(
            self.db.info()["config"],
            management="layered",
            strategy="auto",
            context_scope="branch",
            mode="fast",
            model=DEFAULT_MODEL,
        )
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=?", (encode(config),))
        self.sup = self.reopen()
        self.assignment = dict(
            agent="prover:problem", goal="problem", workspace="main", instruction="compose"
        )

    def reopen(self):
        sup = Supervisor(Journal(self.db.path))
        sup._open()
        return sup

    def test_live_switch_is_seen_at_the_next_frontier(self):
        from tenon_runtime.state import set_mode

        with self.db.connect(write=True) as db:
            set_mode(db, db.execute("SELECT state,config FROM run").fetchone(), "economy", channel="cli")
        self.assertEqual(self.sup.policy.mode, "fast")
        self.sup._next()
        self.assertEqual(self.sup.policy.mode, "economy")
        self.assertEqual(self.sup.policy.lookahead, 0)

    def test_retired_mode_reopens_in_economy_and_only_new_requests_use_it(self):
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=json_set(config, '$.mode', 'solve')")
        self.db.event("model_request", "prover:problem", mode="solve")
        supervisor = self.reopen()
        self.assertEqual(supervisor.policy.mode, "economy")
        supervisor._next()
        self.assertEqual(supervisor.policy.mode, "economy")
        self.db.begin_turn("manager:problem", "plan")
        self.db.end_turn("manager:problem", 1, True)
        modes = [e["data"]["mode"] for e in self.db.events() if e["kind"] == "model_request"]
        self.assertEqual(modes, ["solve", "economy"])
        self.assertEqual(self.db.info()["config"]["mode"], "solve")
        self.db.start()
        self.db.state("stopped")
        self.assertEqual(self.db.info()["config"]["mode"], "economy")

    def test_effort_counts_failed_candidates_only_and_respects_role_settings(self):
        def effort(mode="fast", **overrides):
            config = dict(model=DEFAULT_MODEL, mode=mode, **overrides)
            with self.db.connect() as db:
                return role_policy(db, config, "prover", "problem", False)

        def reject(result):
            (job,) = self.db.assign([self.assignment])
            self.db.job(job, "rejected", result=result)

        for outcome in ("handoff", "interface", "stalled"):
            reject(dict(proof="unfinished draft", outcome=outcome))
        reject(dict(proof="  "))
        self.assertEqual(effort(), (DEFAULT_MODEL, "medium"))
        reject(dict(proof="exact bad", progress=dict(NOTE, obstacle="engineering", recommendation="wait")))
        self.assertEqual(effort("economy")[1], "medium")
        self.assertEqual(effort("solve")[1], "medium")
        self.assertEqual(effort("fast")[1], "high")
        reject(None)  # Legacy failures lack a stored candidate.
        self.assertEqual(effort()[1], "xhigh")
        reject(dict(proof="exact bad"))
        self.assertEqual(effort()[1], "max")
        self.assertEqual(effort(prover_effort="low"), (DEFAULT_MODEL, "low"))
        self.assertEqual(effort(role_models={"prover": "other-model"}), ("other-model", None))

    def test_route_and_dispatch_hints_expire_on_interface_change_or_detach(self):
        self.sup._remember_hints(
            "manager:problem", "problem", [dict(id="child", scheduling=ADVICE, hint="  use seed  ")]
        )
        reopened = self.reopen()
        self.assertEqual(reopened._hint("child")["instruction"], "use seed")
        self.assertEqual(reopened._hint("child")["scheduling"], ADVICE)
        reopened.project.targets["child"]["header"] += " "
        self.assertFalse(reopened._hint("child"))
        reopened._remember_hints(
            "manager:problem", "problem", [dict(goal="problem", scheduling=ADVICE)], removed=["child"]
        )
        current = self.reopen()
        self.assertFalse(current._hint("child"))
        self.assertEqual(current._hint("problem")["scheduling"], ADVICE)
        current._remember_hints("manager:problem", "problem", [dict(goal="problem")], removed=["problem"])
        self.assertFalse(self.reopen()._hint("problem"))
        self.assertFalse(self.db.pending())

    def test_dispatch_and_hint_share_a_transaction(self):
        import sqlite3

        sup = self.sup
        action = dict(kind="dispatch", jobs=[dict(goal="problem", instruction="compose", scheduling=ADVICE)])
        with sup._session("manager:problem") as manager:
            contexts = dict(problem=manager.call("task.context", task="problem"))
            with self.db.connect(write=True) as conn:
                conn.execute("""CREATE TRIGGER reject_assignment BEFORE INSERT ON jobs
                                BEGIN SELECT RAISE(ABORT,'test rollback'); END""")
            with self.assertRaises(sqlite3.IntegrityError):
                sup._act(action, "compose", contexts, manager)
            self.assertFalse(sup._hint("problem"))
            self.assertFalse(self.reopen()._hint("problem"))
            self.assertFalse(self.db.pending())
            with self.db.connect(write=True) as conn:
                conn.execute("DROP TRIGGER reject_assignment")
            sup._act(action, "compose", contexts, manager)
        self.assertEqual(self.reopen()._hint("problem")["scheduling"], ADVICE)
        self.assertEqual(len(self.db.pending()), 1)

    def test_resumed_failed_cycles_send_only_the_matched_draft_to_the_manager(self):
        from tenon_runtime.lean import LeanTools

        (job,) = self.db.assign([self.assignment])
        for n in range(3):
            for _ in range(5):
                self.db.event(
                    "tool_call",
                    job["agent"],
                    job_id=job["id"],
                    tool="proof.read",
                    outcome="success",
                    origin="model",
                )
            if n < 2:
                self.db.event(
                    "tool_call",
                    job["agent"],
                    job_id=job["id"],
                    tool="proof.edit",
                    outcome="success",
                    origin="model",
                    ok=False,
                    input_hash=str(n),
                )
        sup = self.reopen()
        error = dict(severity="error", line=9, column=1, message="unsolved goals\n⊢ False")
        action = dict(kind="proof.edit", check=True, proof="exact false")
        with (
            patch("tenon_runtime.flash.selected", return_value=True),
            patch.object(LeanTools, "check", return_value=dict(ok=False, diagnostics=[error])),
            patch.object(sup.agents, "turn", side_effect=[dict(message="try", proof=action)]) as turn,
        ):
            sup._propose(job)
        self.assertEqual(turn.call_count, 1)
        (delivered,) = self.db.pending()
        self.assertEqual(delivered["result"]["outcome"], "stalled")
        self.assertIn("连续 3 轮", delivered["detail"])
        sup._conditional(delivered, ["child"])
        sup = self.reopen()
        report = sup.project.next(early=True)
        ready = [t for t in report["ready"] if t["id"] == "problem"]
        with patch.object(sup.agents, "turn", side_effect=InterruptedError) as turn:
            with self.assertRaises(InterruptedError):
                sup._direct(report, ready, "problem")
        text = turn.call_args.args[2][0]
        manager = json.loads(text.splitlines()[-1])["contexts"]["problem"]["manager"]
        review = manager["issues"][-1]["incident"]["draft_review"]
        self.assertEqual(review["excerpt"], "exact false")
        self.assertFalse(review["verified"])
        self.assertEqual(review["errors"][0]["message"], error["message"])
        self.assertFalse(self.db.conditions())
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='accepted'"))

    def test_lookup_handoff_preserves_visible_candidates_and_leaves_proof_unverified(self):
        (job,) = self.db.assign([dict(self.assignment, instruction="查阅 Main.seed 与 Main.private")])
        for _ in range(5):
            self.db.event(
                "tool_call",
                job["agent"],
                tool="file.read",
                job_id=job["id"],
                origin="model",
                outcome="success",
            )
        sup = self.reopen()
        action = dict(kind="task.propose", message="缺少转换引理")
        with (
            patch("tenon_runtime.flash.selected", return_value=True),
            patch.object(sup.agents, "turn", return_value=dict(message="review", proof=action)) as turn,
        ):
            sup._propose(job)
        self.assertNotIn("lean.search", str(turn.call_args.args[2][1]))
        (delivered,) = self.db.pending()
        self.assertEqual(delivered["result"]["read_streak"], 5)
        self.assertIn("缺少转换引理", delivered["detail"])
        sup._conditional(delivered, ["child"])
        sup = self.reopen()
        report = sup.project.next(early=True)
        ready = [t for t in report["ready"] if t["id"] == "problem"]
        with patch.object(sup.agents, "turn", side_effect=InterruptedError) as turn:
            with self.assertRaises(InterruptedError):
                sup._direct(report, ready, "problem")
        text = turn.call_args.args[2][0]
        view = json.loads(text.splitlines()[-1])["contexts"]["problem"]["lookup_handoff"]
        self.assertEqual(view["reads"], 5)
        self.assertEqual([c["id"] for c in view["candidates"]], ["child"])
        self.assertNotEqual(view["candidates"][0]["state"], "done")
        self.assertFalse(self.db.conditions())
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='accepted'"))

    def test_handoff_feedback_reaches_manager_and_next_prover_without_verifying(self):
        (job,) = self.db.assign([self.assignment])
        replies = [
            dict(message="progress", proof=dict(kind="proof.read"), progress=NOTE),
            dict(message="review", proof=dict(kind="task.propose", message="review"), progress=None),
        ]
        with patch.object(self.sup.agents, "turn", side_effect=replies):
            self.sup._propose(job)
        (delivered,) = self.db.pending()
        self.assertEqual(delivered["result"]["progress"], NOTE)
        self.assertEqual(delivered["result"]["outcome"], "handoff")
        self.sup._conditional(delivered, ["child"])  # Empty handoff rejects before invoking Lean.
        sup = self.reopen()
        report = sup.project.next(early=True)
        ready = [t for t in report["ready"] if t["id"] == "problem"]
        dispatch = dict(kind="dispatch", jobs=[dict(goal="problem", instruction="retry", scheduling=ADVICE)])
        response = dict(message="retry", action=dispatch, progress=dict(NOTE, recommendation="continue"))
        with patch.object(sup.agents, "turn", return_value=response) as turn:
            sup._direct(report, ready, "problem")
        prompt = json.loads(turn.call_args.args[2][0].splitlines()[-1])
        self.assertEqual(prompt["contexts"]["problem"]["prior_progress"], NOTE)
        self.assertEqual(sup._hint("problem")["scheduling"], ADVICE)
        (new_job,) = self.db.pending()
        with patch.object(
            sup.agents, "turn", return_value=dict(message="try", proof="exact Main.seed")
        ) as turn:
            sup._propose(new_job)
        prompt = json.loads(turn.call_args.args[2][0].splitlines()[-1])
        self.assertEqual(prompt["context"]["prior_progress"], NOTE)
        self.assertNotIn("progress", self.db.pending()[0]["result"])
        reports = [e["data"] for e in self.db.events(limit=100) if e["kind"] == "progress_report"]
        self.assertCountEqual([r["role"] for r in reports], ["prover", "manager"])
        self.assertFalse(self.db.conditions())
        self.assertFalse(self.db.rows("SELECT id FROM events WHERE kind='accepted'"))


class AutoModeIntegration(unittest.TestCase):
    """Same two fixed interfaces, fresh projects, offline model, real Lean."""

    def test_all_modes_preserve_the_gate_with_different_dispatch(self):
        from threading import Barrier
        from types import SimpleNamespace
        from tenon_runtime.report import review

        if __package__:
            from .test_proof_batch import submit
        else:
            from test_proof_batch import submit

        for mode, calls in (("economy", 1), ("fast", 2)):
            with self.subTest(mode=mode):
                conditional.ConditionalRuntimeTests.setUp(self)
                db, project = self.db, self.project
                config = dict(
                    db.info()["config"],
                    management="layered",
                    strategy="auto",
                    context_scope="branch",
                    fixed=list(project.targets),
                    max_agents=4,
                    mode=mode,
                )
                with db.connect(write=True) as conn:
                    conn.execute("UPDATE run SET config=?", (encode(config),))
                sup = Supervisor(db)
                overlap = Barrier(2, timeout=15)
                bodies = dict(child="rfl", problem="exact Main.seed")

                def client(name, slot, proof, model):
                    def respond(prompt, schema, **options):
                        db.thread(name, name, proof=proof)
                        if "action" in schema["properties"]:
                            self.assertNotEqual(mode, "fast")
                            return name, dict(message="batch", action=submit(**bodies))
                        self.assertEqual(mode, "fast")
                        overlap.wait()
                        return name, dict(message="single", proof=bodies[proof])

                    return SimpleNamespace(turn=respond)

                with db.lock(), patch.object(sup.agents, "_client", client):
                    db.start()
                    db.state("running")
                    sup.run()
                self.assertEqual(db.info()["state"], "completed", db.info()["detail"])
                self.assertEqual(project.check()["state"], "done")
                report = review(db)
                self.assertEqual(report["performance"]["calls_by_mode"], {mode: calls})
                self.assertEqual(report["peak_agents"], calls)
                self.assertEqual(report["counts"]["accepted"], 2)
                self.assertEqual(len(db.rows("SELECT * FROM events WHERE kind='verified'")), 1)
