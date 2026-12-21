"""Real Lean, isolated journal, only the model transport is simulated."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from tenon_runtime.codex import _matches
from tenon_runtime.lean import LeanTools, LeanError
from tenon_runtime.proof import ProofProject
from tenon_runtime.proof_batch import partition, strategy_for
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Halt, Supervisor
from tenon_runtime.state import Journal, RunError, encode

if __package__:
    from . import test_runtime_conditional as conditional
else:
    import test_runtime_conditional as conditional


def submit(**proofs):
    return dict(kind="proof.batch", mode="submit", edits=[dict(goal=k, proof=p) for k, p in proofs.items()])


def check(**proofs):
    return dict(submit(**proofs), mode="check")


class BatchTests(unittest.TestCase):
    def setUp(self):
        conditional.ConditionalRuntimeTests.setUp(self)
        self.config(
            strategy="solo",
            management="layered",
            context_scope="branch",
            model="gpt-6.3-astra",
            fixed=list(self.project.targets),
            prover_effort="ultra",
        )
        self.calls = []

    def config(self, **fields):
        with self.db.connect(write=True) as conn:
            config = json.loads(conn.execute("SELECT config FROM run").fetchone()[0])
            conn.execute("UPDATE run SET config=?", (encode(dict(config, **fields)),))

    def drive(self, actions, state="completed"):
        db = self.db
        replies = iter(actions)

        def client(name, slot, proof, model):
            def reply(prompt, schema, *, thread_id, **options):
                self.assertTrue(proof)
                db.thread(name, name, proof=proof)
                self.calls.append(
                    (name, thread_id, options.get("effort"), json.loads(prompt.splitlines()[-1]))
                )
                item = next(replies)
                if callable(item):
                    item = item()
                result = dict(message="test", action=item)
                self.assertTrue(_matches(result, schema), str(result)[:200])
                return name, result

            return SimpleNamespace(turn=reply)

        with db.lock():
            db.start()
            sup = Supervisor(db)
            with patch.object(sup.agents, "_client", client):
                sup.run()
        info = db.info()
        self.assertEqual(info["state"], state, str(info)[-1500:])

    def test_joint_acceptance(self):
        self.drive([submit(problem="exact Main.seed", child="rfl")])
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(self.calls[0][2], "ultra")
        self.assertEqual(set(self.calls[0][-1]["claims"]), {"problem", "child"})
        events = [e["kind"] for e in self.db.events()]
        self.assertEqual(events.count("accepted"), 2)
        self.assertNotIn("conditional", events)
        self.assertIn("verified", events)
        self.assertEqual(events.count("checkpoint_verified"), 1)

    def test_last_stale_member_aborts_the_whole_submission(self):
        deliver = self.db.deliver_batch

        def changed(jobs, results, detail):
            key = jobs[-1]["goal"]
            for field, other in (("revision", 99), ("proof", "by trivial"), ("base", "old")):
                changed = dict(results[key], **{field: other})
                with self.assertRaises(RunError):
                    deliver(jobs, {**results, key: changed}, detail)
                self.assertEqual([j["state"] for j in self.db.pending()], ["assigned", "assigned"])
                self.assertFalse(any(e["kind"] == "delivered" for e in self.db.events()))
            return deliver(jobs, results, detail)

        with patch.object(self.db, "deliver_batch", changed):
            self.drive([submit(problem="exact Main.seed", child="rfl")])
        self.assertEqual(len(self.calls), 1)

    def test_unproductive_reads_trigger_automatic_split(self):
        self.config(strategy="auto", max_turns=24)
        release = Supervisor.release_batch

        def stop(host, *args, **kwargs):
            release(host, *args, **kwargs)
            raise Halt("paused", "inspect handoff")

        with patch.object(Supervisor, "release_batch", stop):
            self.drive([dict(kind="proof.read", goal="child")] * 12, state="paused")
        handoff = [e["data"] for e in self.db.events(limit=500) if e["kind"] == "proof_handoff"]
        self.assertEqual(
            [(d["previous"], d["to"], d["reason"]) for d in handoff], [("solo", "grouped", "stalled")]
        )
        self.assertFalse(handoff[0]["preserved"])
        self.assertFalse(self.db.conditions())

    def test_one_bad_body_rolls_back_then_retries_same_thread(self):
        def retry():
            self.assertFalse((self.db.project / "main/Main/Seed.lean").exists())
            self.assertFalse(self.db.conditions())
            self.assertEqual(len(self.db.pending()), 2)
            self.assertIn("feedback", self.calls[-1][-1])
            return submit(problem="exact Main.seed")

        self.drive([submit(problem="rfl", child="rfl"), retry])
        self.assertEqual(self.calls[1][1], self.calls[0][0])
        self.assertEqual(
            [e["data"]["outcome"] for e in self.db.events() if e["kind"] == "checkpoint_verified"],
            ["failed", "success"],
        )

    def test_interrupted_joint_build_resumes_without_model_or_conditional_verdict(self):
        with patch.object(ProofProject, "staged_conditions", side_effect=Halt("paused", "before publish")):
            self.drive([submit(problem="exact Main.seed", child="rfl")], state="paused")
        self.assertEqual([j["state"] for j in self.db.pending()], ["applying", "applying"])
        self.drive([])
        self.assertEqual(len(self.calls), 1)
        self.assertFalse(self.db.conditions())
        self.assertEqual(
            [e["kind"] for e in self.db.events() if e["kind"] in ("conditional", "superseded", "accepted")],
            ["accepted", "accepted"],
        )

    def test_interrupted_joint_ack_recovers_already_published_members(self):
        original = self.db.job

        def interrupt(job, state, *args, **kw):
            if state == "accepted" and job["goal"] == "problem":
                raise Halt("paused", "after publish")
            return original(job, state, *args, **kw)

        with patch.object(self.db, "job", interrupt):
            self.drive([submit(problem="exact Main.seed", child="rfl")], state="paused")
        with patch.object(ProofProject, "staged_conditions", side_effect=AssertionError("second build")):
            self.drive([])
        self.assertEqual(len(self.calls), 1)
        self.assertFalse(self.db.pending())
        self.assertEqual(len([e for e in self.db.events() if e["kind"] == "accepted"]), 2)

    def test_incremental_anonymous_preview_and_bulk_types(self):
        def first():
            result = self.calls[-1][-1]["result"]["result"]
            self.assertFalse(result["ok"])
            self.assertIn("Nat.add_zero", result["results"][0]["type"])
            self.assertIn("error", result["results"][1])
            self.assertIn("Nat.succ", result["results"][2]["type"])
            return check(problem="exact false")

        def partial():
            delta = self.calls[-1][-1]["result"]["result"]
            self.assertEqual(delta["missing"], ["child"])
            self.assertEqual(delta["errors"]["problem"][0]["line"], 1)
            return check(child="rfl")

        def retry():
            delta = self.calls[-1][-1]["result"]["result"]
            self.assertEqual(delta["unchanged"], ["problem"])
            self.assertFalse(delta["errors"] or delta["missing"])
            self.assertFalse(list((self.db.project / "main/Main").glob("*.lean")))
            self.assertFalse(self.db.conditions())
            return check(problem="exact Main.seed")

        self.drive(
            [dict(kind="lean.types", names=["Nat.add_zero", "NoSuchName", "Nat.succ"]), first, partial, retry]
        )
        checks = [e["data"] for e in self.db.events() if e["kind"] == "batch_checked"]
        self.assertEqual([c["ok"] for c in checks], [False, False, True])
        self.assertTrue(checks[-1]["reused"])
        self.assertEqual([c["failed"] for c in checks], [["problem"], ["problem"], []])
        self.assertFalse((self.db.project / "main/TenonBatch.lean").exists())

    def test_type_queries_only_accept_names(self):
        for names in (["Nat", "Nat\n#eval 2"], [], ["Nat"] * 25, ["Nat", 1], ["Nat #print x"]):
            with self.assertRaises(LeanError):
                LeanTools().types(self.db.project / "main", names)

    def test_wrong_target_and_placeholders_cannot_write(self):
        def valid():
            self.assertFalse(self.db.rows("SELECT name FROM sqlite_master WHERE name='drafts'"))
            return submit(child="rfl", problem="exact Main.seed")

        self.drive([submit(child="rfl", unknown="rfl"), submit(child="sorry"), valid])


class GroupTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = db = Journal.new(Path(tmp.name).resolve())
        source = new_input(db.path / "input", "parent", None, None, "leanprover/lean4:v4.35.0")
        self.project = p = ProofProject.prepare(source, db.project)
        p.split("problem", "both", [dict(id="left", statement="left"), dict(id="side", statement="side")])
        p.split("left", "leaf", [dict(id="leaf", statement="leaf")])
        self.edges = dict(leaf=[], side=[], left=["leaf"], problem=["left", "side"])
        for key, children in self.edges.items():
            imports = "".join("import Main." + k.title() + "\n" for k in children) or "import Init\n"
            p.declare(
                key,
                dict(
                    workspace="main",
                    file=f"Main/{key.title()}.lean",
                    decl="Main." + key,
                    header=imports + f"theorem Main.{key} : (0 : Nat) = 0 := by",
                ),
            )
        db.init(
            p,
            source,
            dict(
                max_agents=4,
                max_turns=15,
                attempts=2,
                codex="disabled",
                strategy="grouped",
                timeout=10,
                lean_timeout=60,
                plan="plan.json",
                management="layered",
                context_scope="branch",
                fixed=list(self.edges),
            ),
        )

    def test_partition_never_duplicates_shared_children_or_crosses_workspaces(self):
        edges = dict(leaf=[], left=["leaf"], side=["leaf"], problem=["left", "side"])
        plan = SimpleNamespace(
            premises=edges.__getitem__, order=list(edges), items={key: {} for key in edges}
        )
        jobs = [dict(goal=k, workspace="main", instruction="") for k in reversed(edges)]
        groups = partition(jobs, plan, self.project.targets, limit=2)
        self.assertCountEqual([j["goal"] for g in groups for j in g], list(edges))
        self.assertEqual([len(g) for g in groups], [2, 2])
        self.assertEqual(partition(jobs, plan, self.project.targets, chars=1), [])
        jobs[-1]["workspace"] = "other"
        for g in partition(jobs, plan, self.project.targets):
            self.assertEqual(len({j["workspace"] for j in g}), 1)

    def test_cross_group_conditional_and_real_promotion(self):
        db = self.db
        parked = Event()
        original = db.job

        def observe(job, state, *args, **kwargs):
            original(job, state, *args, **kwargs)
            if state == "conditional" and job["goal"] == "problem":
                parked.set()

        def turn(name, slot, proof, model):
            def reply(prompt, schema, **options):
                db.thread(name, name, proof=proof)
                keys = set(json.loads(prompt.splitlines()[-1])["claims"])
                if keys == {"leaf", "left"}:
                    self.assertTrue(parked.wait(30))
                    action = submit(leaf="rfl", left="exact Main.leaf")
                else:
                    self.assertEqual(keys, {"problem", "side"})
                    action = submit(side="rfl", problem="exact Eq.trans Main.left Main.side")
                return name, dict(action=action, message="test")

            return SimpleNamespace(turn=reply)

        with (
            db.lock(),
            patch("tenon_runtime.runtime.partition", side_effect=lambda *args: partition(*args, limit=2)),
        ):
            db.start()
            supervisor = Supervisor(db)
            with patch.object(supervisor.agents, "_client", turn), patch.object(db, "job", observe):
                supervisor.run()
        self.assertEqual(db.info()["state"], "completed", db.info()["detail"])
        events = db.events()
        self.assertEqual(sum(e["kind"] == "proof_batch" for e in events), 2)
        self.assertCountEqual([e["data"]["goal"] for e in events if e["kind"] == "accepted"], self.edges)
        self.assertTrue(parked.is_set())
        self.assertFalse(db.conditions())

    def test_auto_paused_handoff_keeps_drafts_and_only_replans_the_stuck_claim(self):
        db = self.db
        with db.connect(write=True) as conn:
            config = json.loads(conn.execute("SELECT config FROM run").fetchone()[0])
            conn.execute("UPDATE run SET config=?", (encode(dict(config, strategy="auto")),))
        managers, singletons, groups = [], [], []

        def client(name, slot, proof, model):
            def reply(prompt, schema, *, thread_id, **kwargs):
                db.thread(name, thread_id or name, proof=proof)
                body = json.loads(prompt.splitlines()[-1])
                if not proof:
                    managers.append(name)
                    result = dict(
                        action=dict(kind="dispatch", jobs=[dict(goal="left", instruction="review")])
                    )
                elif "proof" in schema["properties"]:
                    singletons.append(proof)
                    self.assertEqual(proof, "left")
                    self.assertIn("exact false", prompt)
                    result = dict(proof="exact Main.leaf")
                elif "claims" in body and len(body["claims"]) == 4:
                    groups.append(set(body["claims"]))
                    result = dict(action=dict(kind="task.handoff"))
                elif proof == "left":
                    if "claims" in body:
                        groups.append(set(body["claims"]))
                    result = dict(action=check(leaf="rfl", left="exact false"))
                else:
                    self.assertEqual(proof, "problem")
                    groups.append(set(body["claims"]))
                    result = dict(action=submit(side="rfl", problem="exact Eq.trans Main.left Main.side"))
                result.update(message="test")
                self.assertTrue(_matches(result, schema), str(result))
                return name, result

            return SimpleNamespace(turn=reply)

        for expected in ("paused", "completed"):
            with db.lock():
                db.start()
                sup = Supervisor(db)
                release = sup.release_batch

                def handoff(*args, **kwargs):
                    release(*args, **kwargs)
                    if expected == "paused":
                        db.control("pause")

                with patch.object(sup.agents, "_client", client), patch.object(sup, "release_batch", handoff):
                    sup.run()
            self.assertEqual(db.info()["state"], expected, db.info()["detail"])
        events = db.events(limit=1000)
        transitions = [e["data"] for e in events if e["kind"] == "proof_handoff"]
        self.assertEqual(
            [(e["previous"], e["to"]) for e in transitions],
            [("solo", "grouped"), ("grouped", "hierarchical")],
        )
        self.assertEqual(transitions[-1]["preserved"], ["leaf"])
        self.assertEqual(transitions[-1]["reason"], "diagnostics")
        self.assertEqual(singletons, ["left"])
        self.assertEqual(len(managers), 1)
        self.assertCountEqual(groups, [set(self.edges), {"problem", "side"}, {"leaf", "left"}])
        self.assertCountEqual([e["data"]["goal"] for e in events if e["kind"] == "accepted"], self.edges)
        self.assertTrue(any(e["kind"] == "verified" for e in events))
        self.assertEqual(self.project.check()["state"], "done")

    def test_auto_skips_large_or_undeclared_solo_scopes(self):
        from tenon.plan import Plan

        p = Plan.load(self.project.plan)
        jobs = [dict(goal=k, instruction="", workspace="main") for k in self.edges]
        self.assertEqual(strategy_for(jobs, p, self.project.targets, set(self.edges)), "solo")
        for fixed in (set(), set(self.edges) | set(range(100))):
            self.assertEqual(strategy_for(jobs, p, self.project.targets, fixed), "grouped")
        jobs[-1]["instruction"] = "x" * 40000
        self.assertEqual(strategy_for(jobs, p, self.project.targets, set(self.edges)), "grouped")
