"""Revision acceptance through the real Lean verifier. No model or network."""

from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import DEFAULT, patch

from tenon_runtime import commission, revisions, scope
from tenon_runtime.graph import graph
from tenon_runtime.monitor_data import claim_index, snapshot
from tenon_runtime.proof import ProofProject, ProofError
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal, RunError


@unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
class RevisionLeanTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()
        executable = patch("tenon_runtime.startup.codex_path", return_value="disabled")
        executable.start()
        self.addCleanup(executable.stop)
        run = commission.create(self.home, dict(problem="Original", system_env="basic"))
        self.db = Journal.select(self.home, run["id"])
        self.p = ProofProject.open(self.db.project)

    def assign(self, items):
        mandate = scope.assign(
            self.db,
            self.p,
            "owner",
            items=[dict(goal=k, statement=v, start=0, end=0) for k, v in items.items()],
            assumptions="given",
            instruction="prove",
        )
        scope.materialize(self.db, self.p, mandate)

    def prove(self, key, signature, proof, imports="import Init"):
        self.p.declare(
            key,
            dict(
                workspace="main",
                file=f"Main/{key}.lean",
                decl=f"Main.{key}",
                header=f"{imports}\ntheorem Main.{key} {signature} := by",
            ),
        )
        self.p.submit(key, proof)
        self.db.frontier(self.p.next())

    def verify(self, expected="completed"):
        # Skip only the optional narrative. Both candidate and final verification run.
        with (
            self.db.lock(),
            patch.object(Supervisor, "_deliver"),
            patch("tenon_runtime.runtime.Agents.turn", side_effect=AssertionError("unexpected model call")),
        ):
            self.db.start()
            Supervisor(self.db).run()
        info = self.db.info()
        self.assertEqual(info["state"], expected, info["detail"])
        receipt = scope.delivery(self.db)
        self.assertEqual(receipt["accepted"], expected == "completed")
        self.assertEqual((self.db.path / "delivery.json").exists(), expected == "completed")
        return receipt

    def revise(self, reuse, *, single=False, keep=()):
        revisions.dispatch(
            self.home,
            dict(
                action="revise",
                run=self.db.id,
                version=1,
                state="completed",
                problem="New goal",
                keep=list(keep),
                reuse=reuse,
                single=single,
            ),
        )
        self.p = ProofProject.open(self.db.project)

    def add_zero(self):
        self.assign(dict(nat_add_zero="For every n : Nat, n + 0 = n"))
        self.prove("nat_add_zero", "(n : Nat) : n + 0 = n", "exact Nat.add_zero n")
        self.verify()

    def extend(self, mode, name):
        self.add_zero()
        self.revise(dict(nat_add_zero=mode))
        self.assign(dict(add_m="For n m : Nat, (n + 0) + m = n + m"))
        self.prove(
            "add_m",
            "(n m : Nat) : (n + 0) + m = n + m",
            f"exact congrArg (fun i => i + m) ({name} n)",
            "import Main.nat_add_zero",
        )

    def test_recheck_keeps_only_last_committed_calls(self):
        self.extend("required", "Main.nat_add_zero")
        # The helper submits directly, without the normal runtime actor. First
        # obtain a committed verifier receipt, then simulate the next recheck.
        self.verify()
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET state='running'")
        graph_before = snapshot(self.home, self.db.id)["proof_dependencies"]
        state = self.p.root / "main/.tenon"
        with self.assertRaisesRegex(RuntimeError, "undo"):
            with self.p._transaction("main"):
                for path in ("operations.jsonl", "verifications.jsonl"):
                    with (state / path).open("ab") as stream:
                        stream.write(b'{"unfinished":')
                self.assertEqual(snapshot(self.home, self.db.id)["proof_dependencies"], graph_before)
                from tenon_runtime import graph as display

                # A poll may start just before the transaction marker appears.
                with patch.object(
                    display, "_before_verify", wraps=display._before_verify, side_effect=[{}, DEFAULT]
                ):
                    self.assertEqual(snapshot(self.home, self.db.id)["proof_dependencies"], graph_before)
                raise RuntimeError("undo")
        self.assertEqual(snapshot(self.home, self.db.id)["proof_dependencies"], graph_before)
        lean = self.p.root / "main/Main/add_m.lean"
        with self.p._transaction("main", lean):
            self.assertNotIn("proof_dependencies", snapshot(self.home, self.db.id))
        self.assertEqual(snapshot(self.home, self.db.id)["proof_dependencies"], graph_before)

    def test_required_project_theorem_cannot_be_replaced_by_library_theorem(self):
        self.extend("required", "Nat.add_zero")
        result = self.verify("paused")
        self.assertEqual(result["counts"], {"proved": 1})
        self.assertEqual(result["reuse"][0]["usage"], "unused")
        self.assertIn("Main.nat_add_zero", result["reuse_error"])
        self.assertIn(result["reuse_error"], self.db.info()["detail"])
        self.assertNotIn("verified", [e["kind"] for e in self.db.events()])

    def test_reuse_review_preserves_verified_proof_but_requires_fresh_acceptance(self):
        self.extend("direct", "Nat.add_zero")
        self.verify("paused")
        base = dict(run=self.db.id)
        info = revisions.dispatch(self.home, base)
        confirm = dict(
            base,
            action="revise",
            **{k: info[k] for k in ("problem", "version", "state", "updated", "review_reuse")},
        )
        self.assertEqual(info["review_reuse"][0]["mode"], "direct")
        for changed in (
            dict(updated="stale"),
            dict(problem="changed"),
            dict(review_reuse=[]),
            dict(reuse={"nat_add_zero": "prefer"}),
        ):
            with self.assertRaises(RunError):
                revisions.dispatch(self.home, confirm | changed)
        self.assertTrue(scope.delivery(self.db)["reuse_error"])
        revisions.dispatch(self.home, confirm)
        self.assertFalse(scope.delivery(self.db)["accepted"])
        self.assertEqual(self.db.info()["config"]["revision"], 3)
        accepted = self.verify()
        self.assertEqual(accepted["reuse"][0]["usage"], "unused")
        self.assertEqual(accepted["reuse"][0]["mode"], "prefer")

    def test_history_cannot_prove_a_changed_statement_by_binding(self):
        self.add_zero()
        self.revise({})
        self.assign(dict(stronger="For all n m : Nat, n + m = n"))
        self.assertFalse(scope.delivery(self.db)["all_proved"])
        with self.assertRaisesRegex(ProofError, "不一致"):
            self.p.bind("stronger", "main#nat_add_zero")
        result = scope.delivery(self.db)
        self.assertFalse(result["all_proved"])
        self.assertFalse(result["items"][0]["evidence"])

    def test_split_at_zero_reverses_equality_and_checks_the_changed_domain_separately(self):
        self.assign(dict(nat_zero="Every natural n satisfies n + 0 = n", keep_me="True"))
        self.prove("nat_zero", "(n : Nat) : n + 0 = n", "exact Nat.add_zero n")
        self.prove("keep_me", ": True", "trivial")
        self.verify()
        self.revise({"nat_zero": "direct"}, keep=["keep_me"])
        self.assign(
            dict(
                successors="For all natural k, k+1 = (k+1)+0",
                boundary="For zero, (0 : Nat) = 0 + 0",
                integers="For every integer z, z + 0 = z",
            )
        )
        self.assertEqual(scope.delivery(self.db)["counts"], {"proved": 1, "pending": 3})
        with self.assertRaisesRegex(ProofError, "不一致"):
            self.p.bind("integers", "main#nat_zero")
        self.prove(
            "successors",
            "(k : Nat) : k+1 = (k+1)+0",
            "exact (Main.nat_zero (k+1)).symm",
            "import Main.nat_zero",
        )
        self.prove("boundary", ": (0 : Nat) = 0 + 0", "exact (Main.nat_zero 0).symm", "import Main.nat_zero")
        self.prove("integers", "(z : Int) : z + 0 = z", "exact Int.add_zero z")
        receipt = self.verify()
        self.assertEqual(
            [i["goal"] for i in receipt["items"]], ["keep_me", "successors", "boundary", "integers"]
        )
        self.assertEqual(
            [i["evidence"]["calls"] for i in receipt["items"]], [[], ["nat_zero"], ["nat_zero"], []]
        )
        view = snapshot(self.home, self.db.id)
        self.assertEqual(list(view["proof_dependencies"]["nodes"]), ["nat_zero"])
        self.assertEqual(
            view["proof_dependencies"]["edges"], {"successors": ["nat_zero"], "boundary": ["nat_zero"]}
        )
        # Editing one statement invalidates its receipt, not the other goals.
        import json

        plan = json.loads(self.p.plan.read_bytes())
        plan["goals"]["integers"]["statement"] = "For every integer z, z + 1 = z"
        self.p.plan.write_text(json.dumps(plan), encoding="utf-8")
        stale = scope.delivery(self.db)
        self.assertFalse(stale["accepted"])
        self.assertEqual(
            [item["goal"] for item in stale["items"] if item["status"] == "proved"],
            ["keep_me", "successors", "boundary"],
        )

    def test_early_verified_source_can_be_selected_two_revisions_later(self):
        import json

        from tenon_runtime.state import encode

        self.add_zero()
        self.revise({})
        self.assign(dict(different="A different theorem"))
        archive = self.db.path / "revisions/v1/history.json"
        self.assertEqual(json.loads(archive.read_bytes())["nodes"][0]["decl"], "Main.nat_add_zero")
        config = self.db.info()["config"]
        config["management"] = "layered"
        config["prior_proofs"].update({f"main#other{i}": f"Main.other{i}" for i in range(75)})
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(config),))
        info = revisions.dispatch(self.home, dict(run=self.db.id, action="info"))
        prior = next(i for i in info["candidates"] if i["goal"] == "nat_add_zero")
        self.assertEqual(prior["version"], 1)
        revisions.dispatch(
            self.home,
            dict(
                run=self.db.id,
                action="revise",
                state="paused",
                version=2,
                problem="Use [[claim:nat_add_zero]]",
                reuse={"nat_add_zero": "direct"},
            ),
        )
        self.p = ProofProject.open(self.db.project)
        with self.assertRaisesRegex(RunError, "历史依据"):
            self.assign(dict(nat_add_zero="New statement"))
        self.assign(dict(add_m="For all n m : Nat, (n + 0) + m = n + m"))
        ctx = scope.manager_context(self.db, self.p, "add_m", reusable=True)
        self.assertEqual(ctx["prior_proofs"]["main#nat_add_zero"], "Main.nat_add_zero")
        self.assertEqual(scope.mandate(self.db)["revision_contract"]["sources"][0]["version"], 1)

    def test_keep_verified_pending_and_refuted_goals_across_revision(self):
        from tenon_runtime.recovery import inspect_run

        self.assign(dict(good="True", bad="False", pending="Unproved", stuck="Blocked"))
        self.prove("good", ": True", "trivial")
        self.p.block("stuck", "Missing assumption")
        self.p.declare(
            "bad",
            dict(
                workspace="main",
                file="Main/bad.lean",
                decl="Main.bad",
                header="import Init\ntheorem Main.bad : False := by",
            ),
        )
        self.p.refute("bad", "False is false")
        self.p.submit("bad-refutation", "exact id")
        self.db.frontier(self.p.next())
        self.assertEqual(scope.delivery(self.db)["counts"], dict(proved=1, refuted=1, pending=1, blocked=1))
        revisions.dispatch(
            self.home,
            dict(
                run=self.db.id,
                action="revise",
                state="paused",
                version=1,
                problem="New",
                keep=["good", "bad", "pending", "stuck"],
            ),
        )
        self.assertTrue(inspect_run(self.db)["ok"])
        self.p = ProofProject.open(self.db.project)
        self.assign(dict(added="New statement"))
        result = scope.delivery(self.db)
        self.assertEqual(result["counts"], dict(proved=1, refuted=1, pending=2, blocked=1))
        self.assertFalse(result["accepted"])
        self.assertTrue(inspect_run(self.db)["ok"])

    def test_required_project_theorem_is_traced_and_stale_dependency_blocks(self):
        self.extend("required", "Main.nat_add_zero")
        result = self.verify()
        self.assertEqual(result["reuse"][0]["usage"], "direct")
        from tenon_runtime.monitor_report import verified_sources
        import json

        view = snapshot(self.home, self.db.id, interactive=True)
        self.assertFalse(view.get("integrity"))
        self.assertEqual(view["delivery"]["reuse"], result["reuse"])
        self.assertNotIn("nat_add_zero", view["goals"])
        self.assertEqual(view["goals"]["add_m"]["children"], [])
        prior = view["proof_dependencies"]["nodes"]["nat_add_zero"]
        self.assertEqual((prior["version"], prior["display_id"]), (1, "T02"))
        self.assertIn("theorem Main.nat_add_zero", prior["header"])
        self.assertNotIn("exact", prior["header"])
        self.assertEqual(graph(view, node="T02", dependents=True, depth=1)["nodes"][0]["id"], "add_m")
        self.assertEqual(graph(view, node="T01", dependencies=True)["nodes"][-1]["id"], "nat_add_zero")
        self.assertEqual(view["goals"]["add_m"]["children"], [])
        catalog = claim_index(self.home, self.db.id)
        self.assertEqual(catalog["proof_dependencies"]["nodes"]["nat_add_zero"]["display_id"], "T02")
        self.assertNotIn("header", catalog["proof_dependencies"]["nodes"]["nat_add_zero"])
        # An optional archive supplies only the display title. A missing
        # kernel call or a source from another run must remove the edge itself.
        archive = self.db.path / "revisions/v1/history.json"
        saved = archive.read_bytes()
        archive.unlink()
        detached = snapshot(self.home, self.db.id)["proof_dependencies"]["nodes"]["nat_add_zero"]
        self.assertEqual(detached["display_id"], prior["display_id"])
        self.assertEqual(detached["version"], 1)
        archive.write_bytes(saved)
        log = self.db.project / "main/.tenon/verifications.jsonl"
        original_log = log.read_bytes()
        lines = original_log.splitlines()
        for key, field, invalid in (
            ("nat_add_zero", "call_id", "missing"),
            ("nat_add_zero", "run_id", "another-run"),
            ("nat_add_zero", "has_sorry", True),
            ("add_m", "direct_refs", []),
        ):
            with self.subTest(goal=key, field=field):
                latest = next(r for r in map(json.loads, reversed(lines)) if r["node_id"] == key)
                latest[field] = invalid
                log.write_bytes(original_log + json.dumps(latest).encode() + b"\n")
                self.assertNotIn("proof_dependencies", snapshot(self.home, self.db.id))
        log.write_bytes(original_log)
        self.assertIn("proof_dependencies", snapshot(self.home, self.db.id))
        self.assertTrue(verified_sources(self.home, self.db.id)[1])
        # Source snapshots stay byte-identical when only the plan's rules change.
        # The UI and project exporter must invalidate that receipt as well.
        from tenon_runtime.monitor_report import export

        path = self.p.plan
        previous = path.read_bytes()
        for field in ("validation", "statement", "source"):
            with self.subTest(field=field):
                plan = json.loads(previous)
                if field == "validation":
                    plan[field] = "reviewed"
                else:
                    plan["goals"]["add_m"][field] = "Different"
                path.write_text(json.dumps(plan), encoding="utf-8")
                self.assertFalse(scope.delivery(self.db)["accepted"])
                self.assertEqual(snapshot(self.home, self.db.id, interactive=True)["integrity"], "changed")
                self.assertFalse(verified_sources(self.home, self.db.id)[1])
                with self.assertRaisesRegex(RunError, "仅可导出报告"):
                    export(self.home, self.db.id, "bundle")
        path.write_bytes(previous)
        self.assertTrue(verified_sources(self.home, self.db.id)[1])
        file = self.db.path / "delivery.json"
        original = file.read_bytes()
        report = json.loads(original)
        report["reuse"][0]["usage"] = "unused"
        file.write_text(json.dumps(report), encoding="utf-8")
        self.assertFalse(verified_sources(self.home, self.db.id)[1])
        file.write_bytes(original)
        (self.db.project / "main/Main/nat_add_zero.lean").unlink()
        self.assertNotIn("proof_dependencies", snapshot(self.home, self.db.id))
        self.assertFalse(scope.delivery(self.db)["accepted"])
        self.assertFalse(verified_sources(self.home, self.db.id)[1])

    def test_preference_allows_fallback_but_records_it_as_unused(self):
        self.extend("prefer", "Nat.add_zero")
        self.assertEqual(self.verify()["reuse"][0]["usage"], "unused")
        self.assertNotIn("proof_dependencies", snapshot(self.home, self.db.id))

    def test_exclusion_rejects_actual_call_despite_lean_success(self):
        self.extend("exclude", "Main.nat_add_zero")
        result = self.verify("paused")
        self.assertEqual(result["reuse"][0]["usage"], "direct")
        self.assertIn("Main.nat_add_zero", result["reuse_error"])

    def test_transitive_call_does_not_satisfy_direct_requirement(self):
        self.assign(dict(nat_add_zero="n + 0 = n", alias_zero="n = n + 0"))
        self.prove("nat_add_zero", "(n : Nat) : n + 0 = n", "exact Nat.add_zero n")
        self.prove(
            "alias_zero",
            "(n : Nat) : n = n + 0",
            "exact (Main.nat_add_zero n).symm",
            "import Main.nat_add_zero",
        )
        self.verify()
        self.revise(dict(nat_add_zero="direct"))
        self.assign(dict(add_m="For n m : Nat, n + m = (n + 0) + m"))
        self.prove(
            "add_m",
            "(n m : Nat) : n + m = (n + 0) + m",
            "exact congrArg (fun i => i + m) (Main.alias_zero n)",
            "import Main.alias_zero",
        )
        self.assertEqual(self.verify("paused")["reuse"][0]["usage"], "indirect")
        view = snapshot(self.home, self.db.id)
        self.assertEqual(
            view["proof_dependencies"]["edges"], {"add_m": ["alias_zero"], "alias_zero": ["nat_add_zero"]}
        )
        self.assertEqual(len(graph(view, node="nat_add_zero", dependents=True, depth=1)["nodes"]), 2)
        self.assertEqual(len(graph(view, node="nat_add_zero", dependents=True, depth=2)["nodes"]), 3)
        self.assertEqual(view["state"], "paused")

    def test_combined_statement_preserves_separate_hypotheses_and_all_three_calls(self):
        old = {
            "zero_case": ("n = 0", "n + 1 = 1", "subst n\nrfl"),
            "positive_case": ("0 < n", "1 ≤ n", "exact h"),
            "two_case": ("n = 2", "n * 2 = 4", "subst n\nrfl"),
        }
        claims = {k: f"(∀ n : Nat, {h} → {c})" for k, (h, c, _) in old.items()}
        self.assign(claims)
        for k, (h, c, proof) in old.items():
            self.prove(k, f"(n : Nat) (h : {h}) : {c}", proof)
        self.verify()
        reuse = dict.fromkeys(old, "direct")
        with self.assertRaises(RunError):
            self.revise(reuse, single=True, keep=["zero_case"])
        self.revise(reuse, single=True)
        with self.assertRaises(RunError):
            self.assign({"new_" + k: v for k, v in claims.items()})
        self.assertIsNone(scope.mandate(self.db))
        total = " ∧ ".join(claims.values())
        self.assign(dict(combined=total))
        self.prove(
            "combined",
            ": " + total,
            "exact ⟨Main.zero_case, Main.positive_case, Main.two_case⟩",
            "\n".join("import Main." + k for k in old),
        )
        result = self.verify()
        self.assertEqual([e["goal"] for e in result["items"]], ["combined"])
        self.assertIn(total, result["items"][0]["header"])
        self.assertEqual({r["goal"]: r["usage"] for r in result["reuse"]}, reuse)
        view = snapshot(self.home, self.db.id)
        self.assertEqual(set(view["proof_dependencies"]["edges"]["combined"]), set(old))
        self.assertEqual(view["delivery"]["counts"], {"proved": 1})

    def test_stale_source_or_toolchain_is_not_eligible_for_reuse(self):
        self.add_zero()
        root = self.db.project / "main"
        for file, bad in (
            (root / "Main/nat_add_zero.lean", "theorem Main.nat_add_zero : False := by\n  skip\n"),
            (root / "Main/nat_add_zero.lean", None),
            (root / "lean-toolchain", "leanprover/lean4:v4.0.0\n"),
        ):
            with self.subTest(file=file.name, remove=bad is None):
                original = file.read_bytes()
                try:
                    if bad is None:
                        file.unlink()
                    else:
                        file.write_text(bad, encoding="utf-8")
                    self.assertFalse(scope.delivery(self.db)["accepted"])
                    with self.assertRaises(RunError):
                        self.revise(dict(nat_add_zero="direct"))
                    self.assertFalse((self.db.path / "revisions/v1").exists())
                finally:
                    file.write_bytes(original)
                self.assertTrue(scope.delivery(self.db)["accepted"])
