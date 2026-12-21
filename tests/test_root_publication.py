"""Fixed roots, provisional composition and recovery on real local proof graphs."""

from pathlib import Path
import shutil
from tempfile import TemporaryDirectory
import unittest

from cases.prepare import nat_target, small_workspace, write_json
from tenon_runtime.proof import ProofProject
from tenon_runtime.proof_batch import SOLO_CLAIMS
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import layered_frontier
from tenon_runtime.state import Journal


def case(folder, size, external, book):
    """Join a seed and a local chain. Only the seed may cross a Lake boundary."""
    folder.mkdir()
    if external:
        small_workspace(folder / "seed", "Seed")
    small_workspace(folder / "main", "Demo", [("Seed", "../seed")] if external else [])
    goals, targets = {}, {}

    def add(key, proposition, *children):
        remote = external and key == "seed"
        module = ("Seed." if remote else "Demo.") + key
        imports = "\n".join("import " + targets[k]["decl"] for k in children)
        targets[key] = nat_target(
            "seed" if remote else "main", module, module, "n", proposition, imports or "import Init"
        )
        goals[key] = (
            dict(statement=proposition, children=list(children), via="use all inputs")
            if children
            else dict(statement=proposition, kind="leaf")
        )

    add("seed", "n = n")
    add("step0", "n ≤ n + 1")
    for i in range(1, size - 2):
        add(f"step{i}", f"n ≤ n + {i + 1}", f"step{i - 1}")
    add("finish", f"n = n ∧ n ≤ n + {size - 2}", "seed", f"step{size - 3}")
    if book:
        goals["book"] = dict(kind="group", statement="collection", children=["finish"], via="chapter")
    write_json(folder / "plan.json", dict(root="book" if book else "finish", validation="lean", goals=goals))
    write_json(folder / "case.json", dict(plan="plan.json", goal="finish", targets=targets))


class RootPublicationTests(unittest.TestCase):
    def start(self, strategy="auto", *, size=4, external=True, book=False, goal=None, fixed=True):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        db = Journal.new(Path(tmp.name).resolve())
        source = db.path / "input"
        case(source, size, external, book)
        project = ProofProject.prepare(source, db.project, goal=goal)
        db.init(
            project,
            source,
            dict(
                plan="plan.json",
                management="layered",
                context_scope="branch",
                strategy=strategy,
                mode="fast",
                max_agents=2,
                max_turns=10,
                attempts=2,
                timeout=5,
                lean_timeout=120,
                codex="disabled",
                fixed=list(project.targets) if fixed else [],
            ),
        )
        db.start()
        return self.reopen(db)

    @staticmethod
    def reopen(db):
        sup = Supervisor(Journal(db.path))
        sup._open()
        return sup

    @staticmethod
    def ready(sup):
        plan, report = sup._frontier()
        tasks = layered_frontier(
            sup.db,
            sup.project,
            report,
            sup.db.pending(),
            sup.db.conditions(),
            sup.fixed,
            plan=plan,
            slots=sup.policy.lookahead,
        )
        return {task["id"]: task for task in tasks}

    def test_nested_fixed_root_waits_but_children_still_batch(self):
        for strategy in ("auto", "grouped"):
            with self.subTest(strategy=strategy):
                sup = self.start(strategy, book=True)
                self.assertEqual(sup.project.load_plan().root, "book")
                self.assertEqual(sup.project.goal, "finish")
                self.assertCountEqual(sup.project.premises("finish"), ["seed", "step1"])
                ready = self.ready(sup)
                self.assertEqual(set(ready), {"seed", "step0", "step1"})
                self.assertEqual(ready["step1"]["premises"], ["step0"])
                self.assertTrue(sup._dispatch_known(list(ready.values())))
                jobs = sup.db.pending()
                self.assertCountEqual([j["goal"] for j in jobs], ["seed", "step0", "step1"])
                groups = sup._proof_groups(jobs, sup.project.load_plan())
                self.assertCountEqual([j["goal"] for j in groups["step1"]], ["step0", "step1"])

    def test_direct_orders_all_fixed_dependencies_and_open_roots_keep_their_manager(self):
        self.assertEqual(set(self.ready(self.start("direct"))), {"seed", "step0"})
        for strategy in ("auto", "grouped", "direct"):
            with self.subTest(strategy=strategy):
                ready = self.ready(self.start(strategy, fixed=False))
                self.assertEqual(set(ready), {"finish"})
                self.assertCountEqual(ready["finish"]["premises"], ["seed", "step1"])
        for strategy in ("solo", "hierarchical"):
            with self.subTest(strategy=strategy):
                self.assertIn("finish", self.ready(self.start(strategy)))

    def test_local_batch_threshold_counts_only_the_selected_subtree(self):
        for strategy in ("auto", "grouped"):
            with self.subTest(strategy=strategy):
                small = self.start(strategy, size=SOLO_CLAIMS, external=False)
                self.assertIn("finish", self.ready(small))
                large = self.start(strategy, size=SOLO_CLAIMS + 1, external=False)
                tasks = self.ready(large)
                self.assertNotIn("finish", tasks)
                self.assertIn(f"step{SOLO_CLAIMS - 2}", tasks)
                branch = self.start(strategy, size=SOLO_CLAIMS + 1, external=False, goal="step1")
                self.assertEqual(set(self.ready(branch)), {"step0", "step1"})

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_real_publication_wakes_root_only_after_last_import_across_restart(self):
        sup = self.start(size=3)
        self.assertEqual(set(self.ready(sup)), {"seed", "step0"})
        sup.project.submit("seed", "rfl")
        # The only remaining input is local. The published foreign import
        # still makes this a cross-workspace composition after recovery.
        sup = self.reopen(sup.db)
        self.assertEqual(sup.project.premises("finish"), ["step0"])
        self.assertEqual(set(self.ready(sup)), {"step0"})
        sup.project.submit("step0", "exact Nat.le_succ n")
        sup = self.reopen(sup.db)
        ready = self.ready(sup)
        self.assertEqual(set(ready), {"finish"})
        self.assertEqual(ready["finish"]["action"], "compose")
        self.assertFalse(ready["finish"].get("premises"))
        self.assertTrue(sup._dispatch_known(list(ready.values())))
        (job,) = sup.db.pending()
        self.assertEqual(job["goal"], "finish")
        sup.db.job(
            job,
            "delivered",
            result=dict(
                proof="exact ⟨Seed.seed n, Demo.step0 n⟩",
                message="candidate",
                base=sup.project.base("finish"),
                premises=[],
                parts=[],
            ),
        )
        self.assertTrue(sup._integrate_ready(sup.db.pending()))
        self.assertEqual(sup.project.check()["state"], "done")
        self.assertFalse(sup.db.pending() or sup.db.conditions())

    @unittest.skipUnless(shutil.which("lean") and shutil.which("lake"), "requires Lean")
    def test_active_legacy_root_is_preserved_on_reopen(self):
        sup = self.start(size=3)
        db = sup.db
        (job,) = db.assign(
            [dict(goal="finish", agent="prover:finish", workspace="main", instruction="compose")]
        )

        def check(state):
            (saved,) = db.pending() + db.conditions()
            self.assertEqual((saved["id"], saved["state"]), (job["id"], state))
            task = self.ready(self.reopen(db))["finish"]
            self.assertCountEqual(task["premises"], ["seed", "step0"])
            self.assertEqual(sup.project.check()["state"], "waiting")

        check("assigned")
        deps = sup.project.premises("finish")
        db.job(
            job,
            "delivered",
            result=dict(
                proof="exact ⟨Seed.seed n, Demo.step0 n⟩",
                message="candidate",
                base=sup.project.base("finish"),
                premises=deps,
                parts=[],
            ),
        )
        check("delivered")
        sup._conditional(db.pending()[0], deps)
        check("conditional")
        db.job(job, "applying")
        check("applying")
        db.job(job, "rejected")
        self.assertNotIn("finish", self.ready(self.reopen(db)))
