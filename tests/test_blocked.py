"""Historical waits need evidence in the current graph and in the journal."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

from tenon.plan import Plan
from tenon_runtime import references
from tenon_runtime.blocked import checkpoint_recovery, propagated_blocks, requested_replan
from tenon_runtime.runtime import Supervisor
from tenon_runtime.state import Journal


class HistoricalWaits(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Journal.new(Path(tmp.name).resolve())
        self.project = SimpleNamespace(goal="top", targets={})
        self.db.init(self.project, "", {})
        self.items = dict(
            top=dict(statement="top", via="use parent", children=["parent"]),
            parent=dict(statement="parent", via="use child", children=["child"]),
            child=dict(statement="child", via="use a", children=["a"]),
            a=dict(statement="a"),
        )

    def plan(self):
        return Plan(self.db.path / "plan.json", dict(root="top", goals=self.items))

    def check(self, **kwargs):
        return checkpoint_recovery(self.db, self.project, self.plan(), **kwargs)

    def block(self, key, why, *, source=None, agent=None, obstacle="engineering"):
        actor = agent or "manager:" + key
        self.items[key]["blocked"] = why
        self.db.event("progress_report", actor, goal=key, obstacle=obstacle, recommendation="wait")
        self.db.event(
            "tool_call",
            actor,
            actor_type="llm",
            role="manager",
            task=key,
            tool="task.block",
            reason=why,
            outcome="success",
        )
        if source:
            self.db.event(
                "issue_resolved",
                actor,
                goal=key,
                source=source,
                action="blocked",
                detail=self.items[source]["blocked"],
            )

    def conflict(self, key):
        self.db.event(
            "invalid_action",
            "manager:" + key,
            goal=key,
            action="route",
            reason="暂不能移除有在途任务的目标 a",
        )

    def test_duplicate_never_reopens_manual_or_fixed_blocks(self):
        self.block("child", "unsolved")
        self.items["a"]["blocked"] = "manual"
        found = dict(child="parent", a="parent")
        self.assertEqual(list(self.check(duplicates=found)), ["child"])
        self.assertFalse(self.check(duplicates=found, fixed={"child"}))

    def test_outer_route_only_after_release_and_preserves_held_proof(self):
        job, parked = self.db.assign(
            [dict(goal=k, agent="prover:" + k, instruction="try", workspace=k) for k in ("a", "parent")]
        )
        self.db.job(parked, "conditional", result={"proof": "old"})
        self.conflict("child")
        self.block("child", "wait for worker")
        self.conflict("parent")
        self.block("parent", "alternative", source="child")
        self.block("top", "propagated", source="parent")
        self.assertFalse(self.check())
        self.db.job(job, "superseded")
        with self.db.connect(write=True) as db:
            db.execute("UPDATE jobs SET updated='2099-01-01' WHERE goal='a'")
        result = self.check()
        self.assertEqual(list(result), ["parent", "top"])
        self.assertIn("交接", result["parent"])
        self.assertEqual(result["top"], "")
        self.assertEqual(self.db.conditions()[0]["result"], {"proof": "old"})
        self.assertIn("blocked", self.plan().items["parent"])
        resumed = self.plan().resume_many(result)
        self.assertFalse(checkpoint_recovery(self.db, self.project, resumed))
        self.db.event("branch_reopened", "system:scheduler", cause="checkpoint", goal="parent")
        self.assertFalse(checkpoint_recovery(self.db, self.project, resumed))
        self.block("parent", "other difficulty", obstacle="math")
        self.assertNotIn("parent", self.check())

    def test_no_propagation_on_manual_stale_fixed_or_unrelated_block(self):
        self.block("child", "missing")
        self.block("parent", "propagated", source="child")
        self.block("top", "manual", source="parent", agent="user")

        def upstream(**kwargs):
            return propagated_blocks(self.db, self.project, self.plan(), ["child"], **kwargs)

        self.assertEqual(upstream(), ["parent"])
        self.assertFalse(upstream(fixed={"parent"}))
        self.items["child"]["blocked"] = "different"
        self.assertFalse(upstream())
        self.items["child"]["blocked"] = "missing"
        self.items["parent"]["children"].append("b")
        self.items["b"] = dict(statement="b", blocked="independent")
        self.assertFalse(upstream())
        self.items["parent"]["children"].remove("b")
        self.items.pop("b")
        self.block("parent", "unrelated")
        self.assertFalse(upstream())

    def test_requires_new_text_for_all_cited_papers(self):
        with references._store(self.db.path) as conn:
            references._add(
                conn,
                self.db.home,
                dict(
                    name="main.tex",
                    content=r"""
\begin{thebibliography}{2}
\bibitem{XY1} Ann Author, "A first missing theorem," 2023.
\bibitem{XY2} Ann Author, "A second missing theorem," 2024.
\end{thebibliography}
""",
                ),
                "intake",
            )
        self.block("child", "需补充文献 XY1 与 XY2 全文。", obstacle="math")
        self.block("parent", "propagated", source="child")
        self.assertFalse(self.check())
        for order in ("first", "second"):
            with references._store(self.db.path) as conn:
                key = references._add(
                    conn,
                    self.db.home,
                    dict(name=order + ".tex", content=order + " proof"),
                    "pilot",
                    info=dict(title="A " + order + " missing theorem", authors=["Ann Author"]),
                )
                conn.execute("UPDATE docs SET created='2099-01-01' WHERE id=?", (key,))
            if order == "first":
                self.assertFalse(self.check())
        self.assertEqual(list(self.check()), ["child", "parent"])
        with references._store(self.db.path) as conn:
            conn.execute("UPDATE docs SET created='2000-01-01'")
        self.assertFalse(self.check())

    def test_structured_wait_and_refutation_are_not_legacy_cases(self):
        self.conflict("child")
        self.block("child", "conflict")
        self.block("parent", "propagated", source="child")
        self.db.event("reference_wait", "system:scheduler", goal="parent")
        self.assertFalse(propagated_blocks(self.db, self.project, self.plan(), ["child"]))
        self.project.targets = {"child-refutation": {"refutes": "child"}}
        self.assertFalse(self.check())

    def test_requested_replan_crosses_only_matching_dependency_waits(self):
        self.block("a", "not urgent")
        self.block("child", "from child", source="a")
        self.block("parent", "cannot read child")
        self.block("top", "propagated", source="parent")

        def select():
            return requested_replan(self.db, self.project, self.plan(), (), "a", 1000)

        def watch(**extra):
            data = dict(block=Supervisor._signature(self.items["parent"]), pending=["child"])
            self.db.event(
                "doctor_applied", "doctor:parent", goal="parent", decision="stop", watch={**data, **extra}
            )

        watch(queries=["missing source"])
        self.assertFalse(select())
        watch(block="other")
        self.assertFalse(select())
        watch()
        changes = select()
        self.assertEqual(set(changes), set(self.items))
        self.assertEqual([k for k in changes if changes[k]], ["a"])
        self.assertFalse(requested_replan(self.db, self.project, self.plan(), (), "a", 1))
        self.assertFalse(requested_replan(self.db, self.project, self.plan(), ("child",), "a", 1000))
        watch(queries=["a new source"])
        self.assertFalse(select())
        watch()
        self.block("parent", "manual", agent="user")
        self.assertFalse(select())
