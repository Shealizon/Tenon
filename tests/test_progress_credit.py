"""The stall clock must distinguish formal receipts from useful premise information."""

from types import SimpleNamespace
from unittest import TestCase

from tenon_runtime.stagnation import assess, progress_fields
from . import test_mode_policy as policy
from . import test_stagnation as clock


class ClockCreditTests(TestCase):
    def marker(self, text, key="leaf"):
        project = SimpleNamespace(goal="root", targets={key: dict(header=text)})
        return progress_fields(project, key)

    def test_explicit_constant_is_recognized_only_as_an_auxiliary_result(self):
        for decl in (
            "theorem M.p : True",
            "lemma p (n : Nat) : ((_root_.True))",
            "theorem p {n : Nat} : /- result -/ ( True )",
        ):
            with self.subTest(decl=decl):
                text = "import Init\n" + decl + " := by"
                self.assertEqual(self.marker(text), {"progress_exclusion": "constant_truth"})
                self.assertFalse(self.marker(text, "root"))

    def test_unrelated_truth_tokens_and_unknown_forms_keep_the_original_policy(self):
        for text in (
            "theorem p (h : True) : 0 = 0",
            "theorem p : True ∧ True",
            "theorem p : My.True",
            "def p : True",
            "theorem p : P True",
            "theorem p : True → False",
            "theorem p : True ↔ False",
            "theorem p",
        ):
            with self.subTest(text=text):
                self.assertEqual(self.marker(text + " := by"), {})

    def test_exclusions_cannot_suppress_a_later_result_or_the_mandate_boundary(self):
        for kind in ("accepted", "conditional", "condition_closed"):
            c = clock.ProgressClock()
            c.setUp()
            for i in range(3):
                c.trial(i, i * 1200)
            c.at(3601, kind, goal="leaf", progress_exclusion="constant_truth")
            self.assertTrue(clock.review(c.rows)["prolonged"])
            c.at(3602, kind, goal="leaf")
            self.assertFalse(clock.review(c.rows)["prolonged"])
            c.at(3603, "commission", progress_exclusion="constant_truth")
            self.assertEqual(clock.review(c.rows)["since_event"], c.rows[-1]["id"])


class ClockReceiptTests(TestCase):
    setUp = policy.SchedulingJournalTests.setUp
    reopen = policy.SchedulingJournalTests.reopen

    def test_recovered_lean_acceptance_preserves_verdict_without_resetting_clock(self):
        p = self.sup.project
        target = dict(
            workspace="main",
            file="Main/UnitTest.lean",
            decl="Main.unitTest",
            header="import Init\ntheorem Main.unitTest : True := by",
        )
        p.route(
            "child",
            "use premise",
            [dict(id="unitTest", kind="leaf", statement="fixture", target=target)],
            steps=[],
            reason="extend",
        )
        self.db.event("accepted", "system:runtime", goal="earlier")
        before = assess(self.db)["since_event"]
        (job,) = self.db.assign(
            [dict(agent="prover:unitTest", goal="unitTest", workspace="main", instruction="fixture")]
        )
        self.db.job(job, "applying")
        p.submit("unitTest", "exact True.intro")
        self.assertTrue(self.sup._recover_submission(self.db.pending()[0]))
        event = [e for e in self.db.events() if e["kind"] == "accepted"][-1]
        self.assertEqual(event["data"]["progress_exclusion"], "constant_truth")
        self.assertEqual(p.load_plan().states["unitTest"], "done")
        self.assertEqual(assess(self.db)["since_event"], before)
        self.assertEqual(assess(self.reopen().db)["since_event"], before)
