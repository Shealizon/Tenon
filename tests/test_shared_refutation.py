"""A pending negation belongs to the shared claim, not to the first caller."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime.proof import ProofError, ProofProject, RouteBusy
from tenon_runtime.protocol import new_input
from tenon_runtime.scope import _counterevidence, management_log
from tenon_runtime.session import Session
from tenon_runtime.state import Journal


def target(name, ty):
    return dict(
        workspace="main",
        file=f"Main/{name}.lean",
        decl=f"Main.{name}",
        header=f"import Init\ntheorem Main.{name} : {ty} := by",
    )


class SharedRefutationTests(unittest.TestCase):
    check = "bad-refutation"

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = db = Journal.new(Path(tmp.name).resolve())
        source = new_input(db.path / "input", "both", None, None, "leanprover/lean4:v4.35.0", inventory=True)
        data = json.loads(source.read_text())
        data["goals"]["problem"].update(children=["branch", "right"], via="both")
        data["goals"].update(
            branch=dict(statement="branch", children=["left"], via="use left"),
            left=dict(statement="first caller", children=["bad"], via="old"),
            right=dict(statement="second caller", children=["bad"], via="other"),
            bad=dict(statement="bad lemma", kind="leaf"),
        )
        source.write_text(json.dumps(data))
        self.p = p = ProofProject.prepare(source, db.project, timeout=60)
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
        p.declare("bad", target("bad", "False"))
        p.refute("bad", "check")
        self.assertEqual(p.load_plan().parents[self.check], ["left"])

    def test_transfer_precedes_job_protection_and_only_last_caller_can_orphan(self):
        p = self.p
        edit = p.route("branch", "replace", [], steps=[], protected=[self.check], reason="new")
        self.assertNotIn(self.check, edit["detached"])
        self.assertEqual(p.load_plan().parents[self.check], ["right"])
        self.assertEqual([t["id"] for t in p.next(early=True)["ready"]].count(self.check), 1)
        self.assertFalse(p.refutations() or p.premises("right"))
        with self.assertRaises(RouteBusy):
            p.route("right", "release", [], steps=[], protected=[self.check], reason="new")
        self.assertEqual(p.load_plan().parents[self.check], ["right"])
        edit = p.route("right", "release", [], steps=[], reason="new")
        self.assertEqual(set(edit["detached"]), {"bad", self.check})
        self.assertFalse(p.reconnect_refutations())

    def test_temporarily_blocked_host_does_not_hide_an_open_callers_check(self):
        p = self.p
        p.block("left", "waiting")
        self.assertIn(self.check, p.scheduling_roots(p.load_plan()))
        self.assertEqual([t["id"] for t in p.next(early=True)["ready"]].count(self.check), 1)
        p.block("right", "also waiting")
        self.assertNotIn(self.check, p.scheduling_roots(p.load_plan()))
        self.assertFalse(p.next(early=True)["ready"])

    def test_recover_legacy_orphan_exactly_once(self):
        p = self.p
        p.load_plan().change("branch", "route", dict(via="old", reason="old", children=[], steps=[])).save()
        p = ProofProject.open(p.root)
        self.assertIn(self.check, p.load_plan().detached)
        self.assertEqual(p.reconnect_refutations(), {self.check: "right"})
        self.assertFalse(p.reconnect_refutations())
        self.assertEqual(p.load_plan().parents[self.check], ["right"])
        self.assertFalse(p.refutations())
        with self.assertRaises(ProofError):
            p.resume("bad")

    def test_failed_check_notifies_each_consumer_of_original_once(self):
        with Session._internal(self.db, self.p, "manager:" + self.check) as manager:
            manager.call("task.block", task=self.check, reason="inconclusive")
        _, issues = management_log(self.db)
        self.assertCountEqual([(i["goal"], i["source"]) for i in issues], [("left", "bad"), ("right", "bad")])
        self.assertTrue(all("尚未证伪" in i["detail"] for i in issues))
        self.assertFalse(self.p.refutations())

    def test_split_negation_keeps_type_and_requires_real_evidence(self):
        p = self.p
        frozen = p.targets[self.check].copy()
        with self.assertRaises(ProofError):
            p.route(self.check, "tamper", [], target=target("bad_refutation", "True"), steps=[])
        p.route(
            self.check,
            "prove via helper",
            [
                dict(
                    id="helper",
                    statement="a helper",
                    kind="leaf",
                    target=target("auxiliary", "False → False"),
                )
            ],
            steps=[],
        )
        self.assertEqual(p.targets[self.check]["header"], "import Main.auxiliary\n" + frozen["header"])
        self.assertFalse(p.refutations() or p.premises(self.check))
        p.submit("helper", "exact id")
        self.assertFalse(p.refutations())
        p.submit(self.check, "exact Main.auxiliary")
        self.assertEqual(p.refutations(), {"bad": self.check})
        plan = p.load_plan()
        self.assertTrue(_counterevidence(plan, "bad", p.targets))
        with patch.dict(p.targets[self.check], header=frozen["header"]):
            self.assertFalse(p.refutations() or _counterevidence(plan, "bad", p.targets))
        p.accept(partial=True)
        p.replan("left", "remove false premise", [])
        p.replan("right", "remove false premise", [])
        self.assertTrue(p.refutations())
