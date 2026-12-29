"""Synthetic scheduling only. No journal, worker dispatch or acceptance."""
from contextlib import nullcontext
from types import SimpleNamespace as NS
import unittest
from unittest.mock import Mock

from tenon_runtime.runtime import Supervisor
from tenon_runtime.parallel import next_limit


class ReadyLayer(unittest.TestCase):
    def setUp(self):
        self.keys = keys = [f"k{i}" for i in range(14)]
        self.jobs = [dict(id=i, state="delivered", agent="prover:"+k, workspace="w",
                          goal=k, result=dict(base=k, proof="rfl")) for i,k in enumerate(keys)]
        self.report = dict(validation="lean", ready=[dict(id=k, action="prove") for k in keys])
        self.plan = NS(validation="lean", states=dict.fromkeys(keys, "prove"),
                       parents={k: ["end"] for k in keys}, premises=lambda k: [])
        targets = {k:dict(decl="N."+k,file="N/"+k+".lean", workspace="w",
                          header="theorem N."+k+" : True := by") for k in keys}
        self.capacity = {"pressure":False}
        self.s = s = Supervisor.__new__(Supervisor)
        s._check_wait, s._limits, s.failures = {}, {}, {}
        s.queue = NS(lean_snapshot=lambda: self.capacity)
        s.project = NS(targets=targets,batch_bases=lambda keys:{k:k for k in keys})
        s.db = NS(conditions=lambda:[],connect=nullcontext)
        s._refresh_conditions = lambda *args:False
        s._verify_batch = Mock(return_value=True)

    def take(self, n=14, limit=None):
        self.s._verify_batch.reset_mock()
        ok = self.s._publish_ready(self.jobs[:n], self.plan, self.report, limit=limit)
        if not ok:
            self.s._verify_batch.assert_not_called()
            return []
        self.s._verify_batch.assert_called_once()
        batch, reason = self.s._verify_batch.call_args.args
        self.assertEqual(reason, "ready")
        self.assertEqual(batch[0], self.jobs[0])
        return [j["goal"] for j in batch]

    def test_width_never_delays_a_narrow_layer(self):
        for n,expected in [(1,0),(2,2),(4,4),(7,4),(8,8),(14,8)]:
            self.assertEqual(self.take(n), self.keys[:expected])
        self.assertEqual(len(self.take(limit=3)),3)
        self.plan.premises = lambda k:self.keys[:self.keys.index(k)]
        self.assertFalse(self.take())

    def test_pressure_errors_and_shared_inputs(self):
        for state,limit in [({"waiting":["other"]},4),({"verifying":True},4),({"pressure":True},2)]:
            self.capacity = dict({"pressure":False}, **state)
            self.assertEqual(len(self.take()),limit)
        self.capacity = {"pressure":False}
        self.s.failures["k7"] = 1
        self.assertEqual(len(self.take()),4)
        self.s.failures.clear()
        self.plan.parents["k7"].append("second")
        self.assertEqual(len(self.take()),4)
        self.s._limits["w"] = next_limit(4, 8, failed=True)
        self.assertEqual(len(self.take()),4)
        self.s._limits["w"] = next_limit(4, 4, failed=True)
        self.assertEqual(len(self.take()),2)
        self.s._limits["w"] = 1
        self.assertEqual(len(self.take()),0)

    def test_conflict_stale_or_unreviewed_candidate(self):
        self.jobs[7]["result"]["base"] = "changed"
        self.assertEqual(self.take(), self.keys[:4])
        self.jobs[7]["result"]["base"] = "k7"
        self.s.project.targets["k6"]["file"] = "N/k0.lean"
        self.assertEqual(self.take(), self.keys[:4])
        self.jobs[0]["result"]["base"] = "changed"
        self.assertFalse(self.take())
        self.report["validation"] = "reviewed"
        self.assertFalse(self.take())

    def test_only_diagnosed_input_is_retried(self):
        s = self.s
        s._unchanged = lambda *a:True
        s._frontier = lambda:(self.plan,self.report)
        s._submit = Mock()
        s._isolate_ready(self.jobs[:8], ValueError(
            "warning: N/k0.lean: imports Mathlib\nerror: N/k6.lean:3:8: unknown identifier"))
        s._submit.assert_called_once_with(self.jobs[6], self.report, isolated=True)
        s._unchanged = lambda *a:False
        s._isolate_ready(self.jobs[:8], ValueError("error: N/k0.lean:1:1: changed"))
        s._submit.assert_called_once()
