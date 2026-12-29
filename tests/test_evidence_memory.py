"""Marker-only plans in memory. No workspace, files, kernel or real proof."""
from contextlib import nullcontext
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace as Box
import unittest
import json
import sqlite3
from tenon_runtime import runtime, state
from unittest.mock import patch, Mock
from tenon.plan import Plan, WorkspaceEvidence
from tenon_runtime import proof, scope, graph
from tenon_runtime.proof import ProofError, ProofProject

A, N, P, H = "a", "a-refutation", "p", "h"


class Evidence(unittest.TestCase):
    def setUp(self):
        self.targets = {k: dict(workspace="w", file=f"Main/{k}.lean", decl=f"Main.{k}",
                                header=f"theorem Main.{k} : Marker := by") for k in (A,H,P)}
        self.targets[N] = dict(proof.negative_check(self.targets[A], []), refutes=A)
        self.nodes = {k:Box(id=k, kind="theorem", lean_file=t["file"], lean_decl_name=t["decl"],
                            literal_statement=k, depends_on=[], header_hash=k, source="m")
                      for k,t in self.targets.items()}
        self.states = {k:Box(status="fully_verified", review="已审", direct=[], external={}, mathlib=[])
                       for k in self.targets}
        self.ws = Box(nodes=self.nodes, states=self.states)
        self.ws.readiness = WorkspaceEvidence.readiness.__get__(self.ws)
        self.ws.closure = WorkspaceEvidence.closure.__get__(self.ws)
        self.goals = dict(r=dict(kind="group", statement="r", children=[A,N], via="v"))
        self.goals[A] = dict(statement=A, source="m", blocked="marker")
        self.goals[N] = dict(statement=N, source="m", proof="w#"+N)
        self.doc = self.targets[N]["header"].rstrip()+"\nmarker"
        self.project = Box(goal="r",targets=self.targets,reopened_scopes=set(),_workspace=lambda name: Path("/__absent__/w"))
        for method in ("refutations","_negative","scheduling_roots","_early"):
            setattr(self.project, method, getattr(ProofProject,method).__get__(self.project))
        self.project.root = Path("/__absent__")
        self.project.premises = lambda *a:[]
        def resolve(plan,ref):
            return self.ws, self.nodes[ref.split("#")[1]]
        def source(parent, name):
            if name=="w":
                return parent
            return Box(read_text=lambda **kw:self.doc)
        for item in (patch.object(Plan,"_resolve",resolve),patch.object(scope,"inside",source),
                     patch.object(proof,"inside",source),
                     patch.object(proof,"read",return_value=dict(targets=self.targets))):
            item.start()
            self.addCleanup(item.stop)

    def plan(self):
        return Plan("/__absent__/plan", dict(root="r",validation="lean",goals=deepcopy(self.goals)))

    def delivery(self, keys=(A,), *, changed=False, state="blocked"):
        plan=self.plan()
        terms = dict(root="r",document=None,validation="lean",
                     items=[dict(goal=k,statement=k,source="m") for k in keys]) if keys else None
        if changed:
            terms["items"][0]["statement"]="other"
        db=Box(id="R",project=Path("/__absent__"),rows=lambda *a:[],
               info=lambda:dict(goal="r",state=state,config=dict(plan="plan")))
        with (patch.object(scope,"mandate",return_value=terms),patch.object(scope,"document",return_value=None),
              patch.object(Plan,"load",return_value=plan),patch.object(scope,"read",return_value=dict(targets=self.targets))):
            return scope.delivery(db)

    def test_proof_requires_completion_for_acceptance(self):
        del self.goals[A]["blocked"]
        self.goals[A]["proof"]="w#a"
        del self.targets[N], self.goals[N]
        self.goals["r"]["children"]=[A]
        self.assertFalse(self.delivery()["accepted"])
        self.assertTrue(self.delivery(state="completed")["accepted"])

    def test_checked_negative_delivers_only_its_own_answer(self):
        data=self.delivery()
        self.assertEqual(self.project.refutations(self.plan()),{A:N})
        self.assertEqual(data["counts"],{"refuted":1})
        self.assertEqual(data["items"][0]["evidence"]["proof"],"w#"+N)
        self.assertTrue(data["all_answered"])
        self.assertFalse(data["accepted"] or data["all_proved"])

    def test_no_scope_does_not_double_count_synthetic_sibling(self):
        self.assertIn(N,scope.managed_scopes(self.plan(),"r"))
        self.assertEqual(self.delivery(None)["counts"],{"refuted":1})
        del self.goals[N]["proof"]
        self.assertEqual(self.delivery(None)["counts"],{"blocked":1})

    def test_no_name_based_suppression_and_explicit_inventory_unchanged(self):
        self.assertEqual(len(self.delivery([A,N])["items"]),2)
        self.targets[N].pop("refutes")
        self.assertEqual(len(self.delivery(None)["items"]),2)

    def test_child_refutation_only_replans_parent(self):
        self.goals[P]=dict(statement=P,source="m",children=[A,N],via="v")
        self.goals["r"]["children"]=[P]
        plan=self.plan()
        report=self.project._early(plan,plan.report())
        self.assertEqual([(t["id"],t["action"]) for t in report["ready"]],[(P,"replan")])
        self.assertEqual(self.delivery([P])["counts"],{"blocked":1})

    def test_unbound_and_not_ready_are_never_counterevidence(self):
        for status in ("not_verified","blocked","locally_proved"):
            self.states[N].status=status
            self.assertFalse(self.project.refutations(self.plan()))
            self.assertEqual(self.delivery()["counts"],{"blocked":1})
        del self.goals[N]["proof"]
        self.assertEqual(self.delivery()["counts"],{"blocked":1})

    def test_mixed_commission_keeps_each_outcome(self):
        self.goals[H]=dict(statement=H,source="m",proof="w#h")
        self.goals["r"]["children"].append(H)
        data=self.delivery([A,H])
        self.assertEqual(data["counts"],{"refuted":1,"proved":1})
        self.assertTrue(data["all_answered"])
        self.assertFalse(data["accepted"])
        self.states[H].status="pending"
        self.assertFalse(self.delivery([A,H])["all_answered"])

    def test_stale_mandate_or_changed_interface_is_not_a_verdict(self):
        self.assertEqual(self.delivery(changed=True)["counts"],{"blocked":1})
        self.targets[A]["header"]="theorem Main.a : Other := by"
        self.assertEqual(self.delivery()["counts"],{"blocked":1})

    def test_real_calls_required_for_checked_negative_with_helper(self):
        self.goals[H]=dict(statement=H,source="m",proof="w#h")
        self.goals[N].update(children=[H],via="x")
        target=dict(proof.negative_check(self.targets[A],[self.targets[H]]),refutes=A)
        self.targets[N]=target
        self.doc=target["header"].rstrip()+"\nmarker"
        self.nodes[N].depends_on=[H]
        for direct, expected in ((None,"verify"),([],"connect"),([H],"done")):
            self.states[N].direct=direct
            self.assertEqual(self.plan().states[N],expected)
            self.assertEqual(self.delivery()["all_answered"],expected=="done")
        self.assertEqual(self.delivery()["items"][0]["evidence"]["calls"],[H])
        self.states[H].status="pending"
        self.assertFalse(self.delivery()["all_answered"])

    def test_changed_source_header_is_not_current(self):
        self.doc="other"
        self.assertFalse(self.project.refutations(self.plan()))
        self.assertEqual(self.delivery()["counts"],{"blocked":1})

    def test_mismatched_node_file_or_declaration_fails_closed(self):
        for attr in ("lean_file","lean_decl_name"):
            with patch.object(self.nodes[N],attr,"mismatch"):
                self.assertFalse(self.project.refutations(self.plan()))
                self.assertEqual(self.delivery()["counts"],{"blocked":1})

    def test_graph_needs_current_evidence_not_binding(self):
        args=(A,self.goals,self.targets,"refuted",{},None)
        self.assertEqual(graph.verdict(*args),"pending")
        self.assertEqual(graph.verdict(*args,current={N}),"refuted")

    def test_existing_pair_and_negative_of_negative_cannot_open_another(self):
        p = self.project
        p._transaction=lambda *a:nullcontext()
        p._scope=lambda:dict(self.goals, a=dict(self.goals[A],state="blocked"))
        p._new_claim=ProofProject._new_claim.__get__(p)
        p._change=Mock()
        for key in (A,N,"missing"):
            with self.assertRaises(ProofError):
                ProofProject.refute(p,key,"m")
        p._change.assert_not_called()

    def test_open_requires_host_and_closed_premises(self):
        p=self.project
        p._transaction=lambda *a:nullcontext()
        p._new_claim=ProofProject._new_claim.__get__(p)
        p._change=Mock()
        del self.targets[N]
        for other,claim in (({},{}),({"r":dict(children=[A])},dict(children=[H]))):
            view = dict(other, a=dict(claim, state="compose"))
            p.load_plan = lambda: Box(view=lambda root: dict(goals=view), items=view,
                                      states={A: "compose", H: "waiting"}, premises=lambda _: [H])
            with self.assertRaises(ProofError):
                ProofProject.refute(p,A,"m")
        p._change.assert_not_called()

    def test_event_is_idempotent_and_never_drives_evidence(self):
        c=sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory=sqlite3.Row
        c.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data)")
        db=Box(database=":memory:",connect=lambda **kw:c,frontier=lambda report:("economy",1,1))
        for name in ("rows","event"):
            setattr(db,name,getattr(state.Journal,name).__get__(db))
        def frontier():
            plan=self.plan()
            return plan,self.project._early(plan,plan.report())
        self.project.frontier=frontier
        host=object.__new__(runtime.Supervisor)
        host.__dict__.update(db=db,project=self.project,agents=Box(limit=1),policy=Box(mode="economy",slots=1),
                             direct=False,_postponed=set(),_limits_changed=Mock(),strategy="auto",fixed=set())
        for _ in range(2):
            self.assertEqual(host._frontier()[1]["refuted"],{A:N})
        self.states[N].status="pending"
        self.assertNotIn("refuted",host._frontier()[1])
        self.assertFalse(self.delivery()["all_answered"])
        history=db.rows("SELECT * FROM events WHERE kind='refuted'")
        self.assertEqual(len(history),1)
        self.assertEqual(json.loads(history[0]["data"])["goal"],A)

    def test_indirect_actual_calls_count_only_with_valid_helper(self):
        self.goals[H]=dict(statement=H,source="m",proof="w#h")
        self.goals[N].update(children=[H],via="v")
        self.targets[N]=dict(proof.negative_check(self.targets[A],[self.targets[H]]),refutes=A)
        self.doc=self.targets[N]["header"].rstrip()+"\nmarker"
        self.states[N].direct=[P]
        self.states[P].direct=[H]
        item=self.delivery()["items"][0]
        self.assertEqual(item["status"],"refuted")
        self.assertEqual(item["evidence"]["calls"],[P])
        self.assertEqual({d["node"] for d in item["evidence"]["dependencies"]},{P,H})
        self.states[P].status="pending"
        self.assertFalse(self.delivery()["all_answered"])

    def test_external_caller_needs_exact_signature(self):
        self.goals[P]=dict(statement=P,source="m",children=[H],via="v",proof="w#p")
        self.goals[H]=dict(statement=H,source="m",proof="other#h")
        self.goals["r"]["children"].append(P)
        for signature,expected in ((None,"verify"),({}, "connect"),({"Main.h":"old"},"connect"),
                                   ({"Main.h":"h"},"done")):
            self.states[P].external=signature
            self.assertEqual(self.plan().states[P],expected)

    def test_open_child_behind_group_is_not_direct_replan(self):
        self.goals[P]=dict(statement=P,source="m",children=["g"],via="v")
        self.goals["g"]=dict(statement="g",kind="group",children=[A,N],via="v")
        self.goals["r"]["children"]=[P]
        plan=self.plan()
        report=self.project._early(plan,plan.report())
        self.assertFalse(report["ready"])
        self.assertEqual(report["refuted"],{A:N})
        self.assertEqual(self.delivery([P])["counts"],{"blocked":1})

    def test_open_freezes_original_and_generates_only_sibling(self):
        p=self.project
        del self.targets[N]
        p._transaction=lambda *a:nullcontext()
        view={"r":dict(children=[A],via="v"),A:dict(statement=A,state="prove")}
        p._scope=lambda:view
        p._new_claim=ProofProject._new_claim.__get__(p)
        p._change=Mock()
        p.plan=None
        p.load_plan = lambda: Box(view=lambda root: dict(goals=view), items=view)
        p._route_imports=p._validate=p._save=Mock()
        p.next=lambda:{}
        with patch.object(Plan,"load",return_value=self.plan()):
            ProofProject.refute(p,A,"m")
        self.assertEqual([c.args[1:3] for c in p._change.call_args_list],[("r","extend"),(A,"block")])
        self.assertEqual(p.targets[N],dict(proof.negative_check(p.targets[A],[]),refutes=A))
        self.assertNotIn("proof",p.targets[N])


if __name__=="__main__":
    unittest.main()
