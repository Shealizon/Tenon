"""No client or project. Script the read/wait boundary of the scoped plan loop."""
from contextlib import nullcontext
from copy import deepcopy
import sqlite3
from types import SimpleNamespace as Box
import unittest
from unittest.mock import Mock, patch
from tenon_runtime import runtime as rt, scope, state
from tenon_runtime.codex import _matches


class End(Exception):
    pass


class Wait(unittest.TestCase):
    def setUp(self):
        c = self.c = sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory = sqlite3.Row
        c.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data)")
        self.db = Box(database=":memory:", home=None, connect=lambda **kw:c,
                      decisions=lambda:[], reply=Mock(), pending=lambda:[])
        for name in ("event","rows"):
            setattr(self.db,name,getattr(state.Journal,name).__get__(self.db))
        self.issue = dict(goal="p", source="a", detail="tag")
        self.read = dict(kind="task.context", task="a", view="interfaces", since="v")

    def drive(self, actions, *, change=None, compact=False, incoming=None, terminal=False):
        host = object.__new__(rt.Supervisor)
        task = dict(id="p", action="revise", statement="m")
        report = dict(goal="r", state="waiting", ready=[task], blocked=[])
        active = scope.management_log(self.db)[1]
        ctx = dict(task=task, manager=dict(goal="p",level=1,issues=active))
        self.seen = []
        self.requests = []

        def turn(name, role, request, **kw):
            i = len(self.seen)
            self.requests.append(request)
            def enabled(r):
                opts = r[1]["properties"]["action"]
                return (_matches(self.read,opts),_matches(dict(kind="blocked"),opts))
            self.seen.append(enabled(request))
            self.assertEqual(enabled(kw["refresh"]()), self.seen[-1])
            if i==0 and incoming:
                incoming()
            if i==len(actions):
                raise End
            return dict(message="m",action=actions[i])

        def reply(kind, **args):
            i = len(self.seen)
            if kind=="proof.read":
                return dict(revision=1)
            self.assertEqual(kind,"task.context")
            return dict(delta=True,version="q" if change=="version" and i>1 else "v",
                        interfaces={},removed=[],truncated=(change=="short"))

        cat = [rt.TOOLS[k].public() for k in ("task.context","proof.read","task.block")]
        s = Box(actor=Box(name="manager:p"),db=self.db,call=lambda *a,**kw:deepcopy(ctx),
                tools=lambda:cat,_model_call=reply)
        mock = Mock(return_value=[])
        host.__dict__.update(
            db=self.db, config=dict(attempts=3), _brief_cursor=0, scope=None,
            agents=Box(manager="manager",contact="owner",turn=turn,manuscript=Mock(return_value=None)),
            queue=Box(read=nullcontext,commit=nullcontext),paper=None,project=Box(
                targets={}, show=lambda:dict(goals={"p":{}})),
            control=Box(checkpoint=Mock()),_recent=mock,delegated=False,layered=True,
            _issue_context=lambda *a:{},_feedback=Mock(),_superseded=Mock(return_value=False))
        if terminal:
            host._act=Mock(return_value=None)
        with (patch.object(rt, "latest",return_value={}),patch.object(rt.role_models,"selected",return_value="s"),
              patch.object(rt.flash,"selected",return_value=compact),patch.object(rt.connections,"is_api",return_value=compact)):
            try:
                host._plan(s,report,[task],0)
            except End:
                self.assertFalse(terminal or "blocked" in [a["kind"] for a in actions])
            else:
                self.assertTrue(terminal or actions[-1]["kind"]=="blocked")

    def read_limit(self,compact):
        self.drive([self.read]*3,compact=compact)
        self.assertEqual(self.seen,[(True,True)]*3+[(False,True)])
        self.assertIn("连续三次", self.requests[-1][0])
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='planning_read_repeat'")),1)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind IN ('issue_opened','issue_handled')"))

    def test_full_and_refreshed(self):
        self.read_limit(False)

    def test_compact_and_refreshed(self):
        self.read_limit(True)

    def test_changed_version_is_not_a_repeat(self):
        self.drive([self.read]*3,change="version")
        self.assertEqual(self.seen,[(True,True)]*4)

    def test_truncated_is_not_a_repeat(self):
        self.drive([self.read]*3,change="short")
        self.assertEqual(self.seen,[(True,True)]*4)

    def test_other_target_breaks_repeat(self):
        self.drive([self.read]*2+[dict(self.read,task="b")])
        self.assertEqual(self.seen,[(True,True)]*4)

    def test_other_tool_restores_context(self):
        other = dict(kind="proof.read", task="a",workspace="w")
        self.drive([self.read]*3+[other])
        self.assertEqual(self.seen,[(True,True)]*3+[(False,True),(True,True)])
        self.assertTrue(_matches(other,self.requests[-2][1]["properties"]["action"]))

    def test_unmodified_wait_consumed_once(self):
        self.db.event("issue_opened", **self.issue)
        self.drive([dict(kind="blocked")])
        self.assertFalse(scope.management_log(self.db)[1])
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='issue_handled'")),1)

    def test_same_text_new_receipt_survives_old_wait(self):
        self.db.event("issue_opened", **self.issue)
        self.db.event("issue_opened", **dict(self.issue,source="b"))
        self.drive([dict(kind="blocked")], incoming=lambda:self.db.event("issue_opened", **self.issue))
        self.assertEqual(scope.management_log(self.db)[1],[self.issue])
        self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='issue_handled'")),1)

    def test_changed_issue_survives_prior_manager_action(self):
        self.db.event("issue_opened", **self.issue)
        other = dict(self.issue,detail="new")
        self.drive([dict(kind="marker")], incoming=lambda:self.db.event("issue_opened",**other),terminal=True)
        self.assertEqual(scope.management_log(self.db)[1],[other])

    def test_resolved_not_acknowledged_again(self):
        self.db.event("issue_opened", **self.issue)
        self.drive([dict(kind="blocked")], incoming=lambda:self.db.event("issue_resolved",**self.issue))
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='issue_handled'"))

    def test_unrelated_receipt_does_not_discard_wait(self):
        self.db.event("issue_opened", **self.issue)
        other = dict(self.issue,goal="q")
        self.drive([dict(kind="blocked")],incoming=lambda:self.db.event("issue_opened",**other))
        self.assertEqual(scope.management_log(self.db)[1],[other])


if __name__ == "__main__":
    unittest.main()
