"""Synthetic lifecycle transitions. No project, execution engine or transport."""
from contextlib import contextmanager
import sqlite3
from types import SimpleNamespace as Box
import unittest
from unittest.mock import Mock, patch
from tenon_runtime import runtime, session, scope, state


class Returns(unittest.TestCase):
    def setUp(self):
        c = self.c = sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory = sqlite3.Row
        c.executescript("""
            CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data);
            CREATE TABLE jobs(id INTEGER PRIMARY KEY,goal,agent,workspace,state,detail,result,updated);
            CREATE TABLE run(id,config);
            INSERT INTO run VALUES('R','{"management":"layered","revision":1}');
            INSERT INTO jobs VALUES(1,'a','prover:a','w','delivered','','{}','');
        """)
        self.cfg = dict(management="layered", revision=1, attempts=3)
        self.writes = 0

        @contextmanager
        def connect(*, write=False):
            if write:
                self.writes += 1
            with c:
                yield c

        db = self.db = Box(id="R", database=":memory:", connect=connect, assign=Mock(),
                          info=lambda: dict(config=self.cfg), frontier=Mock(), pending=lambda: [])
        for fn in ("rows", "event", "job", "_set_job"):
            setattr(db, fn, getattr(state.Journal, fn).__get__(db))
        self.project = Box(targets={"a": dict(workspace="w")})
        self.host = object.__new__(runtime.Supervisor)
        self.host.__dict__.update(
            project=self.project, config=self.cfg, db=db,
            control=Box(checkpoint=Mock(), poll=Mock(return_value="drain")),
            fixed=set(), given=set(), trial=None, strategy="hierarchical", failures={}, layered=True,
        )
        self.job = dict(id=1, goal="a", agent="prover:a", workspace="w", result=dict(proof="", outcome="premise"))

    def reject(self):
        self.host._reject(self.job, "tag", elapsed_ms=2)

    def events(self):
        return [row["kind"] for row in self.db.rows("SELECT kind FROM events ORDER BY id")]

    def test_drain_keeps_actionable_return_without_redispatch(self):
        self.reject()
        self.assertEqual(self.events(), ["rejected", "issue_opened"])
        self.assertEqual(self.writes, 1)
        self.assertEqual(scope.management_log(self.db)[1],
                         [dict(goal="a", source="a", detail="tag", category="premise")])
        self.db.assign.assert_not_called()

    def test_failure_on_open_rolls_back_rejection(self):
        self.host.control.poll.return_value = "run"
        self.c.execute("""CREATE TRIGGER broken BEFORE INSERT ON events WHEN NEW.kind='issue_opened'
                          BEGIN SELECT RAISE(ABORT, 'injected'); END""")
        with self.assertRaises(sqlite3.IntegrityError):
            self.reject()
        self.assertEqual(self.events(), [])
        self.assertEqual(self.db.rows("SELECT state FROM jobs")[0]["state"], "delivered")
        self.assertFalse(self.host.failures)
        self.db.assign.assert_not_called()

    def test_normal_return_once_and_no_synthetic_job(self):
        self.host.control.poll.return_value = "run"
        self.reject()
        self.assertEqual(self.events(), ["rejected", "issue_opened"])
        self.assertEqual(self.host.failures, {"a": 3})
        self.assertEqual(self.db.rows("SELECT count(*) AS n FROM jobs")[0]["n"], 1)

    def test_retry_and_drain(self):
        self.job["result"].update(proof="marker", outcome="failed")
        self.reject()
        self.db.assign.assert_not_called()
        self.assertEqual(self.events(), ["rejected"])
        self.host.control.poll.return_value = "run"
        self.host.failures.clear()
        self.c.execute("UPDATE jobs SET state='delivered'")
        self.reject()
        self.db.assign.assert_called_once_with([self.job])
        self.assertEqual(self.events(), ["rejected", "rejected"])

    def test_no_new_scope_for_frozen_interface(self):
        self.project.targets["a"]["refutes"] = "z"
        self.job["result"]["outcome"] = "interface"
        self.reject()
        self.assertEqual(self.events(), ["rejected"])

    def test_frozen_check_with_real_category(self):
        self.project.targets["a"]["refutes"] = "z"
        self.reject()
        self.assertEqual(self.events(), ["rejected", "issue_opened"])
        self.assertEqual(scope.management_log(self.db)[1][0]["source"], "a")

    def test_fixed_exclusion(self):
        self.host.fixed.add("a")
        self.reject()
        self.assertEqual(self.events(), ["rejected"])

    def test_solo_does_not_gain_manager(self):
        self.host.strategy = "solo"
        self.host.trial = "a"
        self.host.control.poll.return_value = "run"
        with self.assertRaises(runtime.Halt):
            self.reject()
        self.assertEqual(self.events(), ["rejected"])

    def block(self):
        s = object.__new__(session.Session)
        s.db = self.db
        s.actor = Box(name="manager:a-refutation")
        s.roles = Box(scopes=lambda actor: [("a-refutation","")])
        self.project.targets["a-refutation"] = dict(refutes="a")
        self.project.block = Mock(return_value={})
        self.project.load_plan = lambda: Box(items={"a":dict(blocked="x")})
        scope_info = dict(parents=["p","q"], issues=[dict(category="premise")])
        with patch.object(session, "manager_context", return_value=scope_info):
            s._execute(self.project, "task.block", "a-refutation", "w", None, dict(reason="m"))

    def test_failed_check_reports_original_to_both_parents(self):
        self.block()
        events = scope.management_log(self.db)[1]
        self.assertEqual([(i["goal"],i["source"],i["category"]) for i in events],
                         [("p","a","premise"), ("q","a","premise")])
        self.assertTrue(all("尚未证伪" in i["detail"] for i in events))
        self.assertEqual(self.events(), ["issue_opened","issue_opened"])

    def test_second_parent_write_failure_is_not_a_partial_report(self):
        self.c.execute("""CREATE TRIGGER broken BEFORE INSERT ON events
            WHEN NEW.kind='issue_opened' AND json_extract(NEW.data,'$.goal')='q'
            BEGIN SELECT RAISE(ABORT, 'injected'); END""")
        with self.assertRaises(sqlite3.IntegrityError):
            self.block()
        self.assertEqual(self.events(), [])
        self.project.block.assert_called_once()

    def test_category_dedup_never_confers_evidence(self):
        s = object.__new__(session.Session)
        s.db, s._revision = self.db, 1
        s.actor = Box(name="prover:a")
        plan = Box(premises=lambda task: ["p"], states={"p": "prove"})
        self.project.base = lambda key: "input"
        def propose(message):
            return s._execute(self.project, "task.propose", "a", "w", "w",
                              dict(category="premise",message=message),plan)
        self.assertTrue(propose("mark  x")["proposed"])
        self.assertTrue(propose("mark x")["duplicate"])
        plan.states["p"] = "done"
        self.assertTrue(propose("mark x")["proposed"])
        self.assertEqual(self.events(), ["proposal", "proposal"])
        self.assertEqual(scope.management_log(self.db)[1], [])


if __name__ == "__main__":
    unittest.main()
