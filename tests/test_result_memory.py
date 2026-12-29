"""In-memory tail of the supervisor. No process, files, checkpoint, model, verification or actual submission."""
import ast
from copy import deepcopy
import inspect
import json
from pathlib import Path
import sqlite3
import textwrap
from types import SimpleNamespace as Box
import unittest
from unittest.mock import patch
from tenon_runtime import runtime as rt, proof, state, scope, monitor_data as md, monitor_report as mr


def finalizer(host):
    if hasattr(host,"_finish_state"):
        return host._finish_state
    # Use only the old final export and db.state statements. Do not call Supervisor.run.
    module = ast.parse(textwrap.dedent(inspect.getsource(rt.Supervisor.run)))
    fn = module.body[0]
    fn.body = fn.body[-2:]
    assert ast.unparse(fn.body[0].test)=="state == 'completed'"
    assert ast.unparse(fn.body[1])=="self.db.state(state, detail)"
    fn.args.args.extend([ast.arg(arg="state"),ast.arg(arg="detail")])
    env=dict(vars(rt))
    exec(compile(ast.fix_missing_locations(module),"<synthetic-export-tail>","exec"),env)
    return env["run"].__get__(host)


class Results(unittest.TestCase):
    def setUp(self):
        c=self.c=sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory=sqlite3.Row
        c.executescript("""
            CREATE TABLE run(id,state,detail,pid,updated,progress);
            INSERT INTO run VALUES('R','running','',0,'','{"marker":1}');
            CREATE TABLE agents(status,task);
            CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data);
        """)
        self.db=Box(id="R",database=":memory:",path=Path("/__absent__"),connect=lambda **kw:c)
        for name in ("rows","event","state"):
            setattr(self.db,name,getattr(state.Journal,name).__get__(self.db))
        self.host=object.__new__(rt.Supervisor)
        self.host.db=self.db
        self.file={}
        self.sequence=[]
        self.value=self.make()
        self.error=False
        for item in (patch.object(rt,"delivery",side_effect=lambda db:deepcopy(self.value)),
                     patch.object(proof,"write",side_effect=self.write),
                     patch.object(md,"_file",side_effect=lambda *a: deepcopy(self.file))):
            item.start()
            self.addCleanup(item.stop)

        self.finish=finalizer(self.host)

    def row(self):
        row=self.db.rows("SELECT * FROM run")[0]
        row["progress"]=json.loads(row["progress"])
        return row

    def make(self,kind="refuted",epoch=None):
        items=[dict(goal="a",status=kind,statement="a",reason="m",evidence={})]
        data=dict(id="R",state="blocked",items=items,all_proved=kind=="proved",accepted=False,
                  counts={kind:1},all_answered=kind in ("proved","refuted"),
                  fingerprint=scope.delivery_fingerprint(items,[]))
        if epoch:
            data.update(delivery_epoch=epoch)
        return data

    def write(self,path,data):
        self.assertEqual(path.name,"delivery.json")
        self.sequence.append(self.row()["state"])
        if self.error:
            raise OSError("marker")
        self.file=json.loads(data)

    def stop(self,reviewed=True):
        self.host._partial_reviewed=reviewed
        self.finish("blocked","x")

    def read(self):
        return md._delivery(None,self.row())

    def test_reviewed_negative_is_staged_before_pause_not_accepted(self):
        self.stop()
        self.assertEqual(self.sequence,["running"])
        self.assertEqual(self.row()["state"], "paused")
        self.assertTrue(self.read()["all_answered"])
        self.assertFalse(self.read()["accepted"])
        self.assertEqual(self.row()["progress"]["marker"],1)
        self.assertTrue(mr._same_delivery_stop(self.row(),self.file))
        history=self.db.rows("SELECT kind,data FROM events ORDER BY id")
        self.assertEqual([r["kind"] for r in history],["delivery_boundary","state"])
        stamp=json.loads(history[0]["data"])
        self.assertEqual(stamp["fingerprint"],self.file["fingerprint"])
        self.assertTrue(stamp["staged"])

    def test_repeated_stop_cannot_reuse_prior_even_with_same_fingerprint(self):
        self.stop()
        old=self.file
        self.db.state("running")
        self.stop()
        self.assertTrue(self.read())
        self.file=old
        self.assertIsNone(self.read())

    def test_failed_export_cannot_show_previous_unmarked_receipt(self):
        self.file=self.make()
        self.error=True
        self.stop()
        self.assertIsNone(self.read())
        self.assertEqual(self.sequence,["running"])
        data=json.loads(self.db.rows("SELECT data FROM events WHERE kind='delivery_boundary'")[0]["data"])
        self.assertEqual(data["deferred"],"OSError")
        self.assertFalse(data["staged"])
        self.assertEqual(data["fingerprint"],self.value["fingerprint"])

    def test_unreviewed_stop_does_not_stage_or_show_old(self):
        self.file=self.make()
        self.stop(False)
        self.assertFalse(self.sequence)
        self.assertIsNone(self.read())

    def test_partial_without_all_answers_is_not_staged(self):
        self.value=self.make("pending")
        self.stop()
        self.assertFalse(self.sequence)
        self.assertIsNone(self.read())

    def test_legacy_stop_unchanged(self):
        self.db.state("blocked")
        self.file=self.make()
        self.assertTrue(self.read()["all_answered"])

    def test_rollback_when_final_state_fails(self):
        self.c.execute("""CREATE TRIGGER fail BEFORE INSERT ON events WHEN NEW.kind='state'
                       BEGIN SELECT RAISE(ABORT,'injected'); END""")
        with self.assertRaises(sqlite3.IntegrityError):
            self.stop()
        self.assertEqual(self.row()["progress"],dict(marker=1))
        self.assertEqual(self.row()["state"],"running")
        self.assertIsNone(self.read())
        self.assertFalse(self.db.rows("SELECT * FROM events"))

    def test_changed_inventory_does_not_match(self):
        self.db.state("blocked")
        self.file=self.make()
        self.file["items"][0]["statement"]="other"
        self.assertIsNone(self.read())

    def test_positive_path_still_requires_all_proved(self):
        self.value=self.make("proved")
        self.finish("completed","ok")
        self.assertTrue(self.read()["accepted"])
        self.assertEqual(self.sequence,["running"])
        self.assertFalse(self.db.rows("SELECT * FROM events WHERE kind='delivery_boundary'"))

    def test_positive_without_complete_evidence_not_staged(self):
        self.finish("completed","x")
        self.assertFalse(self.sequence)
        self.assertIsNone(self.read())

    def test_new_report_readback_and_epoch_mismatch(self):
        self.stop(False)
        row=self.row()
        self.file=self.make(epoch=row["progress"].get("delivery_epoch"))
        self.assertTrue(self.read())
        self.file["delivery_epoch"]="not-an-epoch"
        self.assertIsNone(self.read())
        self.assertFalse(mr._same_delivery_stop(row,self.file))

    def test_review_regeneration_uses_current_boundary(self):
        self.stop(False)
        current = self.row()
        no_work = Box(items={"a": dict(statement="a")},states={"a": "prove"},validation="lean",reasons={})
        db = Box(id="R",project=Path("/__absent__"),rows=lambda *a:[],
                 info=lambda: dict(current,goal="a",config=dict(plan="plan")))
        with (patch.object(scope.Plan,"load",return_value=no_work),
              patch.object(scope,"read",return_value={"targets":{}}),
              patch.object(scope,"mandate",return_value=None)):
            self.file=scope.delivery(db)
        self.assertIn("delivery_epoch",self.file)
        self.assertEqual(self.file["delivery_epoch"],current["progress"]["delivery_epoch"])
        self.assertTrue(self.read())
        self.assertFalse(self.read()["all_answered"])

    def test_blocked_cannot_be_accepted(self):
        self.stop()
        self.file=self.make(epoch=self.row()["progress"].get("delivery_epoch"))
        self.file["accepted"]=True
        self.assertIsNone(self.read())


if __name__=="__main__":
    unittest.main()
