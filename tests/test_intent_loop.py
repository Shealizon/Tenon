"""No Journal, project, client, files or Lean. Execute the real loop and writer on data doubles."""
import json
import sqlite3
import unittest
from contextlib import ExitStack, contextmanager, nullcontext
from types import SimpleNamespace as Box
from unittest.mock import patch

from tenon_runtime import Session, RunError, session, state, draft_intent, flash, report
from tenon_runtime.roles import Roles
from tenon_runtime.runtime import Supervisor
from tenon_runtime.codex import _matches

BODY = "α\r\n☁" * 800
NEXT = "β\r\n☀" * 40
AUX = [dict(decl="X", body="☂")]
JOB = dict(id=1, agent="prover:T", goal="T", workspace="W", state="assigned", instruction="")


class StopLoop(Exception):
    pass


class Memory:
    home = database = ":memory:"
    id = "R"

    def __init__(self):
        self.c = sqlite3.connect(":memory:")
        self.c.row_factory = sqlite3.Row
        self.c.executescript("""
            CREATE TABLE run(id,config,state);
            INSERT INTO run VALUES('R','{}','running');
            CREATE TABLE jobs(id,agent,goal,workspace,state,instruction,result,detail);
            INSERT INTO jobs VALUES(1,'prover:T','T','W','assigned','','','');
            CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data);
            CREATE TABLE role_grants(name,role,task,workspace);
            INSERT INTO role_grants VALUES('local','owner','','');
            CREATE TABLE role_actors(name,kind,owner_uid);
            INSERT INTO role_actors VALUES('local','human',77);
        """)
        self.sent = []
        self.uncertain = False

    @contextmanager
    def connect(self, write=False):
        with self.c:
            if write:
                self.c.execute("BEGIN IMMEDIATE")
            yield self.c
        if write and self.uncertain:
            self.uncertain = False
            raise sqlite3.OperationalError("synthetic commit acknowledgment lost")

    def rows(self, sql, args=()):
        return [dict(r) for r in self.c.execute(sql, args)]

    def info(self):
        return dict(state="running", config={})

    def pending(self):
        return self.rows("select * from jobs where state='assigned'")

    def conditions(self):
        return []

    def job(self, *args, **kwargs):
        self.sent.append((args, kwargs))

    def event(self, kind, agent=None, **kw):
        with self.c:
            state.record(self.c, kind, agent, **kw)

    def edits(self, kind="tool_call"):
        return [v for row in self.rows("SELECT * FROM events WHERE kind=? ORDER BY id", (kind,))
                if (v := json.loads(row['data'])).get('tool') == 'proof.edit']


class Loop:
    def __init__(self, stack, mode="native"):
        self.stack = stack
        self.db = db = Memory()
        stack.callback(db.c.close)
        self.mode = mode
        self.checks = []
        self.requests = []
        self.queue = Box(read=nullcontext, checking=lambda *a, **k: nullcontext(), forget=lambda *a: None)
        self.t = dict(decl="ID", workspace="W", file="F", header="H", modules=[dict(decl="X")])
        self.base = "B"
        self.env = Box(
            goal="T", workspaces=["W"], targets={"T": self.t}, premises=lambda *a: [],
            base=lambda *a: self.base, extended=lambda *a, **k: self.t, _new_claim=lambda *a, **k: None,
            _validate=lambda *a, **k: None, operation=lambda **kw: nullcontext({}), _workspace=lambda ws: ws,
            load_plan=lambda: Box(contains=lambda *args: True), checked_modules=lambda *a, **kw: {},
        )
        stack.enter_context(patch("tenon_runtime.roles.user_id", return_value=77))
        self.roles = Roles(db)
        self.stub = Box(check=self.check, close=lambda: None)
        self.stack.enter_context(patch.object(session, "LeanTools", return_value=self.stub))
        self.stack.enter_context(patch.object(session, "render", side_effect=lambda t, p, a: (p,a)))
        self.stack.enter_context(patch.object(session, "preview", side_effect=lambda t, v: json.dumps(v)))
        self.stack.enter_context(patch.object(flash, "selected", return_value=mode=="compact"))
        self.host = host = object.__new__(Supervisor)
        host.__dict__.update(db=db, project=self.env, queue=self.queue, control=Box(checkpoint=lambda: None),
                             _pending_reads={}, _pool=None, _session=self.writer, trial=None, scope=None,
                             branch_context=False, fixed=set(), layered=False, strategy="test",
                             config=dict(model="api:fake" if mode!="native" else "fake"),
                             agents=Box(turn=self.turn, proof_session=lambda *a: nullcontext()))
        with self.writer(JOB["agent"],JOB) as w:
            w.call("proof.edit", proof=BODY, parts=AUX)
        db.c.execute("DELETE FROM events")
        db.c.commit()

    def writer(self, name, job):
        actor = self.roles.internal(name, job)
        w = Session(self.roles, actor, task="T", workspace="W", project=self.env, channel="codex")
        w._can_extend = lambda *a: False
        invoke = w.call

        def call(tool, **kwargs):
            if tool == "task.context":
                return dict(task=dict(id="T", action="prove"), target=self.t)
            return invoke(tool, **kwargs)
        w.call = call
        w.tools = lambda: [t for t in self.roles.tools(actor, task="T", workspace="W")
                           if t["name"] in ("proof.edit","proof.read","lean.check","proof.submit")]
        return w

    def check(self, ws, filename, text, **kw):
        self.checks.append(json.loads(text))
        return dict(ok=False, diagnostics=[], reused=False)

    def head(self):
        return Session.read_draft(self.db.c, "T")

    def turn(self, agent, goal, request, **kw):
        self.requests.append(request)
        if not self.steps:
            raise StopLoop
        step = self.steps.pop(0)
        value = step(request, kw) if callable(step) else step
        assert _matches(value, request[1]["properties"]["proof"]), "action not offered"
        result = dict(message="test", proof=value, progress=None)
        wire = json.dumps(result)
        if self.mode == "native":
            from tenon_runtime.codex import _mismatch
            assert _mismatch(json.loads(wire), request[1]) is None
            return json.loads(wire)
        from tenon_runtime.api_client import _result
        return _result(wire, request[1])

    def play(self, *steps):
        self.steps = list(steps)
        try:
            self.host._propose(JOB.copy())
        except StopLoop:
            assert not self.steps
            return
        raise AssertionError("unexpected handoff")


def offer(text=NEXT, kind="proof.edit", check=True):
    return dict(kind=kind, proof=text, check=check, **(dict(parts=AUX) if kind=="edit_bundle" else {}))


def payload(request):
    return json.loads(request[0].splitlines()[-1])["tool_result"]["result"]


def confirm(request, kwargs):
    return dict(kind="proof.edit", **payload(request)["review"])


class FlowTests(unittest.TestCase):
    modes = ("native", "full", "compact")

    def loop(self, mode="native"):
        stack = ExitStack()
        self.addCleanup(stack.close)
        return Loop(stack, mode)

    def assertWaiting(self, item):
        self.assertEqual(item["outcome"], "waiting")
        self.assertEqual(item["edit_stage"], "confirm")
        for key in ("ok","check","error_type","revision","replacement_confirmed","confirm"):
            self.assertNotIn(key, item)

    def test_wire_writer_and_checker(self):
        from tenon_runtime import api_client
        for mode in self.modes:
            for kind in ("proof.edit", "edit_bundle"):
                with self.subTest(mode=mode, kind=kind):
                    a = self.loop(mode)
                    def review(req, kw):
                        self.assertEqual(a.head()["revision"], 1)
                        self.assertFalse(a.db.edits("tool_started"))
                        self.assertFalse(a.checks or a.db.sent)
                        self.assertWaiting(a.db.edits()[0])
                        self.assertFalse(payload(req)["saved"])
                        self.assertTrue(payload(req)["check"])
                        shape = req[1]
                        self.assertIn("confirm:string", flash.instructions(shape))
                        for config in (dict(model="fixture"),dict(model="deepseek-flash"),dict(model="fixture",format="schema")):
                            wire = api_client._request(config,shape,None,False)
                            self.assertIn("confirm", json.dumps(wire))
                            self.assertNotIn(payload(req)["review"]["confirm"], json.dumps(wire))
                        self.assertFalse(draft_intent.without_offer(a.requests[0][1]))
                        return confirm(req, kw)
                    a.play(offer(kind=kind), review)
                    self.assertEqual(len(a.db.edits("tool_started")), 1)
                    self.assertEqual(a.checks, [[NEXT,AUX]])
                    self.assertEqual(a.head()["revision"], 2)
                    self.assertEqual(a.head()["parts"], AUX)
                    self.assertFalse(json.loads(a.head()["diagnostics"])["ok"])
                    self.assertFalse(a.db.sent)
                    self.assertFalse(draft_intent.without_offer(a.requests[-1][1]))
                    self.assertEqual(report._usage(a.db)[0][0]["failed"], 0)
                    self.assertTrue(a.db.edits()[-1]["replacement_confirmed"])
                    self.assertNotIn(payload(a.requests[1])["review"]["confirm"], json.dumps(a.db.edits()))
                    self.assertNotIn("β", json.dumps(a.db.edits(),ensure_ascii=False))

    def test_positive_check_only_delivers_to_writer(self):
        a = self.loop()
        a.host.branch_context = True
        def ok(*args, **kw):
            a.check(*args, **kw)
            return dict(ok=True, diagnostics=[])
        a.stub.check = ok
        a.steps = [offer(), confirm]
        a.host._propose(JOB.copy())
        self.assertEqual(len(a.checks),1)
        self.assertEqual(len(a.db.sent),1)
        args,_ = a.db.sent[0]
        self.assertEqual(args[1], "delivered")
        self.assertEqual(args[3]["revision"], 2)
        self.assertFalse(a.db.rows("SELECT 1 FROM events WHERE kind='accepted'"))

    def test_false_check_saves_once_without_start(self):
        a = self.loop()
        a.play(offer(check=False),confirm)
        self.assertFalse(a.db.edits("tool_started") or a.checks)
        self.assertEqual(a.head()["revision"], 2)
        self.assertIsNone(a.head()["diagnostics"])

    def test_compaction_expires_and_removes_hidden_offer(self):
        for mode in self.modes:
            a = self.loop(mode)
            def reset(req, kw):
                old = confirm(req,kw)
                fresh = kw["refresh"]()
                self.assertEqual(fresh[1],draft_intent.without_offer(req[1]))
                self.assertNotIn(old["confirm"], fresh[0])
                self.assertNotIn("confirm:string", flash.instructions(fresh[1]))
                self.assertTrue(payload(fresh)["expired"])
                self.assertFalse(_matches(old,fresh[1]["properties"]["proof"]))
                self.assertEqual(fresh, kw["refresh"]())
                with self.assertRaises(RunError):
                    draft_intent.confirm_once(None, old)
                return dict(kind="proof.read")
            a.play(offer(),reset)
            self.assertEqual(a.head()["revision"],1)
            self.assertFalse(a.checks or a.db.sent or a.db.edits("tool_started"))

    def test_compact_tail_retained_without_speculative_refresh(self):
        from tenon_runtime import api_client
        a = self.loop("compact")
        def keep(req,kw):
            history = [["x","y"] for _ in range(12)]+[["a","z"*15000]]
            self.assertEqual(flash.window(history,False,32),[])
            active, reset = api_client._review_context(req[1],kw["refresh"],history,False,15001)
            self.assertTrue(active)
            self.assertIsNone(reset)
            api_client._trim(history,15001)
            self.assertEqual(history, [["a","z"*15000]])
            return confirm(req,kw)
        a.play(offer(),keep)
        self.assertEqual(a.head()["revision"],2)
        self.assertEqual(len(a.checks),1)

    def test_missing_history_pressure_or_focus_change(self):
        from tenon_runtime import api_client
        for history,changed,room in (([],False,50),([("X","Y")],True,50),([("X","Y")],False,1)):
            a = self.loop("compact")
            def reset(req,kw):
                active, fresh = api_client._review_context(req[1], kw["refresh"], history, changed, room)
                self.assertFalse(active)
                self.assertTrue(payload(fresh)["expired"])
                self.assertNotIn("confirm:string",flash.instructions(fresh[1]))
                with self.assertRaises(api_client.CodexError):
                    api_client._review_context(req[1], lambda: ("",{}), [], True, 0)
                return dict(kind="proof.read")
            a.play(offer(),reset)
            self.assertFalse(a.checks or a.db.sent)
            self.assertEqual(a.head()["revision"],1)

    def test_interposed_read_revokes_even_for_identical_reproposal(self):
        for mode in self.modes:
            a = self.loop(mode)
            captured = []
            def read(req,kw):
                captured.append(confirm(req,kw))
                return dict(kind="proof.read")
            def stale(req,kw):
                self.assertNotEqual(confirm(req,kw),captured[0])
                return captured[0]
            a.play(offer(),read,offer(),stale)
            self.assertIsNone(draft_intent.without_offer(a.requests[2][1]))
            self.assertEqual(a.head()["revision"],1)
            self.assertFalse(a.checks or a.db.sent)
            self.assertIn("error", payload(a.requests[-1]))

    def test_stop_resume_same_assignment_forgets_offer(self):
        a = self.loop()
        a.play(offer())
        stale = confirm(a.requests[-1],{})
        a.play(offer(),stale)
        self.assertIsNone(draft_intent.without_offer(a.requests[2][1]))
        self.assertEqual(a.head()["revision"],1)
        self.assertFalse(a.checks or a.db.sent)

    def test_changed_confirmation_then_correct_replay_rejected(self):
        for key, bad in (("revision",99),("base","new"),("confirm","bogus")):
            a = self.loop()
            def wrong(req,kw):
                return dict(confirm(req,kw),**{key:bad})
            a.play(offer(),wrong)
            self.assertFalse(draft_intent.without_offer(a.requests[-1][1]))
            self.assertFalse(a.checks or a.db.sent)
            self.assertEqual(a.head()["revision"],1)

    def test_revoked_authority_cannot_be_replaced_by_receipt(self):
        a = self.loop()
        def revoke(req,kw):
            a.db.c.execute("UPDATE jobs SET state='released'")
            return confirm(req,kw)
        a.play(offer(),revoke)
        self.assertEqual(a.db.edits()[-1]['outcome'],'denied')
        self.assertFalse(a.checks or a.db.sent)
        self.assertEqual(a.head()['revision'],1)

    def test_changed_input_or_revision_cannot_confirm(self):
        for mutation in ("base","revision"):
            a = self.loop()
            def change(req,kw):
                if mutation=="base":
                    a.base="other"
                else:
                    a.db.c.execute("UPDATE drafts SET revision=revision+1")
                return confirm(req,kw)
            a.play(offer(),change)
            self.assertFalse(a.checks or a.db.sent)
            self.assertEqual(a.head()['proof'], BODY)
            self.assertFalse(a.db.edits('tool_started'))

    def test_repeated_proposals_without_consent(self):
        a = self.loop()
        a.play(offer(),offer(),offer())
        self.assertFalse(a.checks or a.db.sent)
        self.assertEqual(a.head()["revision"],1)
        self.assertEqual(len(a.db.edits()),3)
        for item in a.db.edits():
            self.assertWaiting(item)
        self.assertFalse(a.db.edits("tool_started"))

    def test_ambiguous_commit_stops_without_retry(self):
        a = self.loop()
        def ambiguous(req,kw):
            a.db.uncertain = True
            return confirm(req,kw)
        with self.assertRaises(sqlite3.OperationalError):
            a.play(offer(),ambiguous)
        self.assertEqual((a.head()["revision"],a.head()["proof"]),(2,NEXT))
        self.assertFalse(a.db.sent or a.checks or a.db.edits("tool_started"))
        a.play()
        self.assertFalse(draft_intent.without_offer(a.requests[-1][1]))
        self.assertEqual(a.head()["revision"],2)

    def test_session_writer_digest_is_not_loop_handle(self):
        a = self.loop()
        with a.writer(JOB["agent"],JOB) as writer:
            with self.assertRaises(draft_intent.ReplacementRequired) as ctx:
                writer.call("proof.edit",proof=NEXT,check=True)
            a.play(offer(),dict(kind="proof.edit",**ctx.exception.review))
            self.assertFalse(a.checks)
            self.assertEqual(a.head()["revision"],1)
            a.db.c.execute("UPDATE jobs SET state='released'")
            with self.assertRaises(RunError):
                writer.call("proof.edit",proof=NEXT,check=True,**ctx.exception.review)
            self.assertFalse(a.checks)
            self.assertEqual(a.head()["revision"],1)


    def test_identical_unversioned_retry_does_not_recheck_or_resign(self):
        a = self.loop()
        a.play(offer(), confirm)
        head = a.head()
        with a.writer(JOB["agent"],JOB) as w:
            response = w.call("proof.edit",proof=NEXT)
            self.assertTrue(response["unchanged"])
            self.assertEqual(a.db.edits()[-1]["outcome"],"unchanged")
            self.assertEqual(response["revision"],2)
            self.assertNotIn("check",response)
            with self.assertRaises(draft_intent.ReadBackRequired):
                w.call("proof.edit",proof=NEXT,check=True)
            self.assertEqual(a.db.edits()[-1]["outcome"], "waiting")
        self.assertEqual(len(a.checks),1)
        self.assertEqual(len(a.db.edits("tool_started")),1)
        self.assertEqual(a.head(), head)

    def test_ack_lost_and_retry_then_explicit_read(self):
        a = self.loop()
        def lost(req,kw):
            a.db.uncertain = True
            return confirm(req,kw)
        with self.assertRaises(sqlite3.OperationalError):
            a.play(offer(),lost)
        with a.writer(JOB["agent"],JOB) as w:
            with self.assertRaises(draft_intent.ReadBackRequired):
                w.call("proof.edit",proof=NEXT,check=True)
            self.assertEqual(w.call("proof.read")["revision"], 2)
            self.assertIsNone(w.call("lean.diagnostics")["result"])
            self.assertFalse(a.checks)
            w.call("lean.check")
        self.assertEqual(len(a.checks),1)
        self.assertEqual(a.head()["revision"],2)

    def test_retry_may_not_sign_for_prior_writer(self):
        a = self.loop()
        a.db.c.execute("UPDATE drafts SET author='other'")
        with a.writer(JOB["agent"],JOB) as w:
            with self.assertRaises(draft_intent.ReadBackRequired):
                w.call("proof.edit",proof=BODY)
        self.assertFalse(a.checks)
        self.assertEqual(a.head()["author"],"other")

    def test_pinned_old_client_is_still_explicit(self):
        a = self.loop()
        with a.writer(JOB["agent"],JOB) as w:
            args=dict(proof=NEXT,check=True,revision=1,base="B")
            with self.assertRaises(draft_intent.ReplacementRequired) as ctx:
                w.call("proof.edit",**args)
            self.assertFalse(a.checks)
            w.call("proof.edit",**dict(args,**ctx.exception.review))
            with self.assertRaises(session.DraftChanged):
                w.call("proof.edit",**dict(args,**ctx.exception.review))
        self.assertEqual(a.head()["revision"],2)
        self.assertEqual(len(a.checks),1)


    def owner(self, a):
        actor = a.roles.authenticate("local","owner")
        return Session(a.roles,actor,task="T",workspace="W",project=a.env,channel="cli")

    def test_read_authorized_complete_revision_only(self):
        from tenon_runtime import draft_history
        a = self.loop()
        a.play(offer(),confirm)
        a.play(offer("c"),confirm)
        before = a.head()
        with self.owner(a) as owner:
            self.assertEqual(owner.call("proof.previous")["previous"]["revision"],1)
            for n,value in ((1,BODY),(2,NEXT)):
                result = owner.call("proof.previous",revision=n)
                row = result["previous"]
                self.assertEqual((row["proof"],row["parts"],row["preset"]),(value,AUX,a.t["modules"]))
                self.assertEqual((row["author"],row["revision"],row["base"]),(JOB["agent"],n,"B"))
                self.assertEqual(result["immediate"], n==2)
                self.assertEqual(draft_history.digest(state.encode(row)),result["source_hash"])
                self.assertNotIn("diagnostics",row)
            for n in (0,-1,True,3,50):
                with self.assertRaises(RunError):
                    owner.call("proof.previous",revision=n)
        with a.writer(JOB["agent"],JOB) as w:
            with self.assertRaises(RunError):
                w.call("proof.previous",revision=1)
        self.assertEqual(a.head(),before)
        self.assertNotIn("β",json.dumps(a.db.rows("select * from events"),ensure_ascii=False))

    def test_no_other_role_or_implicit_ancestor_access(self):
        a = self.loop()
        a.play(offer(),confirm)
        with self.owner(a) as w:
            with self.assertRaises(RunError):
                w.call("proof.previous",revision=1,workspace="unbound")
            with patch.dict(a.t,dict(decl="changed")):
                with self.assertRaises(RunError):
                    w.call("proof.previous",revision=1)
            a.db.c.execute("UPDATE run SET config=?", (json.dumps(dict(revision=2)),))
            self.assertIsNone(w.call("proof.previous",revision=1)["previous"])
        with self.owner(a) as w:
            self.assertIsNone(w.call("proof.previous",revision=1)["previous"])
        a.db.c.execute("UPDATE run SET id='other', config='{}'")
        a.db.id = "other"
        with self.owner(a) as w:
            self.assertIsNone(w.call("proof.previous",revision=1)["previous"])

    def test_no_fallback_from_corruption_or_future_format(self):
        from tenon_runtime import draft_history
        a = self.loop()
        a.play(offer(),confirm)
        source = a.db.c.execute("SELECT source FROM draft_bundle_archive").fetchone()[0]
        with self.owner(a) as w:
            for raw,key in [(source,"bad"),('[]',draft_history.digest("[]"))]:
                a.db.c.execute("UPDATE draft_bundle_archive SET source=?,source_hash=?",(raw,key))
                with self.assertRaises(RunError):
                    w.call("proof.previous",revision=1)
            for change in [dict(extra=True),dict(revision=True),dict(commission=4),dict(task="other"),dict(parts=None)]:
                raw = state.encode(dict(json.loads(source), **change))
                a.db.c.execute("UPDATE draft_bundle_archive SET source=?,source_hash=?",
                               (raw,draft_history.digest(raw)))
                with self.assertRaises(RunError):
                    w.call("proof.previous",revision=1)

    def test_unrotated_bundle_legacy_read_and_missing_version(self):
        a = self.loop()
        a.play(offer(),confirm)
        a.play(offer("c"),confirm)
        a.db.c.execute("DROP TABLE draft_bundle_archive")
        with self.owner(a) as w:
            self.assertEqual(w.call("proof.previous",revision=1)["previous"]["proof"],BODY)
            self.assertIsNone(w.call("proof.previous",revision=2)["previous"])
            self.assertEqual(w.call("proof.previous")["previous"]["revision"],1)

    def test_optional_storage_column_is_forward_compatible(self):
        a = self.loop()
        a.play(offer(),confirm)
        a.db.c.execute("ALTER TABLE draft_bundle_archive ADD COLUMN optional TEXT")
        a.play(offer("x"),confirm)
        with self.owner(a) as w:
            self.assertEqual(w.call("proof.previous",revision=2)["previous"]["proof"],NEXT)

    def test_single_bundle_single_transitions_have_explicit_scope(self):
        a = self.loop()
        a.t["modules"]=[]
        a.db.c.execute("UPDATE drafts SET parts='[]'")
        with a.writer(JOB["agent"],JOB) as w:
            with self.assertRaises(draft_intent.ReplacementRequired) as request:
                w.call("proof.edit", proof="A")
            w.call("proof.edit", proof="A", **request.exception.review)
            self.assertEqual(a.head()["revision"],2)
            # Model a registry addition/removal through the transaction boundary.
            for new in (True, False):
                prior=a.head()
                blocks=dict(modules=[],reuse=["Z"] if new else [])
                w._save_draft("T",prior["proof"],prior["revision"],parts=[],base="B",blocks=blocks,
                              preserve=a.t,legacy=False)
            w.call("proof.edit",proof="B")
        with self.owner(a) as w:
            self.assertIsNone(w.call("proof.previous",revision=1)["previous"])
            self.assertEqual(w.call("proof.previous",revision=2)["previous"]["reuse"],[])
            self.assertEqual(w.call("proof.previous",revision=3)["previous"]["reuse"],["Z"])
            self.assertIsNone(w.call("proof.previous",revision=4)["previous"])
            self.assertEqual(w.call("proof.previous")["previous"]["revision"],1)

    def test_cli_exact_read_argument_and_unknown_owner(self):
        from tenon_runtime.cli import parser
        from tenon_runtime.tool_cli import _params
        params = _params(parser().parse_args(["proof","previous","--revision","1"]))
        self.assertEqual(params, dict(revision=1))
        a = self.loop()
        a.play(offer(),confirm)
        with patch("tenon_runtime.roles.user_id",return_value=78):
            with self.assertRaises(RunError):
                self.owner(a)
        with self.owner(a) as w:
            a.db.c.execute("DELETE FROM role_grants")
            with self.assertRaises(RunError):
                w.call("proof.previous",**params)

    def test_default_and_exact_reject_unknown_bundle_schema(self):
        from tenon_runtime import draft_history
        a = self.loop()
        a.play(offer(),confirm)
        src = a.db.c.execute("SELECT source FROM draft_bundle_archive").fetchone()[0]
        a.db.c.execute("DROP TABLE draft_bundle_archive")
        raw = state.encode(dict(json.loads(src), future_field="private"))
        a.db.c.execute("UPDATE draft_previous_bundle SET source=?,source_hash=?",(raw,draft_history.digest(raw)))
        with self.owner(a) as w:
            for args in ({},dict(revision=1)):
                with self.assertRaises(RunError) as e:
                    w.call("proof.previous",**args)
                self.assertNotIn("private", str(e.exception))


if __name__ == "__main__":
    unittest.main()
