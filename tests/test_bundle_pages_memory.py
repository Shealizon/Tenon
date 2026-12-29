"""In-memory, non-semantic markers only. No project, transport or checker process."""

from contextlib import nullcontext
import json
import sqlite3
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import declarations, model_view, runtime
from tenon_runtime.codex import _matches
from tenon_runtime.flash import ProofReads
from tenon_runtime.protocol import bounded_result, proof_request
from tenon_runtime.roles import Roles
from tenon_runtime.session import ProofError, RunError, Session
from tenon_runtime.state import encode

NAMES = ("proof.read", "proof.edit", "proof.submit", "lean.check")
BODY = "a" * 55000 + "MARK" + '文"\\\n' * 300
MODULES = [dict(file=f"{x}.lean", decl=x, header="H"+x) for x in "uv"]
PARTS = [dict(decl=x, body="b"*9000+x) for x in "uv"]


class Memory:
    def __init__(self, body=BODY, parts=PARTS, reuse=("r",), modules=MODULES):
        mem = self.mem = sqlite3.connect(":memory:")
        mem.row_factory = sqlite3.Row
        mem.executescript("""
            CREATE TABLE run(id, config, state);
            INSERT INTO run VALUES ('R','{"revision":2}','running');
            CREATE TABLE jobs(id,goal,workspace,agent,state,nonce);
            INSERT INTO jobs VALUES (3,'t','w','prover:t','assigned','i');
            CREATE TABLE events(time,kind,agent,data);
            CREATE TABLE drafts(task PRIMARY KEY,revision,author,updated,proof,diagnostics,parts,base,blocks);
        """)
        mem.execute("INSERT INTO drafts VALUES('t',7,'other','u',?,NULL,?,'b',?)",
                    (body, encode(parts), encode(dict(modules=modules, reuse=list(reuse)))))
        mem.commit()
        self.events = []

        def job():
            return dict(mem.execute("select * from jobs").fetchone())

        self.db = SimpleNamespace(
            database=":memory:", id="R", connect=lambda **kw: mem,
            info=lambda: dict(state="running", config={}), event=lambda *a, **kw: self.events.append((a, kw)),
            conditions=lambda: [], pending=lambda: [job()],
        )
        target = dict(workspace="w", file="x.lean", header="X", decl="x", modules=[])
        self.inputs = SimpleNamespace(
            workspaces=["w"], goal="t", targets={"t":target},
            load_plan=lambda: SimpleNamespace(contains=lambda root, task: root == task == "t"),
            base=lambda *a: "b", premises=lambda *a: [],
            extended=lambda task, modules, reuse, **kw: dict(target, modules=modules),
            _new_claim=lambda *a, **kw: None, _validate=lambda *a, **kw: None,
            _workspace=lambda *a: None, operation=lambda **kw: nullcontext({}),
        )
        self.check = Mock(return_value=dict(ok=True,diagnostics=[]))
        self.s = self.worker()

    def worker(self):
        roles = object.__new__(Roles)
        roles.journal = self.db
        s = object.__new__(Session)
        s.__dict__.update(
            roles=roles, db=self.db, actor=roles._issue("prover:t","llm","prover",3),
            task="t", workspace="w", _project=self.inputs, _channel="synthetic", _closed=False,
            _revision=2, _timeout=1, _paper=False, _queue=None, _outer_wait_ms=0,
            _lean=SimpleNamespace(check=self.check, close=lambda: None),
            _edit_source=None, _lean_timing={}, _submission=None, _bundle=None, _taking=None,
            _reading_bundle=False, _bundle_page=None,
        )
        return s

    def head(self):
        return self.s._saved("t")


def keep(reply):
    return dict(keep="bundle", revision=reply["revision"], base=reply["base"], receipt=reply["receipt"])


def shape(view, result=None, *, names=NAMES, native=True, continuation=True, task="t", premises=None):
    return proof_request(
        dict(task=dict(id=task, premises=premises or []), target={}),
        dict(agent="prover:t", instruction="i"), "", "", native=native, draft=view,
        continuation=continuation, result=result, tools=[dict(name=k) for k in names],
    )


class BundlePages(unittest.TestCase):
    def setUp(self):
        stub = patch.object(declarations, "support_modules", lambda t: t["modules"])
        stub.start()
        self.addCleanup(stub.stop)

    def memory(self, **kw):
        case = Memory(**kw)
        self.addCleanup(case.mem.close)
        return case

    def finish(self, f):
        cursor, chunks = None, []
        while True:
            view, reply = f.s._read_bundle(paged=True, cursor=cursor)
            result = bounded_result("proof.read", reply)
            self.assertFalse(result["truncated"])
            self.assertLessEqual(len(encode(reply)), 24000)
            self.assertEqual(reply["offset"], sum(map(len, chunks)))
            chunks.append(reply["body"])
            for continuation in (False, True):
                prompt, schema = shape(view, result, continuation=continuation)
                options = schema["properties"]["proof"]
                self.assertIn(encode(result), prompt)
                if "cursor" in reply:
                    action = dict(kind="proof.read", view="bundle", cursor=reply["cursor"])
                    self.assertTrue(_matches(action, options))
                    self.assertFalse(any("receipt" in o.get("properties",{}) for o in options["anyOf"]))
                    self.assertFalse(_matches(dict(action, cursor="wrong"), options))
                else:
                    self.assertTrue(_matches(dict(kind="proof.edit", **keep(reply)), options))
            if not reply.get("cursor"):
                break
            self.assertNotIn("receipt",reply)
            self.assertIsNone(f.s._bundle)
            self.assertEqual(reply["next_offset"],sum(map(len,chunks)))
            cursor = reply["cursor"]
        self.assertIsNone(reply["next_offset"])
        self.assertEqual(len("".join(chunks)),reply["length"])
        self.assertGreater(len(chunks), 1)
        data = json.loads("".join(chunks))
        self.assertEqual(data, {k:view[k] for k in ("task","author","revision","base","proof","parts","modules","reuse")})
        return keep(reply)

    def test_supervisor_end_to_end_and_interrupted(self):
        class End(Exception):
            pass

        for mode in ("flow","reset","changed","compressed","interposed","missing_thread"):
            with self.subTest(mode=mode):
                f=self.memory()
                f.db.rows=lambda *a: []
                f.db.home=None
                f.inputs.checked_modules=lambda *a, **kw: []
                f.inputs.block_hints=lambda *a, **kw: []
                host=object.__new__(runtime.Supervisor)
                host.__dict__.update(
                    db=f.db, _session=lambda *a:f.s, queue=SimpleNamespace(
                        read=nullcontext, checking=lambda *a, **kw:nullcontext(), forget=lambda *a:None,
                    ),
                    project=f.inputs, config={}, _pending_reads={}, fixed=set(), scope=None,
                    strategy="none",trial=None, layered=False, branch_context=False,
                    control=SimpleNamespace(checkpoint=lambda:None), _feedback=lambda *a, **kw:None,
                    _explore=lambda *a:None,
                )
                original=f.s.call
                f.s.call=lambda k,*a,**kw: (
                    dict(task=dict(id="t"),target=f.inputs.targets["t"]) if k=="task.context"
                    else original(k,*a,**kw)
                )
                f.s.tools=lambda:[dict(name=n) for n in NAMES]
                sent=[]
                client=SimpleNamespace(_thread="A")
                def send(agent, goal, request, **kw):
                    prompt, schema=request
                    if mode=="missing_thread" and "整稿续页已失效" in prompt:
                        raise End
                    if sent and sent[-1] in ("keep","read"):
                        if mode in ("changed","compressed","missing_thread"):
                            self.assertIn("请先完整回读",prompt)
                        raise End
                    if not sent:
                        body=dict(kind="proof.read",view="bundle")
                        sent.append("first")
                    else:
                        at=prompt.index('{"context"')
                        reply=json.loads(prompt[at:])["tool_result"]["result"]
                        if "cursor" in reply:
                            body=dict(kind="proof.read",view="bundle",cursor=reply["cursor"])
                            sent.append("more")
                            if mode=="missing_thread" and reply["length"]-reply["next_offset"] < 20000:
                                client._thread=None
                        else:
                            if mode=="reset":
                                fresh,other=kw["refresh"]()
                                self.assertNotIn(reply["receipt"],fresh)
                                self.assertFalse(_matches(dict(kind="proof.edit",**keep(reply)),other["properties"]["proof"]))
                                raise End
                            if mode=="changed":
                                client._thread="B"
                            if mode=="compressed":
                                host.agents.compacted.add(agent)
                            if mode=="interposed":
                                body=dict(kind="proof.read")
                                sent.append("read")
                            else:
                                body=dict(kind="proof.edit",**keep(reply))
                                sent.append("keep")
                    self.assertTrue(_matches(body,schema["properties"]["proof"]))
                    return dict(proof=body,message="ok",progress=None)

                host.agents=SimpleNamespace(
                    proof_session=lambda *a:nullcontext(),turn=send,clients={"prover:t":client},compacted=set(),
                )
                with patch.object(runtime.role_models,"selected",return_value="native"), self.assertRaises(End):
                    host._propose(dict(goal="t",workspace="w",agent="prover:t",id=3,instruction="i"))
                self.assertEqual(f.head()["revision"],8 if mode=="flow" else 7)
                self.assertEqual(f.check.call_count,int(mode=="flow"))
                self.assertIn("more",sent)
                self.assertIsNone(f.s._bundle)
                self.assertIsNone(f.s._bundle_page)

    def test_read_cap_is_not_relaxed_for_pagination(self):
        f=self.memory()
        view,page=f.s._read_bundle(paged=True)
        request=shape(view,bounded_result("proof.read",page))
        action=dict(kind="proof.read",view="bundle",cursor=page["cursor"])
        reads=ProofReads(compact=False)
        for _ in range(reads.limit):
            reads.observe("proof.read")
        _,schema=reads.prepare(request)
        self.assertFalse(_matches(action,schema["properties"]["proof"]))
        self.assertIsNone(f.s._bundle)

    def test_pages_are_lossless_and_keep_is_not_submit(self):
        f = self.memory()
        old = f.head()
        args = self.finish(f)
        f.check.assert_not_called()
        self.assertEqual(old,f.head())
        f.s._keep_bundle(args)
        f.check.assert_called_once()
        new = f.head()
        self.assertEqual((new["author"],new["revision"],new["diagnostics"]),("prover:t",8,None))
        for k in ("base","proof","parts","modules","reuse"):
            self.assertEqual(old[k],new[k])
        source, = f.mem.execute("SELECT source FROM draft_handoff_history").fetchone()
        self.assertEqual(json.loads(source)["author"],"other")
        self.assertEqual([row[0] for row in f.mem.execute("select kind from events")], ["draft_handoff"])
        self.assertFalse(any(kw.get("tool")=="proof.submit" for a,kw in f.events))
        with self.assertRaises(RunError):
            f.s._keep_bundle(args)

    def test_short_and_legacy_and_reuse_only(self):
        f = self.memory(body="m",parts=[dict(decl=x,body=x) for x in "uv"])
        _, reply = f.s._read_bundle()
        for key in ("proof", "author", "revision", "base", "parts", "reuse", "modules"):
            self.assertEqual(reply[key], f.head()[key])
        self.assertNotIn("cursor", reply)
        f.s._keep_bundle(keep(reply))
        f = self.memory(parts=[],modules=[])
        with self.assertRaisesRegex(RunError, "超出回读上限"):
            f.s._read_bundle()
        f.s._keep_bundle(self.finish(f))
        f.check.assert_called_once()

    def test_cursor_is_not_a_receipt_and_cannot_be_replayed(self):
        f = self.memory()
        for wrong in ("forged","keep","replay","other","interposed","closed"):
            with self.subTest(wrong=wrong):
                f.s = f.worker()
                _, first = f.s._read_bundle(paged=True)
                token = first["cursor"]
                if wrong=="forged":
                    with self.assertRaises(RunError):
                        f.s._read_bundle(paged=True,cursor="unknown")
                elif wrong=="keep":
                    with self.assertRaises(RunError):
                        f.s._keep_bundle(dict(keep="bundle",revision=7,base="b",receipt=token))
                elif wrong=="replay":
                    f.s._read_bundle(paged=True,cursor=token)
                elif wrong=="other":
                    f.s = f.worker()
                elif wrong=="interposed":
                    f.s._model_call("proof.read")
                elif wrong=="closed":
                    f.s.close()
                with self.assertRaises(RunError):
                    f.s._read_bundle(paged=True,cursor=token)
        f.check.assert_not_called()

    def test_mixed_input_assignment_and_scope_fail_closed(self):
        for update in (
            "update drafts set revision=8","update drafts set author='different'",
            "update drafts set proof='new'","update drafts set base='changed'",
            "update drafts set parts=json_set(parts,'$[1].body','changed')",
            "update drafts set blocks=json_set(blocks,'$.reuse[0]','q')",
            "update drafts set blocks=json_set(blocks,'$.modules[0].header','new')",
            "update jobs set agent='worker-1'", "update jobs set nonce='new'",
            "update jobs set workspace='v'", "update jobs set state='delivered'",
            """update run set config='{"revision":3}'""", "update run set id='S'",
            "insert into jobs values(4,'t','w','worker-1','conditional','c')",
        ):
            with self.subTest(update=update):
                f = self.memory()
                _, reply = f.s._read_bundle(paged=True)
                f.mem.execute(update)
                f.mem.commit()
                before=f.head()
                with self.assertRaises((RunError,ProofError)):
                    f.s._read_bundle(paged=True,cursor=reply["cursor"])
                self.assertIsNone(f.s._bundle)
                f.check.assert_not_called()
                self.assertEqual(before,f.head())

    def test_mismatched_actor_and_seal_are_rejected(self):
        f = self.memory()
        for reason in ("job", "role", "seal"):
            with self.subTest(reason=reason):
                f.s = f.worker()
                if reason=="job":
                    f.s.actor = f.s.roles._issue("prover:t","llm","prover",4)
                if reason=="role":
                    f.s.actor = f.s.roles._issue("prover:t","llm","manager",3)
                if reason=="seal":
                    from dataclasses import replace
                    f.s.actor = replace(f.s.actor, _seal="invalid")
                with self.assertRaises(RunError):
                    f.s._read_bundle(paged=True)
                f.check.assert_not_called()
                self.assertIsNone(f.s._bundle)
                self.assertIsNone(f.s._bundle_page)

    def test_body_pages_and_incomplete_bundle_never_issue_receipt(self):
        f=self.memory()
        view=f.s._model_call("proof.read")
        page=model_view.body_page(view,7,"b",0)
        self.assertNotIn("receipt",page)
        with self.assertRaises(RunError):
            f.s._keep_bundle(dict(keep="bundle",revision=7,base="b",receipt="none"))
        for parts in (PARTS[:1], [*PARTS[:1],dict(decl="v",body=" ")]):
            f=self.memory(parts=parts)
            with self.assertRaises(ProofError):
                f.s._read_bundle(paged=True)
            self.assertIsNone(f.s._bundle)
            f.check.assert_not_called()

    def test_confirmation_failed_or_stale_never_resaves(self):
        for reason in ("fail","changed","wrong","during","expired","input"):
            with self.subTest(reason=reason):
                f = self.memory()
                args=self.finish(f)
                if reason=="fail":
                    f.check.return_value=dict(ok=False,diagnostics=[])
                if reason=="changed":
                    f.mem.execute("update jobs set nonce='new'")
                if reason=="wrong":
                    args["revision"]=True
                if reason=="during":
                    def mutate(*a,**kw):
                        f.mem.execute("update jobs set nonce='new'")
                        return dict(ok=True,diagnostics=[])
                    f.check.side_effect=mutate
                if reason=="expired":
                    f.s._forget_bundle()
                if reason=="input":
                    f.inputs.base=lambda *a:"new"
                before=f.head()
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                self.assertEqual(before,f.head())
                self.assertEqual(f.check.call_count,int(reason in ("fail","during")))
                self.assertFalse(f.mem.execute("select 1 from events").fetchone())

    def test_wire_only_native_current_scope(self):
        f=self.memory()
        view,page=f.s._read_bundle(paged=True)
        result=bounded_result("proof.read",page)
        action=dict(kind="proof.read",view="bundle",cursor=page["cursor"])
        for opts in (dict(native=False),dict(task="x"),dict(premises=["x"]),
                     *(dict(names=set(NAMES)-{k}) for k in NAMES)):
            self.assertFalse(_matches(action,shape(view,result,**opts)[1]["properties"]["proof"]))
        for modified in (dict(result,truncated=True),dict(result,tool="proof.edit"),
                         dict(result,result=dict(page,revision=8))):
            self.assertFalse(_matches(action,shape(view,modified)[1]["properties"]["proof"]))

    def test_noop_and_invalid_changes_have_no_side_effects(self):
        f=self.memory()
        view=f.s._model_call("proof.read")
        before=f.head()
        for proof,parts in ((BODY,PARTS),(BODY+" ",PARTS),(BODY,list(reversed(PARTS)))):
            with self.assertRaises(RunError):
                f.s._model_call("proof.edit",revision=7,base="b",proof=proof,parts=parts)
        for anchors in (["missing"],["a"],["MARK","MAR"],["MARK"]):
            with self.assertRaises(RunError):
                f.s._edit_changes(view,7,[dict(old=k,new=k if len(anchors)==1 else "x") for k in anchors])
        self.assertEqual(before,f.head())
        f.check.assert_not_called()

    def test_main_only_cannot_resign_when_registered_helpers_are_absent(self):
        f = self.memory(parts=[], reuse=())
        before = f.head()
        with self.assertRaises(RunError):
            f.s._model_call("proof.edit", revision=7, base="b", proof=BODY)
        self.assertEqual(before, f.head())
        self.assertIsNone(f.s._bundle)
        f.check.assert_not_called()

    def test_anchored_changes_keep_helpers_without_using_a_receipt(self):
        for parts,modules,reuse in ((PARTS,MODULES,["r"]), ([],[],["r"]), (PARTS,MODULES,[]), ([],[],[])):
            f=self.memory(parts=parts,modules=modules,reuse=reuse)
            view=f.s._model_call("proof.read")
            f.check.return_value=dict(ok=False,diagnostics=[])
            for cont in (False,True):
                schema=shape(view,continuation=cont)[1]["properties"]["proof"]
                self.assertTrue(_matches(dict(kind="proof.edit",revision=7,changes=[dict(old="MARK",new="EDIT")]),schema))
            f.s._edit_changes(view,7,[dict(old="MARK",new="EDIT")])
            head=f.head()
            self.assertEqual(head["proof"],BODY.replace("MARK","EDIT"))
            self.assertEqual((head["parts"],head["modules"],head["reuse"]),(parts,modules,reuse))
            self.assertFalse(json.loads(head["diagnostics"])["ok"])
            self.assertFalse(f.mem.execute("select 1 from events where kind='draft_handoff'").fetchone())


if __name__=="__main__":
    unittest.main()
