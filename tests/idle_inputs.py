"""In-memory idle scheduling fixture with inert source, operation and ledger rows.

No Tenon project, authentication, workload, worker or external service.
"""

from contextlib import contextmanager, nullcontext
import json
from pathlib import Path
import sqlite3
from time import monotonic
from types import SimpleNamespace as NS
from unittest.mock import patch

from tenon.kernel_gate import revision
from tenon.store import Store, digest
from tenon_runtime import proof
from tenon_runtime.runtime import Supervisor, IdleHalt, Halt
from tenon_runtime.state import record


class IdleInputs:
    def __init__(self, folder, size=16, audit=None):
        self.root = Path(folder).resolve()
        self.w = self.root / "w"
        self.state = self.w / ".tenon"
        (self.state / "snapshots").mkdir(parents=True)
        # No .tenon workspace or nodes files and no runnable plan.
        for name in proof.LOGS:
            (self.state / name).write_bytes(b"")
        self.artifacts = self.w / ".lake"
        self.artifacts.mkdir()
        (self.artifacts / "dep.olean.private").write_bytes(b"private")
        self.tools = self.root / "tools"
        self.tools.mkdir()
        (self.tools / "lean").write_bytes(b"binary")
        self.connection = sqlite3.connect(":memory:")
        self.connection.row_factory = sqlite3.Row
        self.connection.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time,kind,agent,data)")
        self.run = "synthetic"
        self.config = dict(revision=1)
        self.nodes = []
        self.goals = {}
        self.targets = {}
        self.held = dict(kind="leaf", statement="waiting", blocked="initial")
        self.goals["root"] = dict(kind="group", children=[f"k{i}" for i in range(size)] + ["free"])
        for i in range(size):
            k = f"k{i}"
            name = f"Demo.t{i}"
            source = f"theorem {name} (n : Nat) : n = n := by rfl\n"
            check = f"example (n : Nat) : n = n := {name} n\n"
            (self.w / (k + ".lean")).write_text(source)
            self.nodes.append(
                NS(
                    id=k,
                    kind="theorem",
                    status="fully_verified",
                    lean_file=k + ".lean",
                    lean_decl_name=name,
                    depends_on=[],
                )
            )
            self.targets[k] = dict(workspace="w", decl=name, check=check, file=k + ".lean")
            self.goals[k] = dict(proof="w#" + k, statement=k, kind="leaf")
        self.goals["free"] = self.held
        self.policy = dict(state="running", request="run", config=self.config)
        self.plan = NS(
            root="root",
            goals=self.goals,
            data={"goals": self.goals},
            view=self.view,
            validation="lean",
            external_names=lambda path: {},
            inputs=lambda k: [],
            retired=set(),
            detached=set(),
        )
        self.audit = audit
        self.count = 0
        self.progress = []
        self.invalid = None
        self.project = p = proof.ProofProject.__new__(proof.ProofProject)
        p.root = self.root
        p.goal = "root"
        p.plan = self.root / "synthetic.txt"
        (self.root / proof.META).write_text("placeholder")
        p.workspaces = ["w"]
        p.targets = self.targets
        p.extended_callers = {}
        p.environment = "w"
        p.cancel = p.imports = None
        p.timeout, p.audit_limit = 300, 0
        p._workspace = lambda name: self.w
        p.load_plan = lambda: self.plan
        p._scope = lambda: self.view("root")["goals"]
        p.check = self.report
        p._check_modules = lambda *a, **kw: None
        s = self.s = Supervisor.__new__(Supervisor)
        s.project = p
        s.scope = {"goal": "root"}
        s.db = NS(
            rows=self.rows,
            path=self.root,
            id=self.run,
            frontier=self.progress.append,
            requested=lambda: self.policy["request"],
            info=lambda: self.policy,
            event=self.event,
        )
        s._session = lambda name: nullcontext(NS(call=self.check))
        self.refresh()

    def refresh(self):
        self.project.plan.write_text(json.dumps(self.goals))

    def view(self, goal):
        return {
            "goals": {
                k: dict(
                    v,
                    state="done"
                    if v.get("proof")
                    else "blocked"
                    if k == "root" or v.get("blocked")
                    else "prove",
                )
                for k, v in self.goals.items()
            }
        }

    def report(self):
        return dict(ready=[], blocked=[dict(id="free", reason=self.held.get("blocked"))])

    @contextmanager
    def sandbox(self, external=True):
        @contextmanager
        def setup():
            if not external:
                yield
                return
            from tenon_runtime import partial_sources

            with patch.object(partial_sources, "_resolve", return_value=([self.artifacts, self.tools], [])):
                yield

        with setup(), patch.object(Store, "load", return_value=(None, self.nodes)):
            yield self

    def event(self, kind, agent=None, **kw):
        record(self.connection, kind, agent, **kw)

    def rows(self, sql, params=()):
        return [dict(r) for r in self.connection.execute(sql, params)]

    def events(self, kind):
        return [
            json.loads(x["data"])
            for x in self.rows("SELECT data FROM events WHERE kind=? ORDER BY id", (kind,))
        ]

    def check(self, tool, *, partial):
        assert tool == "verify.run" and partial
        actor = "system:verifier"
        self.count += 1
        cid = f"{self.count:024x}"
        ids = dict(call_id=cid, run_id=self.run)
        args = dict(tool=tool, actor=actor, origin="automatic", actor_type="system", role="verifier", **ids)
        self.event("tool_started", actor, **args)
        if self.invalid == "error":
            raise proof.ProofError("simulated failure")
        elapsed = 30000  # Functional tests simulate an expensive audit without sleeping.
        if self.audit:
            start = monotonic()
            self.audit(self)
            elapsed = round(1000 * (monotonic() - start))
        store = Store(self.w)
        files = store.snapshot()
        snapshot = store.blob(json.dumps(files, sort_keys=True).encode())
        rev = revision(store, self.nodes)
        receipts = []
        operations = []
        for n in self.nodes:
            receipts.append(
                dict(
                    id="r" + cid + n.id,
                    node_id=n.id,
                    verifier="lean_kernel",
                    passed=True,
                    has_sorry=False,
                    git_commit=rev,
                    output=f"'{n.lean_decl_name}' synthetic",
                    direct_refs=[],
                    content_hash=digest(n.id.encode()),
                    axioms=[],
                    **ids,
                )
            )
        base = dict(actor=actor, tool=tool, role="verifier", outcome="success", snapshot=snapshot, **ids)
        operations.append(dict(id="base" + cid, action_kind="run_check", **base))
        for n in self.nodes:
            operations.append(
                dict(
                    id="op" + cid + n.id,
                    node_id=n.id,
                    action_kind="downstream",
                    exit_code=0,
                    argv=["lake", "env", "lean", "--stdin"],
                    stdin_hash=store.blob(self.targets[n.id]["check"].encode()),
                    caller_key=digest(n.id.encode()),
                    caller_output=dict(version=1, bytes=0, sha256=digest(b"")),
                    **base,
                )
            )
        links = [
            dict(workspace="w", **{k: op[k] for k in ("id", "actor", "action_kind")}) for op in operations
        ]
        if callable(self.invalid):
            self.invalid(self, receipts, operations, links)
        for name, rows in zip(proof.LOGS, [operations, receipts]):
            with (self.state / name).open("a") as stream:
                stream.writelines(json.dumps(x) + "\n" for x in rows)
        self.event("tool_call", actor, outcome="success", operations=links, duration_ms=elapsed, **args)
        return self.report()

    def step(self, force=False):
        self.s._partial_reviewed = False
        self.s._skip_delivery = False
        try:
            self.s._partial(force=force)
        except IdleHalt:
            assert not force
        except Halt:
            assert force
        else:
            raise AssertionError("expected an idle stop")
        return self.s._partial_reviewed
