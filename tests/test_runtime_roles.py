"""Offline role checks with independent round journals. No model or Lean needed."""

from dataclasses import replace
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.portable import user_id
from tenon_runtime.roles import Actor, ROLES, TOOLS, Roles
from tenon_runtime.state import Journal, RunError


class RoleTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.db = self.new_run()
        self.roles = Roles(self.db)
        self.owner = self.roles.authenticate()

    def new_run(self, agents=3):
        db = Journal.new(self.home)
        db.init(SimpleNamespace(goal="target"), "source", {"max_agents": agents})
        return db

    def job(self, name, db=None, goal="target"):
        db = db or self.db
        db.assign([dict(agent=name, goal=goal, workspace="main", instruction="prove")])
        return db.pending()[-1]

    def test_existing_sessions_open_without_a_write_transaction(self):
        job = self.job("worker-1")
        connect = self.db.connect

        def read_only(*, write=False):
            self.assertFalse(write, "opening an initialized session requested a write lock")
            return connect()

        # A scheduler transaction already owns SQLite's single writer slot.
        with connect(write=True), patch.object(self.db, "connect", read_only):
            self.assertEqual(Roles(self.db).authenticate(), self.owner)
            self.assertEqual(Roles(self.db).internal(job["agent"], job).job_id, job["id"])

    def test_migrate_director_grants_once_preserving_paired_scopes(self):
        token = self.roles.register(self.owner, "client", "program")
        self.roles.grant(self.owner, "client", "manager", task="a", workspace="A")
        with self.db.connect(write=True) as db:
            db.executemany(
                "INSERT INTO role_grants VALUES ('client','director',?,?)", [("a", "A"), ("b", "B")]
            )
        with patch.object(self.db, "connect", wraps=self.db.connect) as connect:
            Roles(self.db)
            roles = Roles(self.db)
            actor = roles.authenticate("client", "director", token)
            self.assertEqual(roles.scopes(actor), [("a", "A"), ("b", "B")])
            self.assertEqual(sum(call.kwargs.get("write", False) for call in connect.call_args_list), 1)
        roles.revoke(self.owner, "client", "manager", task="b", workspace="B")
        self.assertEqual(Roles(self.db).scopes(actor), [("a", "A")])

    def test_creator_owns_legacy_runs_even_if_another_user_opens_first(self):
        db = self.new_run()
        with db.connect(write=True) as conn:
            conn.execute("DROP TABLE IF EXISTS role_grants")
            conn.execute("DROP TABLE IF EXISTS role_actors")
        with patch("tenon_runtime.roles.user_id", return_value=user_id() + 1):
            with self.assertRaises(RunError):
                Roles(db).authenticate()
            with self.assertRaises(RunError):
                self.roles.list(self.owner)
        roles = Roles(db)
        self.assertEqual(
            roles.list(roles.authenticate()),
            [
                {
                    "name": "local",
                    "kind": "human",
                    "grants": [{"role": "owner", "task": None, "workspace": None}],
                }
            ],
        )

    def test_doctor_is_internal_and_has_no_tools(self):
        actor = self.roles.internal("doctor:target")
        self.assertEqual(actor.role, "doctor")
        self.assertEqual(self.roles.scopes(actor), [("target", "")])
        self.assertEqual(self.roles.tools(actor), [])
        with self.assertRaises(RunError):
            self.roles.grant(self.owner, "local", "doctor")
        with self.assertRaises(RunError):
            self.roles.authenticate(role="doctor")
        with self.assertRaises(RunError):
            self.roles.register(self.owner, "doctor:target", "llm")
        with self.assertRaises(RunError):
            self.roles.authenticate("doctor:target", "manager", "untrusted")
        for tool in ("proof.edit", "plan.split", "verify.run", "verify.status"):
            with self.assertRaises(RunError):
                self.roles.authorize(actor, tool, task="target")

    def test_local_switches_roles_explicitly_and_does_not_accumulate_rights(self):
        roles, owner = self.roles, self.owner
        self.assertEqual((owner.name, owner.kind, owner.role), ("local", "human", "owner"))
        self.assertEqual(roles.scopes(owner), [("", "")])
        for role in ("prover", "director", "observer", "verifier"):
            with self.assertRaises(RunError):
                roles.authenticate(role=role)
        with self.assertRaises(RunError):
            roles.authorize(owner, "plan.split", task="a")
        roles.grant(owner, "local", "director")
        roles.grant(owner, "local", "prover", task="a")
        roles.grant(owner, "local", "observer")
        director, prover = roles.authenticate(role="director"), roles.authenticate(role="prover")
        roles.authorize(director, "plan.split", task="a")
        roles.authorize(prover, "proof.edit", task="a")
        roles.authorize(roles.authenticate(role="observer"), "task.context", task="a")
        for actor, tool in ((director, "proof.edit"), (prover, "plan.split"), (owner, "verify.run")):
            with self.assertRaises(RunError):
                roles.authorize(actor, tool, task="a")
        for actor in (director, prover, roles.internal("director"), roles.internal("system:verifier")):
            with self.assertRaises(RunError):
                roles.register(actor, "another", "human")
            with self.assertRaises(RunError):
                roles.grant(actor, "local", "prover", task="b")
            with self.assertRaises(RunError):
                roles.revoke(actor, "local", "director")
            with self.assertRaises(RunError):
                roles.list(actor)

    def test_external_authentication_is_bound_to_identity_and_round(self):
        roles, owner = self.roles, self.owner
        token = roles.register(owner, "client", "program")
        other = roles.register(owner, "colleague", "human")
        self.assertNotEqual(token, other)
        with self.assertRaises(RunError):
            roles.authenticate("client", "observer", token)
        roles.grant(owner, "client", "observer")
        actor = roles.authenticate("client", "observer", token)
        self.assertEqual(actor.kind, "program")
        for name, role, secret in (
            ("client", "observer", None),
            ("client", "observer", other),
            ("client", "director", token),
            ("client", "owner", token),
            (None, None, token),
            ("local", "owner", token),
        ):
            with self.assertRaises(RunError) as cm:
                roles.authenticate(name, role, secret)
            self.assertNotIn(token, str(cm.exception))
        self.assertNotIn(token, repr(actor))
        self.assertNotIn(token.encode(), self.db.database.read_bytes())
        self.assertNotIn(token, json.dumps([roles.list(owner), self.db.events()]))
        roles.authorize(actor, "log.query")
        fresh = Roles(self.new_run())
        local = fresh.authenticate()
        fresh.register(local, "client", "program")
        fresh.grant(local, "client", "observer")
        with self.assertRaises(RunError):
            fresh.authenticate("client", "observer", token)
        with self.assertRaises(RunError):
            fresh.authorize(actor, "log.query")
        with self.assertRaises(RunError):
            fresh.authorize(replace(actor, run_id=local.run_id), "log.query")

    def test_reserved_identities_and_forged_role_labels(self):
        roles, owner = self.roles, self.owner
        for name in (
            "local",
            "system:verifier",
            "director",
            "worker-1",
            "worker-999",
            "",
            "../x",
            "bad\nname",
        ):
            with self.assertRaises(RunError):
                roles.register(owner, name, "llm")
            with self.assertRaises(RunError):
                roles.authenticate(name, "director")
        for kind in ("assistant", "system"):
            with self.assertRaises(RunError):
                roles.register(owner, "bot", kind)
        roles.register(owner, "bot", "llm")
        with self.assertRaises(RunError):
            roles.register(owner, "bot", "llm")
        for role in ("owner", "verifier", "invalid"):
            with self.assertRaises(RunError):
                roles.grant(owner, "bot", role)
        with self.assertRaises(RunError):
            roles.grant(owner, "missing", "observer")
        for forged in (
            Actor("local", "human", "owner", owner.run_id),
            replace(roles.internal("director"), name="local", role="owner", kind="human"),
        ):
            with self.assertRaises(RunError):
                roles.grant(forged, "bot", "director")

    def test_paired_grants_rechecked_after_revocation(self):
        r, owner = self.roles, self.owner
        token = r.register(owner, "bot", "llm")
        for task, workspace in ((None, "A"), ("", None), ("*", "A"), ("a", "../A"), ("a", "/A"), ("a", "")):
            with self.assertRaises(RunError):
                r.grant(owner, "bot", "prover", task=task, workspace=workspace)
        r.grant(owner, "bot", "prover", task="a", workspace="A")
        r.grant(owner, "bot", "prover", task="b", workspace="B")
        bot = r.authenticate("bot", "prover", token)
        self.assertEqual(r.scopes(bot), [("a", "A"), ("b", "B")])
        for task, workspace in (("a", "B"), ("b", "A"), ("a", None), (None, "A"), (None, None)):
            with self.assertRaises(RunError):
                r.authorize(bot, "file.read", task=task, workspace=workspace)
            self.assertFalse(r.can_prove("bot", task, workspace))
        self.assertTrue(r.can_prove("bot", "a", "A"))
        self.assertTrue(r.tools(bot, task="a", workspace="A"))
        self.assertEqual(r.tools(bot, task="a", workspace="B"), [])
        r.authorize(bot, "proof.submit", task="a", workspace="A")
        # A separate CLI invocation changes the grants of this still-open session.
        Roles(self.db).revoke(owner, "bot", "prover", task="a", workspace="A")
        self.assertEqual(r.scopes(bot), [("b", "B")])
        self.assertFalse(r.can_prove("bot", "a", "A"))
        with self.assertRaises(RunError):
            r.authorize(bot, "proof.submit", task="a", workspace="A")
        r.authorize(bot, "proof.submit", task="b", workspace="B")
        r.revoke(owner, "bot", "prover", task="b", workspace="B")
        with self.assertRaises(RunError):
            r.scopes(bot)
        with self.assertRaises(RunError):
            r.tools(bot)
        with self.assertRaises(RunError):
            r.authenticate("bot", "prover", token)

    def test_director_and_observer_can_also_have_limited_scope(self):
        r = self.roles
        r.grant(self.owner, "local", "director", workspace="core")
        director = r.authenticate(role="director")
        self.assertEqual(r.scopes(director), [("", "core")])
        r.authorize(director, "task.assign", task="new", workspace="core")
        with self.assertRaises(RunError):
            r.authorize(director, "task.assign", task="new", workspace="other")
        r.grant(self.owner, "local", "observer", task="one")
        observer = r.authenticate(role="observer")
        self.assertEqual(r.scopes(observer), [("one", "")])
        r.authorize(observer, "plan.show", task="one")
        with self.assertRaises(RunError):
            r.authorize(observer, "plan.show")

    def test_builtin_workers_only_use_their_live_job(self):
        r = self.roles
        worker = "worker-1"
        job = self.job(worker)
        self.assertTrue(r.can_prove(worker, "target", "main"))
        self.assertTrue(r.can_prove("worker-2", "target", "main"))
        self.assertFalse(r.can_prove("director", "target", "main"))
        self.assertTrue(r.can_prove("worker-3", "target", "main"))
        self.assertFalse(r.can_prove("worker-4", "target", "main"))
        for name, row in (
            (worker, None),
            ("worker-2", job),
            (worker, dict(job, goal="wrong")),
            (worker, dict(job, id=999)),
            (worker, dict(job, run_id="other")),
            ("worker-4", self.job("worker-4")),
            ("director", self.job("director")),
        ):
            with self.assertRaises(RunError):
                r.internal(name, row)
        actor = r.internal(worker, job)
        self.assertEqual(r.scopes(actor), [("target", "main")])
        r.authorize(actor, "role.tools")
        for task, workspace in (("target", "other"), ("other", "main"), ("target", None)):
            with self.assertRaises(RunError):
                r.authorize(actor, "proof.edit", task=task, workspace=workspace)
        for state in ("assigned", "delivered", "applying"):
            self.db.job(job, state)
            r.authorize(actor, "proof.submit", task="target", workspace="main")
        self.db.job(job, "accepted")
        self.job(worker)
        with self.assertRaises(RunError):
            r.scopes(actor)
        with self.assertRaises(RunError):
            r.authorize(actor, "proof.submit", task="target", workspace="main")
        with self.assertRaises(RunError):
            r.internal(worker, job)

    def test_single_slot_director_switches_only_for_assigned_job(self):
        db = self.new_run(1)
        r = Roles(db)
        self.assertTrue(r.can_prove("director", "target", "main"))
        self.assertTrue(r.can_prove("worker-1", "target", "main"))
        job = self.job("director", db)
        actor = r.internal("director", job)
        self.assertEqual((actor.name, actor.role, actor.job_id), ("director", "prover", job["id"]))
        r.authorize(actor, "proof.submit", task="target", workspace="main")
        with self.assertRaises(RunError):
            r.authorize(actor, "task.assign", task="target", workspace="main")
        db.job(job, "released")
        with self.assertRaises(RunError):
            r.authorize(actor, "proof.submit", task="target", workspace="main")
        r.authorize(r.internal("director"), "task.assign", task="target", workspace="main")

    def test_catalogue_matches_authorizer(self):
        r = self.roles
        r.grant(self.owner, "local", "observer")
        actors = [
            self.owner,
            r.internal("director"),
            r.internal("worker-1", self.job("worker-1")),
            r.internal("system:verifier"),
            r.authenticate(role="observer"),
            r.internal("doctor:target"),
        ]
        self.assertEqual({a.role for a in actors}, set(ROLES))
        self.assertEqual(TOOLS["verify.run"].roles, ("verifier",))
        for actor in actors:
            public = json.loads(json.dumps(r.tools(actor)))
            self.assertEqual(
                {s["name"] for s in public}, {t.name for t in TOOLS.values() if actor.role in t.roles}
            )
            for name, spec in TOOLS.items():
                self.assertTrue(spec.description)
                if actor.role == "observer":
                    self.assertFalse(actor.role in spec.roles and spec.writes)
                if actor.role not in spec.roles:
                    with self.assertRaises(RunError):
                        r.authorize(actor, name, task="target", workspace="main")
                else:
                    self.assertIs(spec, r.authorize(actor, name, task="target", workspace="main"))
                    if spec.requires_task:
                        with self.assertRaises(RunError):
                            r.authorize(actor, name, workspace="main")
        with self.assertRaises(RunError):
            r.authorize(self.owner, "unknown.action")
