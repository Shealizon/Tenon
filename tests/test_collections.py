"""Workspace collection operations against independent temporary journals."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import collections, commission, pilot_drafts
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import Journal, RunError


class CollectionTests(unittest.TestCase):
    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.home = Path(root.name).resolve()
        self.snapshot = collections.dispatch(self.home, {"action": "list"})

    def test_examples_are_organizable_but_not_commission_suggestions(self):
        group = dict(id="example", name="Examples", description="", icon="folder", color="blue")
        state = dict(groups=[group], imports=dict(group="example", name="Examples"), members={})
        with patch.object(collections, "read", return_value=state):
            self.assertEqual(collections.context(self.home), {})
            self.assertEqual(collections.context(self.home, organize=True)["groups"][0]["id"], "example")
            group["name"] = "User collection"
            self.assertEqual(collections.context(self.home)["groups"][0]["id"], "example")

    def project(self, title, **changes):
        j = Journal.new(self.home)
        config = dict(title=title, request="A theorem on primes", mode="economy")
        config.update(changes)
        j.init(SimpleNamespace(goal="goal"), "", config)
        return j.id

    def update(self, action, **body):
        self.snapshot = collections.dispatch(
            self.home, dict(action=action, version=self.snapshot["version"], **body)
        )
        return self.snapshot

    def create(self, name="Number theory", **fields):
        return self.update("save", name=name, **fields)["groups"][-1]["id"]

    def test_organization_is_logical_and_exclusive(self):
        a, b = self.project("A", charged_turns=2, meter={"tokens": 500, "api_cents": 110}), self.project("B")
        first, second = self.create(), self.create("Logic")
        before = {p: p.read_bytes() for p in self.home.glob("runs/*/runtime.sqlite3")}
        self.update("move", moves=[dict(id=k, to=first) for k in (a, b)])
        self.assertEqual(self.snapshot["members"], {a: first, b: first})
        self.update("move", moves=[dict(id=a, to=second)])
        self.assertEqual(self.snapshot["members"], {a: second, b: first})
        self.update("dissolve", id=second)
        self.assertEqual(self.snapshot["members"], {b: first})
        self.assertEqual(collections.overview(self.home)["usage"][a]["tokens"], 500)
        self.assertEqual(before, {p: p.read_bytes() for p in self.home.glob("runs/*/runtime.sqlite3")})
        self.update("undo", undo=self.snapshot["undo"])
        self.assertEqual(self.snapshot["members"], {a: second, b: first})
        self.update("move", moves=[dict(id=a, to="")])
        self.assertNotIn(a, self.snapshot["members"])
        collections.forget(self.home, [a])
        self.assertNotIn("undo", collections.read(self.home))

    def test_clone_membership_reuses_source_group_and_preserves_unassigned(self):
        source, clone = self.project("Source"), self.project("Clone")
        group = self.create("Proofs")
        self.update("move", moves=[dict(id=source, to=group)])
        self.assertEqual(collections.clone_membership(self.home, source, clone), group)
        self.assertEqual(collections.read(self.home)["members"], {source: group, clone: group})
        self.assertEqual(collections.clone_membership(self.home, "0" * 32, "1" * 32), "")

    def test_malformed_stale_or_unowned_batches_never_partially_apply(self):
        a, b = self.project("A"), self.project("B")
        first = self.create()
        with self.assertRaises(RunError):
            self.create(" number THEORY  ")
        for changes in (
            [dict(id=a, to=first), dict(id=b, to="invalid")],
            [dict(id=a, to=first), dict(id="../fake", to="")],
            [dict(id=a, to=first), dict(id=a, to="")],
            [dict(id=a, to={})],
        ):
            with self.assertRaises(RunError):
                self.update("move", moves=changes)
        with (
            self.assertRaises(RunError),
            patch.object(collections.monitor, "_local_owner", return_value=False),
        ):
            self.update("move", moves=[dict(id=b, to=first)])
        with self.assertRaises(RunError):
            collections.dispatch(self.home, dict(action="save", version=0, name="Geometry"))
        with self.assertRaises(RunError):
            self.update("undo", undo="old")
        self.assertEqual(collections.dispatch(self.home, {"action": "list"}), self.snapshot)

    def test_pilot_excludes_archives_and_only_proposes(self):
        a = self.project("A")
        self.project("B", archived=True)
        b = self.project("Topological group")
        g = self.create(description="Primes")
        self.update("move", moves=[dict(id=a, to=g)])
        routine = PilotTools(self.home, "", [], "New task").context([], fresh=True)
        self.assertFalse(routine["collections"]["projects"])
        self.assertEqual(routine["collections"]["groups"][0]["examples"], ["A"])
        tools = PilotTools(self.home, "", [], "整理项目集")
        details = tools.context([], fresh=True)["collections"]
        self.assertEqual({p["id"] for p in details["projects"]}, {a, b})
        op = dict(
            kind="organize_collections",
            create=[dict(name="Groups", description="Group theory")],
            moves=[dict(id=b, collection="Groups", reason="Topology")],
        )
        with self.assertRaises(RunError):
            PilotTools(self.home, "", [], "organize projects", {"access": "read"}).card(op)
        params = tools.card(op)["params"]
        self.assertEqual(collections.read(self.home)["members"], {a: g})
        self.update("move", moves=params["moves"], create=params["create"])
        self.assertEqual(self.snapshot["members"][b], self.snapshot["groups"][-1]["id"])
        self.update("undo", undo=self.snapshot["undo"])
        self.assertEqual(self.snapshot["members"], {a: g})
        self.assertEqual(len(self.snapshot["groups"]), 1)

    def test_commission_preserves_user_choice_and_creates_only_once(self):
        first = self.create()
        op = dict(
            kind="create",
            title="Primes",
            value="Infinitely many primes",
            mode="economy",
            max_agents=2,
            environment="basic",
            strategy="auto",
            models=[],
            attachments=None,
            collection=first,
        )
        card = pilot_drafts.propose(self.home, "", op, {}, None, [])
        self.assertEqual(card["collection_name"], "Number theory")
        self.assertEqual(card["params"]["collection"], first)
        keep = pilot_drafts.propose(self.home, "", dict(op, collection=None), {}, card, [])
        self.assertEqual(keep["params"]["collection"], first)
        clear = pilot_drafts.propose(self.home, "", dict(op, collection=""), {}, card, [])
        self.assertEqual(clear["params"]["collection"], "")
        data = dict(card["params"], request_id="a_collection_submission")
        with patch.object(commission.background, "spawn") as launch:
            with self.assertRaises(RunError):
                commission.create(self.home, dict(data, collection="missing"), start=True)
            launch.assert_not_called()
            key = commission.create(self.home, data, start=True)["id"]
            self.assertEqual(collections.read(self.home)["members"], {key: first})
            self.assertEqual(commission.create(self.home, data, start=True)["id"], key)
            launch.assert_called_once()
