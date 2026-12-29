"""Workspace collection operations against independent temporary journals."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import collections, commission, pilot_drafts
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import Journal, RunError, record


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

    def test_names_trim_invisible_edges_and_preserve_joined_letters(self):
        self.create("\u200b　示例项目\u200b ")
        self.assertEqual(self.snapshot["groups"][0]["name"], "示例项目")
        for invalid in ["\u200b", "\u200d\u200c", "示例项目\u200b", "示\u200b例项目"]:
            with self.assertRaises(RunError):
                self.create(invalid)
        for name in ["👨\u200d👧", "می\u200cروم"]:
            self.create(name)
            self.assertEqual(self.snapshot["groups"][-1]["name"], name)

    def test_new_collection_icon_preserves_existing_choices(self):
        self.create("Existing", icon="folder")
        self.create("Default")
        self.create("Custom", icon="tree")
        icons = [g["icon"] for g in collections.read(self.home)["groups"]]
        self.assertEqual(icons, ["folder", "collection", "tree"])
        self.assertEqual(collections.ICONS[0], "collection")

    def test_old_copies_require_matching_event_attribution_and_counters(self):
        group = self.create()
        meter = dict(tokens=120, api_cents=32)
        original = self.project("X", charged_turns=1, meter=meter)
        other = self.project("X", charged_turns=1, meter=meter)
        copy = self.project("X", charged_turns=1, meter=meter, duplicated_from=original, archived=True)
        for key in (original, copy, other):
            db = Journal.select(self.home, key)
            with db.connect(write=True) as conn:
                for kind, payload in (
                    ("model_request", {}),
                    ("token_usage", {"thread_id": "old", "total": 90}),
                    ("token_usage", {"thread_id": "old", "total": 120, "api_cents": 32}),
                ):
                    record(conn, kind, "manager", run_id=original if key == copy else key, **payload)
        self.update("move", moves=[dict(id=key, to=group) for key in (original, copy, other)])
        total = collections.overview(self.home)["group_usage"][group]
        self.assertEqual((total["turns"], total["tokens"], total["cents"]), (2, 240, 64))
        self.assertTrue(total["shared"])
        Journal.select(self.home, copy).event("model_request", "manager")
        uncertain = collections.overview(self.home)["group_usage"][group]
        self.assertTrue(uncertain["uncertain"])
        self.assertNotIn("tokens", uncertain)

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
        # Whitespace alone must not turn into an instruction to remove a project from its collection.
        with self.assertRaises(RunError):
            tools.card({**op, "moves": [dict(id=a, collection="\u200b ", reason="empty")]})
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
