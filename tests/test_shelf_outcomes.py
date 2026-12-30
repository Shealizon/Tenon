"""Workspace metadata and synthetic receipt checks, without project execution."""

from contextlib import closing
from copy import deepcopy
import json
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import collections as cl, monitor_data as md, monitor_library, graph, scope
from tenon_runtime.state import RunError


class CollectionOrderTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.view = cl.dispatch(self.home, {"action": "list"})
        for name in ("A", "B", "C"):
            self.save("save", name=name)
        self.ids = [g["id"] for g in self.view["groups"]]

    def save(self, action, **fields):
        self.view = cl.dispatch(self.home, dict(action=action, version=self.view["version"], **fields))
        return self.view

    def test_order_is_separate_and_survives_read_rename_insert_and_dissolve(self):
        order = self.ids[::-1]
        self.save("sort", sort="custom", order=order)
        self.assertEqual(cl.dispatch(self.home, dict(action="list")), self.view)
        self.assertEqual([g["id"] for g in self.view["groups"]], self.ids)
        self.save("sort", sort="name")
        self.save("save", id=self.ids[1], name="Renamed")
        self.save("save", name="D")
        new = self.view["groups"][-1]["id"]
        self.save("sort", sort="custom")
        self.assertEqual(self.view["order"], order + [new])
        self.save("dissolve", id=self.ids[1])
        self.assertEqual(self.view["order"], [order[0], order[2], new])
        self.save("undo", undo=self.view["undo"])
        self.assertEqual(self.view["order"], order + [new])
        self.assertEqual(self.view["members"], {})

    def test_virtual_position_roundtrip(self):
        self.assertEqual(self.view["unassigned_at"], 3)
        self.save("sort", sort="custom", order=self.ids, unassigned_at=1)
        self.assertEqual(cl.dispatch(self.home, {"action": "list"})["unassigned_at"], 1)
        self.save("sort", sort="name")
        self.save("sort", sort="custom")
        self.save("dissolve", id=self.ids[0])
        self.assertEqual(self.view["unassigned_at"], 0)
        self.save("undo", undo=self.view["undo"])
        self.assertEqual(self.view["unassigned_at"], 1)
        self.save("save", name="D")
        self.assertEqual(self.view["unassigned_at"], 1)
        ids = self.view["order"]
        for at in [-1, True, 5, None, 1.1]:
            with self.assertRaises(RunError):
                self.save("sort", sort="custom", order=ids, unassigned_at=at)
        self.save("sort", sort="custom", order=ids, unassigned_at=4)
        self.save("undo", undo=self.view["undo"])
        self.assertEqual(self.view["unassigned_at"], 1)
        self.assertEqual(self.view["members"], {})

    def test_invalid_and_stale_order_cannot_write(self):
        path = self.home / "collections.json"
        before = path.read_bytes()
        for ids in (self.ids[:2], self.ids + self.ids, [self.ids[1]] * 3, ["", *self.ids[:2]], [None] * 3):
            with self.assertRaises(RunError):
                self.save("sort", sort="custom", order=ids)
        with self.assertRaises(RunError):
            cl.dispatch(self.home, dict(action="sort", version=0, sort="custom", order=self.ids))
        with self.assertRaises(RunError):
            self.save("sort", sort="invalid")
        self.assertEqual(path.read_bytes(), before)

    def test_sort_only_retains_undo_and_reorder_restores_mode(self):
        self.save("sort", sort="size")
        self.save("sort", sort="custom", order=self.ids[::-1])
        token = self.view["undo"]
        self.save("sort", sort="recent")
        self.save("undo", undo=token)
        self.assertEqual((self.view["sort"], self.view["order"]), ("size", self.ids))


class TargetSummaryTests(unittest.TestCase):
    def setUp(self):
        self.row = dict(id="sample", state="blocked", goal="root", progress={})
        self.goals = dict(
            root=dict(kind="group", children=["a", "b"]),
            a=dict(proof="w#a", statement="first"),
            b=dict(statement="second"),
        )
        self.goals["b-refutation"] = dict(proof="w#b-refutation", refutes="b")
        self.items = [
            dict(
                goal="a",
                status="proved",
                statement="first",
                evidence=dict(proof="w#a", decl="a", file="A.lean"),
            ),
            dict(
                goal="b",
                status="refuted",
                statement="second",
                evidence=dict(proof="w#b-refutation", decl="b", file="B.lean", header="neg", refutes="b"),
            ),
        ]
        self.targets = {"b-refutation": self.items[1]["evidence"]}
        self.valid = {"a", "b-refutation"}
        self.report = dict(
            state="blocked",
            id="sample",
            counts={"proved": 1, "refuted": 1},
            items=self.items,
            accepted=False,
            all_answered=True,
            all_proved=False,
        )
        self.source_current = True

    def read(self, pending=False):
        self.report["fingerprint"] = scope.delivery_fingerprint(self.items, [])

        def read_file(folder, name):
            if name == "delivery.json":
                return self.report
            return dict(targets=self.targets)

        def read_goals(*args, originals):
            originals.update(deepcopy(self.goals))
            return deepcopy(self.goals)

        with (
            closing(sqlite3.connect(":memory:")) as db,
            patch.object(md, "_file", read_file),
            patch.object(md, "_goals", read_goals),
            patch.object(monitor_library, "_binding_stamp", return_value="same"),
            patch.object(monitor_library, "delivery_current", return_value=self.source_current),
            patch.object(graph, "_live", return_value=(self.valid, {}, {})),
            patch.object(scope, "recorded_negation", return_value=True),
        ):
            db.executescript(
                "create table decisions(state text); create table events(id integer,kind text,data text);"
            )
            if pending:
                db.execute("insert into decisions values ('pending')")
            result = md._catalog_outcome(Path("synthetic"), db, self.row, {})
            self.assertNotIn("statement", json.dumps(result))
            return result

    def test_verified_result_vs_missing_dependency(self):
        self.assertEqual(self.read(), {"total": 2, "counts": self.report["counts"]})
        self.assertEqual(self.read(True), {"review": True})
        self.valid.remove("b-refutation")
        self.assertEqual(self.read(), {"review": True})
        self.valid.add("b-refutation")
        self.source_current = False
        self.assertEqual(self.read(), {"review": True})

    def test_saved_counts_cannot_override_target_status(self):
        self.report.update(counts={"blocked": 1, "refuted": 1}, all_answered=False)
        self.assertEqual(self.read(), {"review": True})
        self.items[0]["status"] = "blocked"
        self.items[1]["goal"] = "a"
        self.assertEqual(self.read(), {"review": True})

    def test_partial_and_budget(self):
        self.items[0]["status"] = "blocked"
        self.report.update(counts={"blocked": 1, "refuted": 1}, all_answered=False)
        self.assertEqual(self.read()["counts"]["blocked"], 1)
        self.row["detail"] = "本轮已用完 5 轮响应"
        self.assertIsNone(self.read())

    def test_accepted_and_stale(self):
        self.items.pop()
        self.goals["root"]["children"] = ["a"]
        self.report.update(state="completed", accepted=True, all_proved=True, counts={"proved": 1})
        self.row.update(state="completed")
        self.assertEqual(self.read()["counts"], {"proved": 1})
        self.valid.clear()
        self.assertEqual(self.read(), {"review": True})
