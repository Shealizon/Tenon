"""The delivery projection never schedules or certifies a new proof."""

import json
import sqlite3
import unittest
from copy import deepcopy
from unittest.mock import patch

from tenon_runtime import monitor_data as md
from tenon_runtime.scope import delivery_fingerprint


class DeliveryStatusTests(unittest.TestCase):
    def setUp(self):
        self.epoch = "a" * 32
        neg = "b-refutation"
        header = "theorem opposite : ¬ False := by"
        self.targets = {neg: dict(decl="opposite", file="B.lean", refutes="b", header=header)}
        self.goals = {
            "root": dict(kind="group", children=["a", "b", neg]),
            "a": dict(statement="first", proof="w#a", proof_status="proved"),
            "b": dict(statement="second", proof_status="refuted", blocked="held"),
            neg: dict(proof="w#" + neg, **self.targets[neg]),
        }
        items = [
            dict(goal="a", statement="first", status="proved",
                 evidence=dict(proof="w#a", decl="first", file="A.lean")),
            dict(goal="b", statement="second", status="refuted",
                 evidence=dict(proof="w#" + neg, **self.targets[neg])),
        ]
        self.data = dict(id="sample", state="paused", items=items, counts=dict(proved=1, refuted=1),
                         accepted=False, all_proved=False, all_answered=True, delivery_epoch=self.epoch,
                         fingerprint=delivery_fingerprint(items, []))
        self.stamp = dict(staged=True, epoch=self.epoch, counts=self.data["counts"],
                          fingerprint=self.data["fingerprint"])
        self.row = dict(id="sample", state="paused", progress=dict(delivery_epoch=self.epoch))

    def status(self, *, current=True, stamp=True, **overrides):
        with patch.object(md, "_file", return_value=self.data):
            receipt = md._delivery(None, self.row, goals=self.goals, targets=self.targets)
        view = dict(state=self.row["state"], goals=self.goals, goal="root", integrity=None, delivery=receipt)
        view.update(overrides)
        return md._delivery_status(view, self.stamp if stamp else None, current)

    def test_published_mixed_delivery_preserves_nonacceptance(self):
        before = deepcopy((self.data, self.goals, self.row))
        self.assertEqual(self.status(), "refuted")
        self.assertEqual(before, (self.data, self.goals, self.row))

    def test_legacy_blocked_without_epoch_and_pure_negative(self):
        self.row.update(state="blocked", progress={})
        self.data.update(state="blocked")
        self.data.pop("delivery_epoch")
        self.assertEqual(self.status(stamp=False), "refuted")
        self.data["items"].pop(0)
        self.data["counts"] = {"refuted": 1}
        self.data["fingerprint"] = delivery_fingerprint(self.data["items"], [])
        self.assertEqual(self.status(stamp=False), "review")
        self.goals["root"]["children"].remove("a")
        self.assertEqual(self.status(stamp=False), "refuted")

    def test_boundary_cannot_be_replaced_by_note_or_counts(self):
        self.assertEqual(self.status(stamp=False), "review")
        self.stamp.update(staged=False)
        self.assertEqual(self.status(), "review")
        self.stamp.update(staged=True, fingerprint="other")
        self.assertEqual(self.status(), "review")
        self.data.update(note="ready", delivery_epoch="b" * 32)
        self.assertEqual(self.status(), "review")

    def test_boundary_is_from_same_stop(self):
        db = sqlite3.connect(":memory:")
        self.addCleanup(db.close)
        db.row_factory = sqlite3.Row
        db.execute("create table events(id integer primary key, kind, data)")
        db.execute("insert into events(kind,data) values('delivery_boundary',?)", (json.dumps(self.stamp),))
        self.assertEqual(md._delivery_boundary(db, self.row), self.stamp)
        self.row["progress"]["delivery_epoch"] = "b" * 32
        self.assertEqual(md._delivery_boundary(db, self.row), {})

    def test_drift_unverified_source_pending_decision_and_reuse(self):
        self.assertEqual(self.status(current=False), "review")
        self.assertEqual(self.status(reference_scope="refresh"), "review")
        self.assertEqual(self.status(decisions=[dict(state="pending")]), "review")
        self.assertEqual(self.status(integrity="changed"), "review")
        self.assertEqual(self.status(scope=dict(items=[dict(goal="a")])), "review")
        self.data["reuse_error"] = "missing input"
        self.assertEqual(self.status(), "review")
        del self.data["reuse_error"]
        self.goals["a"]["proof_status"] = "pending"
        self.assertEqual(self.status(), "review")
        self.goals["a"]["proof_status"] = "proved"
        self.targets["b-refutation"]["refutes"] = "a"
        self.assertEqual(self.status(), "review")

    def test_ordinary_pause_and_positive_completion(self):
        self.assertIsNone(self.status(stamp=False, delivery=None))
        self.assertIsNone(self.status(state="running"))
        self.assertEqual(self.status(state="completed", delivery=dict(accepted=True)), "accepted")
        self.assertEqual(self.status(state="completed", delivery=dict(accepted=True), integrity="changed"), "review")
