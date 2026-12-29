"""Read-only binding and transaction checks on synthetic, completed runs."""

from contextlib import closing
import json
import sqlite3
import unittest
from unittest.mock import patch

from tenon.kernel_gate import revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.store import Store
from tenon_runtime import graph_evidence, monitor_library, workspace
from tenon_runtime.state import RunError

if __package__:
    from . import test_graph_evidence as fixtures
else:
    import test_graph_evidence as fixtures


class BindingReadTests(unittest.TestCase):
    def setUp(self):
        self.t = t = fixtures.LiveGraphTests()
        t.setUp()
        self.addCleanup(t.doCleanups)
        t.receipt("final")
        with closing(sqlite3.connect(t.folder / "runtime.sqlite3")) as db:
            db.execute("UPDATE run SET state='completed'")
            for i, goal in enumerate(("unit", "top"), 1):
                db.execute(
                    "INSERT INTO jobs(id,agent,goal,workspace,instruction,state,updated) "
                    "VALUES(?, 'prover', ?, 'main', 'fixture', 'accepted', 'now')",
                    (i, goal),
                )
            db.commit()
        self.delivery = t.folder / "delivery.json"
        self.delivery.write_text(
            json.dumps(
                dict(
                    id=t.rid,
                    state="completed",
                    accepted=True,
                    counts={"proved": 1},
                    items=[dict(goal="top", statement="True", status="proved")],
                )
            )
        )
        self.catalog = monitor_library.Library(t.home)
        self.plan = t.project.plan
        self.original = self.plan.read_bytes()

    def edit(self, **changes):
        plan = json.loads(self.original)
        goal = plan["goals"]["unit"]
        for name, value in changes.items():
            if value is None:
                del goal[name]
            else:
                goal[name] = value
        self.plan.write_text(json.dumps(plan))

    def check(self, expected, *, previous=False, all_nodes=True):
        t = self.t
        allowed = expected == "accepted"
        view = t.read()
        self.assertIs(view["goals"]["top"]["proof_current"], allowed)
        self.assertEqual(view["goals"]["top"]["proof_status"], "proved" if allowed else "pending")
        blocks = self.catalog.read(t.rid)["blocks"]
        for block in blocks:
            key = block["name"].split(".")[-1]
            if key != "top" and not all_nodes:
                continue
            status = "verified" if allowed and key == "middle" else expected
            for item in (block, self.catalog.read(t.rid, block["id"])):
                self.assertEqual(item["status"], status, key)
                self.assertEqual(item.get("evidence_scope"), "committed_before_verify" if previous else None)
            if key in ("unit", "top"):
                if allowed:
                    self.assertEqual(
                        workspace.accepted_proof(t.home, t.rid, key)["code"],
                        (t.root / (key + ".lean")).read_text(),
                    )
                else:
                    with self.assertRaisesRegex(RunError, "没有可读取的已验收证明"):
                        workspace.accepted_proof(t.home, t.rid, key)
        self.assertTrue(any(b["name"] == "Example.top" for b in blocks))
        return view

    def test_plan_identity_and_recovery_leave_history_intact(self):
        t = self.t
        history = [self.delivery, t.audit, t.operations, t.src]
        saved = [p.read_bytes() for p in history]
        self.check("accepted")
        for changes in (
            dict(statement="False"),
            dict(statement=None),
            dict(source="other"),
            dict(kind="definition"),
            dict(kind="group"),
            dict(kind="unknown"),
            dict(proof=None),
            dict(proof="main#missing"),
            dict(proof="main#middle"),
        ):
            with self.subTest(**changes):
                self.edit(**changes)
                self.check("draft")
        self.plan.write_bytes(self.original)
        self.check("accepted")
        self.assertEqual([p.read_bytes() for p in history], saved)

    def test_registered_target_cannot_change_its_binding(self):
        t = self.t
        original = t.project.targets["unit"]
        for changes in (dict(workspace="other"), dict(file="middle.lean"), dict(decl="Example.middle")):
            with self.subTest(**changes):
                t.project.targets["unit"] = {**original, **changes}
                t.project._save()
                self.check("draft")
        t.project.targets["unit"] = original
        t.project._save()
        self.check("accepted")
        plan = json.loads(self.original)
        plan["goals"]["alias"] = dict(statement="True", proof="main#unit")
        self.plan.write_text(json.dumps(plan))
        self.check("draft")

    def test_real_calls_without_plan_or_declared_edges(self):
        t = self.t
        _, nodes = t.store.load()
        for node in nodes:
            node.depends_on = []
        t.store.save_nodes(nodes, "fixture", "no declared edges")
        t.receipt("actual")
        uses = {"top": ["middle"], "middle": ["unit"], "unit": []}
        rows = list(map(json.loads, t.audit.read_bytes().splitlines()))
        for row in rows:
            if row["call_id"] == "actual":
                row["direct_refs"] = uses[row["node_id"]]
        t.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
        data = json.loads(self.original)
        data["goals"]["top"]["children"] = []
        for statement, expected in (("True", "accepted"), ("False", "draft")):
            data["goals"]["unit"]["statement"] = statement
            self.plan.write_text(json.dumps(data))
            self.assertNotIn("unit", self.check(expected)["goals"])
        del data["goals"]["unit"]
        self.plan.write_text(json.dumps(data))
        self.check("draft")

    def test_external_premise_and_workspace_source(self):
        t = self.t
        root = t.project.root / "dep"
        root.mkdir()
        (root / "Fact.lean").write_text("theorem Dep.fact : True := True.intro\n")
        store = Store(root, "system:verifier", trace=dict(t.store.trace, call_id="external"))
        node = Node(
            "fact",
            "theorem",
            "Fact",
            None,
            [],
            "True",
            "Fact.lean",
            "Dep.fact",
            status="fully_verified",
            header_hash="b" * 64,
        )
        store.init(Workspace("dep", "Dep", ".", "fact", source="fixture"), [node])
        store.append(
            "verifications",
            VerificationRecord(
                "fact",
                "lean_kernel",
                revision(store),
                "a" * 64,
                True,
                False,
                [],
                "'Dep.fact' checked",
                direct_refs=[],
            ),
        )
        store.log("run_check", "", "", channel="lake")
        t.project.workspaces.append("dep")
        t.project._save()
        plan = json.loads(self.original)
        plan["goals"]["top"]["children"].append("outside")
        # A carried plan can name a node differently and has no generated target.
        plan["goals"]["outside"] = dict(kind="leaf", statement="True", proof="dep#fact", source="fixture")
        self.plan.write_text(json.dumps(plan))
        rows = list(map(json.loads, t.audit.read_bytes().splitlines()))
        for row in rows:
            if row["node_id"] == "middle":
                row["external_refs"] = {"Dep.fact": "b" * 64}
        t.audit.write_bytes(b"".join(json.dumps(r).encode() + b"\n" for r in rows))
        self.check("accepted", all_nodes=False)
        for change in (dict(source="other"), dict(statement="False"), dict(proof="dep#missing")):
            with self.subTest(**change):
                data = json.loads(self.plan.read_bytes())
                data["goals"]["outside"].update(change)
                self.plan.write_text(json.dumps(data))
                self.check("draft", all_nodes=False)
                result = {b["name"]: b["status"] for b in self.catalog.read(t.rid)["blocks"]}
                self.assertEqual(result["Example.middle"], "draft")
                self.assertEqual(result["Example.unit"], "accepted")
                self.plan.write_text(json.dumps(plan))
        self.check("accepted", all_nodes=False)

    def test_only_committed_files_survive_pure_verify(self):
        t = self.t
        self.check("accepted")
        with self.assertRaisesRegex(ValueError, "undo"), t.project._transaction("main"):
            t.receipt("bad", False)
            view = self.check("verified", previous=True)
            self.assertEqual(view["integrity"], "changed")
            self.assertIsNone(view["delivery"])
            self.edit(statement="False")
            self.check("draft")
            raise ValueError("undo")
        self.check("accepted")
        with t.project._transaction("main"):
            t.receipt("committed-failure", False)
        self.check("draft")
        with t.project._transaction("main"):
            t.receipt("repair")
            self.check("draft")
        self.check("accepted")

    def test_in_place_change_during_each_read(self):
        t = self.t
        for module, name, kind in (
            (workspace, "_catalog_evidence", "export"),
            (monitor_library, "_catalog_evidence", "catalog"),
            (graph_evidence, "_receipts", "graph"),
        ):
            with self.subTest(kind=kind):
                self.plan.write_bytes(self.original)
                original = getattr(module, name)

                def interleave(*args, **kwargs):
                    result = original(*args, **kwargs)
                    if self.plan.read_bytes() == self.original:
                        self.edit(statement="False")
                    return result

                with patch.object(module, name, interleave):
                    if kind == "export":
                        with self.assertRaises(RunError):
                            workspace.accepted_proof(t.home, t.rid, "top")
                    elif kind == "catalog":
                        self.assertTrue(
                            all(b["status"] == "draft" for b in self.catalog.read(t.rid)["blocks"])
                        )
                    else:
                        self.assertIs(t.read()["goals"]["top"]["proof_current"], False)
        self.plan.write_bytes(self.original)
        self.check("accepted")
