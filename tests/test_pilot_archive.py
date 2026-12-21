"""Project archive previews use temporary journals, never a real assistant or proof."""

import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon_runtime import pilot
from tenon_runtime.project_actions import _action_locks, _update_project
from tenon_runtime.pilot_archive import propose
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import Journal, RunError, encode


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name).resolve()
        self.count = 0

    def project(self, state="paused", env="lean", paper="", **changes):
        j = Journal.new(self.home)
        config = dict(title="同题", request="证明 n ≤ n+2", input="problem", mode="economy", plan="plan.json")
        config.update(changes)
        if paper:
            (j.path / "input").mkdir()
            (j.path / "input/paper.tex").write_text(paper)
            config.update(document={"sha256": hashlib.sha256(paper.encode()).hexdigest()}, input="paper")
        j.init(SimpleNamespace(goal="goal"), "", config)
        (j.project / "main").mkdir(parents=True)
        (j.project / "main/lakefile.toml").write_text("name = 'Main'")
        (j.project / "main/lean-toolchain").write_text(env)
        (j.project / ".proof-project.json").write_text(encode(dict(plan="plan.json", workspaces=["main"])))
        (j.project / "plan.json").write_text(encode(dict(goals={})))
        self.count += 1
        with j.connect(write=True) as db:
            db.execute("UPDATE run SET state=?,created=?", (state, f"2026-01-{self.count:02}T00:00:00Z"))
        return j

    def preview(self, *ids, archived=True):
        card = PilotTools(self.home, "", [], "归档项目").card(
            dict(kind="archive_projects", ids=list(ids), archived=archived)
        )
        with pilot._store(self.home) as db:
            row = pilot._thread(db, "", "", create=True)
            pilot.drafts.save(db, row["id"], None, card, "归档预览")
            at = db.execute("SELECT MAX(id) FROM messages").fetchone()[0]
        self.confirm = dict(thread=row["id"], at=at, proposal=card["proposal"])
        return {r["id"]: r for r in card["params"]["rows"]}

    def apply(self, ids=None, undo=False, **kw):
        params = {**self.confirm, "action": "undo_archive" if undo else "confirm_archive", "ids": ids, **kw}
        return pilot.dispatch(self.home, params)["card"]

    def archived(self, project):
        with project.connect() as db:
            return json.loads(db.execute("SELECT config FROM run").fetchone()[0]).get("archived", False)

    def test_exact_only_excludes_experiments_and_keeps_verified_over_newest(self):
        early = self.project(state="completed")
        latest = self.project()
        favorite = self.project(favorite=True)
        active = self.project(state="preparing")
        mode, env = self.project(mode="fast"), self.project(env="other")
        paper = self.project(paper="different")
        name = self.project(request="另一个目标")
        old = self.project(archived=True)
        with (
            patch("tenon_runtime.pilot_archive._delivery", return_value={"accepted": True}),
            patch("tenon_runtime.pilot_archive.delivery_current", return_value=True),
        ):
            rows = self.preview()
        self.assertEqual({key for key, r in rows.items() if r["checked"]}, {latest.id})
        self.assertEqual(rows[early.id]["reason"], "保留已验收")
        self.assertEqual(rows[favorite.id]["reason"], "已收藏")
        self.assertTrue(rows[active.id]["disabled"])
        for trial in (env, mode, paper):
            self.assertEqual(rows[trial.id]["reason"], "不同试验")
        self.assertEqual(rows[name.id]["reason"], "仅同名")
        self.assertNotIn(old.id, rows)
        self.assertFalse(self.archived(latest))

    def test_cross_project_current_scope_and_large_inventory(self):
        # The assistant's keyword search page ends at 24. Grouping must see beyond it.
        earlier = self.project()
        for i in range(25):
            self.project(title=f"独立项目{i}", request=f"问题{i}")
        latest = self.project()
        rows = self.preview()
        self.assertTrue(rows[earlier.id]["checked"])
        card = propose(self.home, earlier.id, dict(ids=[], archived=True))
        self.assertFalse(any(r["checked"] for r in card["params"]["rows"]))
        self.assertEqual({r["id"] for r in card["params"]["rows"]}, {earlier.id, latest.id})

    def test_access_binding_subset_and_undo_only_this_batch(self):
        a, b, c = self.project(), self.project(), self.project()
        self.preview(a.id, b.id)
        for fields in ({"ids": [c.id]}, {"ids": []}, {"ids": [a.id], "proposal": "forged"}, {"undo": True}):
            with self.assertRaises(RunError):
                self.apply(**fields)
        pilot.dispatch(self.home, dict(action="settings", access="read"))
        with self.assertRaises(RunError):
            self.apply([a.id])
        pilot.dispatch(self.home, dict(action="settings", access="confirm"))
        result = self.apply([a.id, a.id])
        self.assertEqual(result["changed"], [a.id])
        self.assertEqual(result, self.apply([b.id]))
        self.assertTrue(self.archived(a))
        self.assertFalse(self.archived(b))
        _update_project(b, {"archived": True})
        undone = self.apply([b.id], undo=True)
        self.assertEqual(undone["restored"], [a.id])
        self.assertEqual(undone, self.apply(undo=True))
        self.assertFalse(self.archived(a))
        self.assertTrue(self.archived(b))
        self.preview(b.id, archived=False)
        self.assertEqual(self.apply([b.id])["changed"], [b.id])
        self.assertFalse(self.archived(b))

    def test_concurrent_changes_and_busy_rows_do_not_rollback_other_rows(self):
        a, b, c, d = (self.project() for _ in range(4))
        self.preview(a.id, b.id, c.id, d.id)
        _update_project(a, {"favorite": True})
        with b.connect(write=True) as db:
            db.execute("UPDATE run SET state='running'")
        with _action_locks[c.id]:
            result = self.apply([a.id, b.id, c.id, d.id])
        self.assertEqual(result["changed"], [d.id])
        self.assertEqual(set(result["errors"]), {a.id, b.id, c.id})
        _update_project(d, {"archived": False})
        _update_project(d, {"archived": True})
        self.assertIn(d.id, self.apply(undo=True)["undoErrors"])
        self.assertTrue(self.archived(d))

    def test_changed_keeper_or_attachment_cancels_selection(self):
        a = self.project(paper="same")
        b = self.project(paper="same")
        c = self.project(paper="same")
        rows = self.preview()
        self.assertTrue(rows[a.id]["checked"] and rows[b.id]["checked"])
        (a.path / "input/paper.tex").write_text("edited")
        self.assertIn(a.id, self.apply([a.id])["errors"])
        self.preview()
        _update_project(c, {"archived": True})
        self.assertIn(b.id, self.apply([b.id])["errors"])
        self.assertFalse(self.archived(b))

    def test_retries_are_explicit_and_cannot_expand_the_reviewed_subset(self):
        a, b, other = self.project(), self.project(), self.project()
        self.preview(a.id, b.id, other.id)
        with self.assertRaises(RunError):
            self.apply([other.id], retry=True)
        with _action_locks[a.id], _action_locks[b.id]:
            result = self.apply([a.id, b.id])
        self.assertFalse(result["applied"])
        self.assertEqual(result, self.apply([other.id]))
        with _action_locks[b.id]:
            partial = self.apply([other.id], retry=True)
        self.assertEqual(partial["changed"], [a.id])
        self.assertEqual(set(partial["errors"]), {b.id})
        with _action_locks[a.id]:
            saved = self.apply([other.id], retry=True)
        self.assertEqual(saved["changed"], [a.id, b.id])
        self.assertEqual(saved["errors"], {})
        self.assertFalse(self.archived(other))
        with _action_locks[a.id], _action_locks[b.id]:
            failed = self.apply(undo=True)
        self.assertFalse(failed["undone"])
        self.assertEqual(failed, self.apply(undo=True))
        with _action_locks[a.id]:
            partial = self.apply(undo=True, retry=True)
        self.assertEqual(partial["restored"], [b.id])
        self.assertEqual(set(partial["undoErrors"]), {a.id})
        _update_project(b, {"archived": True})
        restored = self.apply(undo=True, retry=True)
        self.assertEqual(restored["restored"], [b.id, a.id])
        self.assertTrue(restored["undone"])
        self.assertFalse(self.archived(a))
        self.assertTrue(self.archived(b))

    def test_partial_undo_blocks_forward_retry_and_respects_manual_changes(self):
        a, b = self.project(archived=True), self.project(archived=True)
        self.preview(a.id, b.id, archived=False)
        with _action_locks[b.id]:
            self.apply([a.id, b.id])
        with _action_locks[a.id]:
            failed = self.apply(undo=True)
        self.assertEqual(failed, self.apply(retry=True))
        self.assertTrue(self.archived(b))
        _update_project(a, {"archived": True})
        _update_project(a, {"archived": False})
        self.assertIn(a.id, self.apply(undo=True, retry=True)["undoErrors"])
        self.assertFalse(self.archived(a))
