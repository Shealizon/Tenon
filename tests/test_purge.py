"""Purge operations only touch a temporary, locally owned proof workspace."""

import base64
import os
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon.portable import mount_directory
from tenon_runtime import feedback, pilot, pilot_images, purge_queue
from tenon_runtime.purge import Purge
from tenon_runtime.state import Journal, RunError, encode, now


class PurgeTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.temp = Path(temp.name).resolve()
        self.home = self.temp / "home"
        self.purge = Purge(self.home, background=False)

    def project(self, *, archived=False, state="paused", external=False):
        location = self.temp / "custom" if external else None
        if location:
            location.mkdir()
        run = Journal.new(self.home, location=location)
        run.init(SimpleNamespace(goal="A"), "Main.lean", {"title": "Lemma", "archived": archived})
        run.register_location()
        run.project.mkdir()
        with run.connect(write=True) as db:
            db.execute("UPDATE run SET state=?", (state,))
        return run

    def chat(self, run="", *, archived=True, busy=False, images=()):
        with pilot._store(self.home) as db:
            key = pilot._thread(db, run, "", create=True, title="Lemma")["id"]
            db.execute(
                "UPDATE threads SET archived=?,pending=? WHERE id=?",
                (archived, "working" if busy else None, key),
            )
            db.execute(
                "INSERT INTO messages(thread,time,role,text,names) VALUES(?,?,'user','Proof',?)",
                (key, now(), encode(images)),
            )
            db.execute(
                "INSERT INTO usage(thread,started,model,tokens,session) VALUES(?,?,'test',10,'private')",
                (key, now()),
            )
            return key

    def keys(self, table="threads"):
        with pilot._store(self.home) as db:
            return {row[0] for row in db.execute("SELECT id FROM " + table)}

    def preview(self, key=None, **fields):
        scope = {"id": key} if key else {"allArchived": True}
        return self.purge.dispatch(
            dict(action="preview", kind="chat" if "run" in fields else "project", **scope, **fields)
        )

    def confirm(self, plan, **fields):
        return self.purge.dispatch(dict(action="confirm", token=plan["token"], **fields))

    def test_token_is_single_use_server_bound_and_cancelable(self):
        run = self.project()
        plan = self.preview(run.id)
        self.assertTrue(run.database.exists())
        with self.assertRaises(RunError):
            Purge(self.home).dispatch(dict(action="confirm", token=plan["token"]))
        with self.assertRaises(RunError):
            self.confirm(plan, id=run.id)
        self.purge.dispatch(dict(action="cancel", token=plan["token"]))
        with self.assertRaises(RunError):
            self.confirm(plan)
        plan = self.preview(run.id)
        with patch("tenon_runtime.purge.time.monotonic", return_value=10**20):
            with self.assertRaises(RunError):
                self.confirm(plan)
        self.assertTrue(run.database.exists())
        plan = self.preview(run.id)
        self.assertEqual(self.confirm(plan)["projects"], [run.id])
        with self.assertRaises(RunError):
            self.confirm(plan)

    def test_clear_only_snapshotted_archived_and_idle_projects(self):
        ordinary = self.project()
        busy = self.project(archived=True, state="running")
        locked = self.project(archived=True)
        pending = self.project(archived=True)
        removable = self.project(archived=True)
        stay = self.chat(pending.id, busy=True)
        linked = self.chat(removable.id, archived=False)
        home = self.chat()
        extra = self.temp / "original.tex"
        extra.write_text("untouched")
        if os.name == "nt":
            os.link(extra, removable.path / "external")
        else:
            (removable.path / "external").symlink_to(extra)
        mount_directory(ordinary.project, removable.project / "papers")
        kept = ordinary.project / "keep.lean"
        kept.write_text("untouched")
        with locked.lock():
            plan = self.preview()
        self.assertEqual([t["id"] for t in plan["items"]], [removable.id])
        self.assertEqual(plan["items"][0]["chats"], 1)
        self.assertEqual(len(plan["skipped"]), 3)
        new = self.project(archived=True)
        self.assertEqual(self.confirm(plan)["threads"], [linked])
        self.assertEqual(self.keys(), {home, stay})
        self.assertFalse(removable.path.exists())
        for run in (ordinary, busy, locked, pending, new):
            self.assertTrue(run.database.exists())
            self.assertTrue(run.project.is_dir())
        self.assertEqual(extra.read_text(), "untouched")
        self.assertEqual(kept.read_text(), "untouched")
        self.assertEqual(self.purge.cleanup.status()["jobs"], [])

    def test_collection_cleanup_keeps_group_and_other_projects(self):
        from tenon_runtime import collections

        remove, keep = self.project(archived=True), self.project()
        group = collections.dispatch(self.home, dict(action="save", name="Research", version=0))["groups"][0]
        for project in (remove, keep):
            collections.attach(self.home, project.id, group["id"])
        self.confirm(self.preview())
        items = collections.read(self.home)
        self.assertEqual(items["members"], {keep.id: group["id"]})
        self.assertEqual(items["groups"], [group])

    def test_confirmation_rechecks_ownership_and_never_follows_storage_links(self):
        run = self.project()
        plan = self.preview(run.id)
        with patch("tenon_runtime.purge._local_owner", return_value=False), self.assertRaises(RunError):
            self.confirm(plan)
        plan = self.preview(run.id)
        original = self.temp / "original"
        original.write_text("private")
        if os.name == "nt":
            os.link(original, run.path / "owner.lock")
        else:
            (run.path / "owner.lock").symlink_to(original)
        with self.assertRaises(RunError):
            self.confirm(plan)
        self.assertEqual(original.read_text(), "private")
        self.assertTrue(run.database.is_file())

    def test_project_delete_rechecks_newly_linked_chats(self):
        run = self.project()
        plan = self.preview(run.id)
        key = self.chat(run.id, archived=False)
        with self.assertRaises(RunError):
            self.confirm(plan)
        self.assertIn(key, self.keys())
        self.assertTrue(run.database.is_file())

    def test_custom_folder_survives_as_does_all_user_content(self):
        run = self.project(external=True)
        personal = run.project / "original.lean"
        personal.write_text("#check Nat")
        self.chat(run.id)
        plan = self.preview(run.id)
        self.assertTrue(plan["items"][0]["external"])
        self.confirm(plan)
        self.assertEqual(personal.read_text(), "#check Nat")
        self.assertTrue(run.database.exists())
        self.assertFalse((self.home / "runs" / (run.id + ".location")).exists())
        self.assertFalse(self.keys())

    def test_change_or_interrupted_sql_transaction_rolls_back_entire_batch(self):
        runs = [self.project(archived=True) for _ in range(2)]
        key = self.chat(runs[0].id)
        plan = self.preview()
        changed = next(run for run in runs if run.id == plan["items"][-1]["id"])
        with changed.connect(write=True) as db:
            db.execute("UPDATE run SET config='{}'")
        with self.assertRaises(RunError):
            self.confirm(plan)
        with patch("tenon_runtime.purge._remove_threads", side_effect=sqlite3.OperationalError("busy")):
            with self.assertRaises(sqlite3.OperationalError):
                self.confirm(self.preview())
        self.assertEqual(self.keys(), {key})
        self.assertTrue(all(r.database.exists() for r in runs))
        self.assertFalse(list((self.home / "runs").glob(".tenon-delete-*")))

    @unittest.skipUnless(os.name == "nt", "Windows directory sharing")
    def test_open_file_rolls_back_batch_and_allows_new_preview(self):
        runs = [self.project() for _ in range(5)]
        chat = self.chat(runs[0].id)
        request = dict(action="preview", kind="project", ids=[r.id for r in runs])
        preview = self.purge.dispatch(request)
        with runs[-1].database.open("rb"), self.assertRaisesRegex(RunError, "占用"):
            self.confirm(preview)
        self.assertTrue(all(r.database.exists() for r in runs))
        self.assertIn(chat, self.keys())
        self.assertFalse(list((self.home / "runs").glob(".tenon-delete-*")))
        self.confirm(self.purge.dispatch(request))
        self.assertFalse(any(r.path.exists() for r in runs))
        self.assertNotIn(chat, self.keys())
        self.assertFalse(self.purge.cleanup.status()["jobs"])

    @unittest.skipUnless(os.name == "nt", "Windows closes the reader before rename")
    def test_change_during_rename_is_rechecked_before_commit(self):
        run = self.project()
        preview = self.preview(run.id)
        stage = purge_queue._Moves.stage

        def change(moves, path, expected):
            with run.connect(write=True) as db:
                db.execute("UPDATE run SET config='{}'")
            return stage(moves, path, expected)

        with patch.object(purge_queue._Moves, "stage", change), self.assertRaisesRegex(RunError, "已更改"):
            self.confirm(preview)
        self.assertTrue(run.database.is_file())
        self.assertEqual(run.info()["config"], {})
        self.assertFalse(self.purge.cleanup.status()["jobs"])

    def test_replaced_registration_live_owner_and_untrusted_targets(self):
        run = self.project()
        plan = self.preview(run.id)
        with run.lock(), self.assertRaises(RunError):
            self.confirm(plan)
        plan = self.preview(run.id)
        external = self.temp / "new"
        run.path.rename(external)
        mount_directory(external, run.path)
        with self.assertRaises(RunError):
            self.confirm(plan)
        self.assertTrue((external / "runtime.sqlite3").exists())
        for key in ["../escape", str(external), "example-demo", "foreign"]:
            with self.assertRaises(RunError):
                self.preview(key)
        with self.assertRaises(RunError):
            self.purge.dispatch(dict(action="preview", kind="project", allArchived=1))
        self.assertEqual(self.preview()["items"], [])

    def test_chat_archive_is_scoped_and_usage_counts_survive(self):
        run = self.project()
        other = self.chat(run.id)
        pending = self.chat(busy=True)
        regular = self.chat(archived=False)
        old = self.chat()
        for key in (other, regular):
            with self.assertRaises(RunError):
                self.preview(key, run="")
        plan = self.preview(run="")
        self.assertEqual([item["id"] for item in plan["skipped"]], [pending])
        self.assertEqual(self.confirm(plan)["threads"], [old])
        self.assertEqual(self.keys(), {other, pending, regular})
        self.assertTrue(run.project.is_dir())
        with pilot._store(self.home) as db:
            self.assertFalse(db.execute("SELECT * FROM messages WHERE thread=?", (old,)).fetchall())
            self.assertEqual(db.execute("SELECT SUM(tokens) FROM usage").fetchone()[0], 40)
            self.assertEqual(
                db.execute("SELECT COUNT(*) FROM usage WHERE thread='' AND session IS NULL").fetchone()[0], 1
            )

    def test_chat_message_and_project_membership_rechecked(self):
        run = self.project()
        thread = self.chat(run.id)
        for change in [
            "UPDATE threads SET title='New lemma'",
            "UPDATE threads SET pending='active'",
        ]:
            plan = self.preview(thread, run=run.id)
            with pilot._store(self.home) as db:
                db.execute(change)
            with self.assertRaises(RunError):
                self.confirm(plan)
        self.assertIn(thread, self.keys())

    def test_legacy_import_is_not_resurrected(self):
        run = self.project()
        with run.connect(write=True) as db:
            db.execute("INSERT INTO messages(time,text) VALUES(?,?)", (now(), "original"))
        with pilot._store(self.home) as db:
            pilot._legacy(self.home, db, run.id)
            db.execute("UPDATE threads SET archived=1")
        self.confirm(self.preview(run=run.id))
        with pilot._store(self.home) as db:
            pilot._legacy(self.home, db, run.id)
        self.assertFalse(self.keys())
        self.assertTrue(run.rows("SELECT * FROM messages"))

    def test_image_references_in_other_chats_and_feedback_keep_file_alive(self):
        with pilot._store(self.home):
            data = base64.b64encode(b"mock png").decode()
            with patch.object(pilot_images, "_png", return_value=base64.b64decode(data)):
                refs = pilot_images.attach(self.home, {"images": [data]})
        digest = refs[0]["image"]
        path = self.home / "pilot" / "images" / (digest + ".png")
        first = self.chat(images=refs)
        second = self.chat(images=refs)
        self.confirm(self.preview(first, run=""))
        self.assertTrue(path.exists())
        with feedback._store(self.home, write=True) as db:
            db.execute("INSERT INTO images VALUES(1,?)", (digest,))
        self.confirm(self.preview(second, run=""))
        self.assertTrue(path.exists())
        with feedback._store(self.home, write=True) as db:
            db.execute("DELETE FROM images")
        only = self.chat(images=refs)
        self.confirm(self.preview(only, run=""))
        self.assertFalse(path.exists())

    def test_shared_feedback_keeps_confirmed_image_after_local_chat_purge(self):
        with pilot._store(self.home), patch.object(pilot_images, "_png", return_value=b"confirmed"):
            refs = pilot_images.attach(self.home, {"images": ["test"]})
        key = refs[0]["image"]
        thread = self.chat(images=refs)
        root = self.temp / "shared"
        with patch.dict(os.environ, TENON_FEEDBACK_HOME=str(root)):
            feedback.submit(
                self.home,
                run="global",
                source="pilot",
                category="bug",
                priority="P1",
                title="t",
                detail="d",
                evidence="e",
                fingerprint="pilot:test",
                images=[key],
            )
            self.confirm(self.preview(thread, run=""))
        self.assertFalse(pilot_images.image_path(self.home, key).exists())
        self.assertEqual(pilot_images.image_path(root, key, section="feedback").read_bytes(), b"confirmed")
        self.assertFalse((root / "pilot").exists())

    def test_selection_is_exact_and_skips_active_projects(self):
        first, last = self.project(), self.project(archived=True)
        other, live = self.project(), self.project(state="running")
        request = dict(action="preview", kind="project", ids=[first.id, live.id, last.id])
        for ids in [[], [other.id, other.id], [other.id, "bad/id"], other.id, None]:
            with self.assertRaises(RunError):
                self.purge.dispatch(dict(request, ids=ids))
        with self.assertRaises(RunError):
            self.purge.dispatch(dict(request, allArchived=True))
        plan = self.purge.dispatch(request)
        self.assertEqual([t["id"] for t in plan["skipped"]], [live.id])
        self.assertEqual(self.confirm(plan)["projects"], [first.id, last.id])
        self.assertTrue(live.database.exists() and other.database.exists())

    def test_large_batch_detaches_before_cleanup_and_progress_is_live(self):
        from threading import Event

        self.purge = Purge(self.home)
        for _ in range(73):
            self.project(archived=True)
        for _ in range(15):
            self.chat(self.project(archived=True).id)
        ordinary = self.project()
        started, release = Event(), Event()
        remove = purge_queue._remove_tree
        removed = []

        def hold(path, expected):
            if len(removed) == 3:
                started.set()
                release.wait(5)
            remove(path, expected)
            removed.append(path)

        with patch.object(purge_queue, "_remove_tree", side_effect=hold):
            try:
                result = self.confirm(self.preview())
                self.assertEqual((len(result["projects"]), len(result["threads"])), (88, 15))
                self.assertTrue(started.wait(5))
                (progress,) = self.purge.dispatch({"action": "status"})["jobs"]
                self.assertEqual(
                    (progress["phase"], progress["done"], progress["total"]), ("cleaning", 3, 88)
                )
                self.assertNotIn(str(self.home), str(progress))
                self.assertFalse(self.keys())
                self.assertEqual(self.preview()["items"], [])
                self.assertTrue(ordinary.database.is_file())
                with self.assertRaises(RunError):
                    self.purge.dispatch({"action": "retry", "job": progress["id"]})
            finally:
                release.set()
                worker = self.purge.cleanup.worker
                if worker:
                    # The completion check covers all 88 directories, including
                    # Windows filesystem filters. Keep the progress deadline above.
                    worker.join(30)
                    self.assertFalse(worker.is_alive(), "background cleanup did not finish")
        self.assertEqual(len(removed), 88)
        self.assertEqual(self.purge.dispatch({"action": "status"}), {"jobs": []})
        self.assertFalse(list((self.home / "runs").glob(".tenon-delete-*")))

    def test_failed_file_retries_and_replaced_paths_stay_safe(self):
        run = self.project()
        with patch.object(purge_queue, "_remove_tree", side_effect=PermissionError):
            self.confirm(self.preview(run.id))
        (job,) = self.purge.dispatch({"action": "status"})["jobs"]
        self.assertEqual(job["phase"], "failed")
        (hidden,) = (self.home / "runs").glob(".tenon-delete-*")
        # An unrelated replacement must never be removed, even by an explicit retry.
        hidden.rename(self.temp / "saved")
        hidden.mkdir()
        (hidden / "user").write_text("keep")
        retry = {"action": "retry", "job": job["id"]}
        self.assertEqual(self.purge.dispatch(retry)["jobs"][0]["phase"], "failed")
        self.assertTrue((hidden / "user").exists())
        hidden.rename(self.temp / "replacement")
        (self.temp / "saved").rename(hidden)
        self.assertFalse(self.purge.dispatch(retry)["jobs"])
        self.assertFalse(hidden.exists())
        with self.assertRaises(RunError):
            self.purge.dispatch(retry)

    def test_restart_finishes_only_committed_cleanup(self):
        from tenon_runtime.purge_queue import _journal, identity
        import secrets

        abandoned = self.project()
        with _journal(self.home, secrets.token_hex(16), create=True) as (log, moves):
            moves.stage(abandoned.path, identity(abandoned.path))
        self.assertFalse(abandoned.database.exists())
        committed = self.project()
        with patch.object(self.purge.cleanup, "_schedule"):
            self.confirm(self.preview(committed.id))
        self.assertEqual(len(list((self.home / "runs").glob(".tenon-delete-*"))), 2)
        restarted = Purge(self.home, background=False)
        self.assertFalse(restarted.dispatch({"action": "status"})["jobs"])
        self.assertFalse(log.exists())
        self.assertTrue(abandoned.database.is_file())
        self.assertFalse(committed.database.exists())
        self.assertFalse(list((self.home / "runs").glob(".tenon-delete-*")))
        self.assertFalse(list((self.home / "pilot" / "cleanup").iterdir()))

    def test_corrupt_cleanup_record_cannot_authorize_deletion(self):
        run = self.project()
        with patch.object(self.purge.cleanup, "_schedule"):
            self.confirm(self.preview(run.id))
        (log,) = (self.home / "pilot" / "cleanup").iterdir()
        original = log.read_bytes()
        log.write_bytes(original + original)
        restarted = Purge(self.home, background=False)
        (job,) = restarted.dispatch({"action": "status"})["jobs"]
        self.assertEqual(job["phase"], "failed")
        (hidden,) = (self.home / "runs").glob(".tenon-delete-*")
        self.assertTrue((hidden / "runtime.sqlite3").is_file())
        log.write_bytes(original)
        restarted.dispatch({"action": "retry", "job": job["id"]})
        self.assertFalse(hidden.exists())

    def test_unavailable_collection_does_not_retain_all_files(self):
        run = self.project()
        with patch("tenon_runtime.collections.forget", side_effect=RunError("index unavailable")):
            self.confirm(self.preview(run.id))
        (job,) = self.purge.dispatch({"action": "status"})["jobs"]
        self.assertEqual(job["phase"], "failed")
        self.assertFalse(list((self.home / "runs").glob(".tenon-delete-*")))
        self.assertFalse(self.purge.dispatch({"action": "retry", "job": job["id"]})["jobs"])
