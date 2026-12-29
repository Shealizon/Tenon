"""Local run copies, including after complete loss of the original directory."""

from contextlib import closing
import hashlib
import json
from pathlib import Path
import shutil
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from cases.prepare import prepare
from tenon.portable import private
from tenon_runtime import ProofError, RunError, Session
from tenon_runtime import collections, commission, monitor_report, references
from tenon_runtime.checkpoints import checkpoint, list_checkpoints, restore
from tenon_runtime.monitor_data import list_runs
from tenon_runtime.proof import ProofProject
from tenon_runtime.report import review
from tenon_runtime.roles import Roles
from tenon_runtime.state import BudgetExhausted, Halt, Journal, run_ids


class CheckpointTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="tenon recovery ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.db = db = Journal.new(self.home)
        prepare("compose", db.path / "input")
        project = ProofProject.prepare(db.path / "input", db.project)
        db.init(
            project,
            db.path / "input",
            dict(
                plan="plan.json",
                management="layered",
                max_agents=4,
                owner="human",
                attempts=2,
                timeout=10,
                lean_timeout=60,
                max_turns=5,
                fixed=list(project.targets),
                codex="disabled",
            ),
        )
        db.frontier(project.next())
        self.repo = self.home / "checkpoints" / db.id

    def capture(self, db=None, automatic=False):
        db = db or self.db
        with db.lock():
            return checkpoint(db, automatic=automatic)["checkpoint"]

    def test_reference_copy_absent_empty_and_readable(self):
        source = self.db.path / "references.sqlite3"

        def copy():
            result = commission.duplicate(self.home, self.db.id, title="Copy")
            return Journal.select(self.home, result["id"]).path / source.name

        self.assertFalse(copy().exists())
        self.assertFalse(source.exists())
        with references._store(self.db.path):
            pass
        empty = copy()
        self.assertTrue(private(empty))
        with closing(sqlite3.connect(empty.as_uri() + "?mode=ro", uri=True)) as db:
            self.assertEqual(db.execute("SELECT count(*) FROM docs").fetchone(), (0,))
        with references._store(self.db.path) as db:
            key = references._add(db, self.home, dict(name="a.txt", content="text"), "user")
            digest = references._hash("text")
            db.execute("INSERT INTO notes VALUES (?, 'note', ?, 'user', '1')", (key, json.dumps("hello")))
            db.execute("INSERT INTO cites VALUES (?,?,1,'goal','user',1)", (key, digest))
        before = source.read_bytes()
        target = copy()
        self.assertTrue(private(target))
        with references._store(target.parent) as db:
            card = references._card(db, key, detail=True)
            self.assertEqual(card["annotations"][0]["value"], "hello")
            self.assertEqual(card["citations"][0]["goal"], "goal")
            db.execute("DELETE FROM notes")
        self.assertEqual(source.read_bytes(), before)
        with references._store(self.db.path) as db:
            db.execute("DROP TABLE analysis")
            db.execute("DROP TABLE links")
            db.execute("DROP TABLE cites")
            db.execute("CREATE TABLE cites(doc,digest,line,goal,actor,PRIMARY KEY(doc,digest,line,goal))")
            db.execute("INSERT INTO cites VALUES (?,?,1,'goal','user')", (key, digest))
        before = source.read_bytes()
        with patch.object(references, "_store", side_effect=AssertionError("no migration")):
            legacy = copy()
        with closing(sqlite3.connect(legacy.as_uri() + "?mode=ro", uri=True)) as db:
            self.assertFalse(db.execute("SELECT 1 FROM sqlite_master WHERE name='analysis'").fetchone())
            self.assertEqual(db.execute("SELECT * FROM cites").fetchone(), (key, digest, 1, "goal", "user"))
        self.assertEqual(source.read_bytes(), before)

    def test_reference_copy_avoids_existing_destination(self):
        existing = self.db.path.parent / "20260101-010101-0000000000"
        existing.mkdir()
        marker = existing / "references.sqlite3"
        marker.write_bytes(b"preserve")
        with references._store(self.db.path):
            pass
        with patch.object(commission, "datetime") as clock, patch.object(commission, "secrets") as random:
            random.token_hex.side_effect = ["0" * 10, "1" * 10]
            clock.now.return_value.strftime.return_value = "20260101-010101-"
            result = commission.duplicate(self.home, self.db.id, title="New")
        self.assertEqual(result["id"], "20260101-010101-1111111111")
        self.assertEqual(marker.read_bytes(), b"preserve")
        self.assertEqual(list(existing.iterdir()), [marker])

    def test_invalid_reference_copy_never_publishes(self):
        ref = self.db.path / "references.sqlite3"
        group = collections.dispatch(self.home, dict(action="save", version=0, name="References"))["groups"][
            0
        ]["id"]
        collections.attach(self.home, self.db.id, group)
        self.db.begin_turn("manager", "plan")
        self.db.event("token_usage", "manager", thread_id="meter", total=100, last=100)
        self.db.end_turn("manager", 5, True)

        def reject():
            before = [p.read_bytes() for p in (ref, self.db.database)]
            with self.assertRaises(RunError):
                commission.duplicate(self.home, self.db.id, title="Rejected")
            self.assertEqual(before, [p.read_bytes() for p in (ref, self.db.database)])
            self.assertEqual(set((self.home / "runs").iterdir()), {self.db.path})
            self.assertEqual(collections.read(self.home)["members"], {self.db.id: group})
            usage = collections.overview(self.home)["group_usage"][group]
            self.assertEqual((usage["count"], usage["turns"], usage["tokens"]), (1, 1, 100))
            with self.db.lock():
                pass

        with references._store(self.db.path) as db:
            references._add(db, self.home, dict(name="a.txt", content="text"), "user")
            db.execute("INSERT INTO notes VALUES ('demo','hint','sample','local','1')")
            page = db.execute("SELECT rootpage FROM sqlite_master WHERE name='notes'").fetchone()[0]
            size = db.execute("PRAGMA page_size").fetchone()[0]
        clean = ref.read_bytes()
        with patch.object(references, "private", return_value=False):
            reject()
        for sql in (
            "DROP TABLE notes",
            "DROP TABLE notes; CREATE VIEW notes AS SELECT * FROM files",
            "DROP TABLE files; CREATE TABLE files(doc,digest,content)",
            "DROP TABLE files; CREATE TABLE files(doc,digest,raw,name,fmt,pages,content)",
            "UPDATE files SET content='changed'",
            "UPDATE notes SET value=CAST(x'FF' AS TEXT)",
            "UPDATE docs SET data='not json'",
            "UPDATE docs SET data='{}'",
            "INSERT INTO links VALUES ('demo','digest',1,'not json')",
            "UPDATE notes SET doc=(SELECT id FROM docs),value='not json'",
            "UPDATE analysis SET body='not json'",
        ):
            with self.subTest(sql=sql):
                ref.write_bytes(clean)
                with closing(sqlite3.connect(ref)) as db:
                    db.executescript(sql)
                    if sql.startswith("UPDATE"):
                        self.assertGreater(db.total_changes, 0)
                    self.assertEqual(db.execute("PRAGMA quick_check").fetchall(), [("ok",)])
                reject()
        damaged = bytearray(clean)
        self.assertGreater(page, 1)
        damaged[(page - 1) * size] = 0
        for payload in (damaged, b"", b"not a database"):
            ref.write_bytes(payload)
            reject()

    def test_forked_usage_survives_restore_without_changing_budget_or_request_history(self):
        home, original = self.home, self.db
        group = collections.dispatch(home, dict(action="save", version=0, name="Forks"))["groups"][0]["id"]
        collections.attach(home, original.id, group)

        def usage():
            row = collections.overview(home)["group_usage"][group]
            self.assertFalse(row["uncertain"] or row["partial"])
            return row["count"], row["turns"], row["tokens"]

        def spend(db, tokens):
            db.begin_turn("manager", "plan")
            db.event("token_usage", "manager", thread_id=f"meter-{tokens}", total=tokens, last=tokens)
            db.end_turn("manager", 5, True)

        spend(original, 100)
        before = original.info()["config"]
        branch = Journal.select(home, commission.duplicate(home, original.id, title="Shared")["id"])
        self.assertEqual(before, original.info()["config"])
        self.assertEqual(branch.info()["config"]["meter"], before["meter"])
        self.assertEqual(usage(), (2, 1, 100))
        self.assertEqual(monitor_report.summary(home, branch.id)["fork"]["turns"], 0)
        spend(branch, 30)
        spend(original, 20)
        sibling = commission.duplicate(home, original.id, title="Shared")["id"]
        nested = Journal.select(home, restore(home, branch.id, self.capture(branch))["id"])
        collections.attach(home, nested.id, group)
        spend(branch, 40)
        nested.start()
        spend(nested, 50)
        self.assertEqual(usage(), (4, 5, 240))
        self.assertEqual(nested.info()["config"]["charged_turns"], 3)
        rows = {row["id"]: row for row in list_runs(home)}
        self.assertNotIn("copy_source", rows[original.id])
        self.assertEqual(rows[branch.id]["copy_source"], original.id)
        self.assertEqual(rows[nested.id]["copy_source"], branch.id)
        self.assertEqual(
            monitor_report.summary(home, nested.id)["fork"],
            dict(source=branch.id, inherited_turns=2, inherited_tokens=130, turns=1, tokens=50),
        )
        state = collections.dispatch(
            home,
            dict(
                action="move",
                version=collections.read(home)["version"],
                moves=[dict(id=db.id, to="") for db in (original, branch)],
            ),
        )
        # Neither parent remains. The longer prefix in the sibling still covers the original.
        self.assertIn(sibling, state["members"])
        self.assertEqual(usage(), (2, 4, 200))
        collections.dispatch(home, dict(action="undo", version=state["version"], undo=state["undo"]))
        self.assertEqual(usage(), (4, 5, 240))

    def test_restore_keeps_legacy_cli_policy_without_replaying_submission(self):
        config = self.db.info()["config"]
        config.update(request_id="original", request_hash="digest")
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (json.dumps(config),))
        result = restore(self.home, self.db.id, self.capture())
        copy = Journal(self.home / "runs" / result["id"])
        recovered = copy.info()["config"]
        self.assertNotIn("request_id", recovered)
        self.assertNotIn("request_hash", recovered)
        self.assertIs(recovered["codex_auto"], True)
        with patch("tenon_runtime.startup.codex_path", return_value="managed"):
            copy.start()
        self.assertEqual(copy.info()["config"]["codex"], "managed")

    def test_loss_of_source_recovers_draft_and_budget_but_not_credentials(self):
        db = self.db
        roles = Roles(db)
        local = roles.authenticate()
        token = roles.register(local, "author", "program")
        roles.grant(local, "author", "prover", task="left")
        db.assign(
            [
                dict(agent="author", goal="left", workspace="left", instruction="draft"),
                dict(agent="prover:right", goal="right", workspace="right", instruction="work"),
            ]
        )
        with Session.open(
            db.id, home=self.home, actor="author", role="prover", token=token, task="left"
        ) as author:
            author.call("proof.edit", proof="draft")
        db.begin_turn("manager", "plan")
        db.thread("manager", "old-thread")
        db.end_turn("manager", 5, True)
        db.begin_turn("prover:right", "right", proving=True)
        db.thread("prover:right", "old-author", proof="right")
        db.end_turn("prover:right", 5, True)
        db.send("retain")
        db.decide("pending")
        first = self.capture()
        shutil.rmtree(db.path)
        result = restore(self.home, db.id)
        self.assertEqual(result["checkpoint"], first)
        clone = Journal.select(self.home, result["id"])
        self.assertEqual(clone.info()["state"], "paused")
        self.assertEqual(clone.info()["source"], str(clone.path / "input"))
        self.assertEqual(clone.messages()[0]["text"], "retain")
        self.assertEqual(clone.decisions()[0]["state"], "pending")
        self.assertEqual(clone.rows("SELECT proof FROM drafts"), [{"proof": "draft"}])
        self.assertEqual([j["agent"] for j in clone.pending()], ["prover:right"])
        self.assertEqual(len(clone.rows("SELECT * FROM jobs WHERE state='released'")), 1)
        self.assertEqual(sum(a["turns"] for a in clone.agents()), 2)
        self.assertTrue(all(a["thread_id"] is None for a in clone.agents()))
        self.assertFalse(clone.rows("SELECT * FROM prover_threads"))
        self.assertEqual(clone.info()["config"]["charged_turns"], 2)
        with self.assertRaises(RunError):
            Roles(clone).authenticate("author", "prover", token)
        self.assertEqual(Roles(clone).authenticate().name, "local")
        report = json.loads((clone.path / "delivery.json").read_text())
        self.assertEqual(report["project"], str(clone.project))
        self.assertEqual(report["id"], clone.id)
        self.capture(clone)
        nested = Journal.select(self.home, restore(self.home, clone.id)["id"])
        self.assertEqual(nested.info()["config"]["restored_ancestors"], [db.id, clone.id])

    def test_running_checkpoint_releases_occupancy_but_retains_the_charge(self):
        db = self.db
        with db.lock():
            db.start()
            db.state("running", pid=1234)
            for _ in range(4):
                db.begin_turn("manager", "plan")
                db.end_turn("manager", 1, True)
            db.begin_turn("manager", "plan")
            db.thread("manager", "active-thread")
            key = checkpoint(db, automatic=True)["checkpoint"]
            clone = Journal.select(self.home, restore(self.home, db.id, key)["id"])
            self.assertIsNone(clone.info()["pid"])
            self.assertEqual(clone.agents()[0]["status"], "idle")
            self.assertIsNone(clone.agents()[0]["thread_id"])
            self.assertEqual(review(clone)["unknown_calls"], 1)
            # A restored checkpoint starts paused. Resuming must not refund
            # the in-flight request or give the clone another budget slot.
            with self.assertRaises(Halt):
                clone.begin_turn("manager", "plan")
            clone.start()
            with self.assertRaises(BudgetExhausted):
                clone.begin_turn("manager", "plan")
            self.assertEqual(db.agents()[0]["thread_id"], "active-thread")
            self.assertEqual(db.info()["state"], "running")

    def test_retention_never_discards_manual_copy_or_links_to_live_files(self):
        original = self.capture()
        for i in range(5):
            self.db.send(str(i))
            latest = self.capture(automatic=True)
        listed = list_checkpoints(self.home, self.db.id)
        self.assertEqual(len(listed), 4)
        self.assertIn(original, [item["checkpoint"] for item in listed])
        source = self.db.project / "plan.json"
        key = hashlib.sha256(source.read_bytes()).hexdigest()
        self.assertTrue((self.repo / original / key).samefile(self.repo / latest / key))
        self.assertFalse(source.samefile(self.repo / latest / key))
        self.db.database.write_bytes(b"corrupt")
        self.assertEqual(restore(self.home, self.db.id)["checkpoint"], latest)
        old = Journal.select(self.home, restore(self.home, self.db.id, original)["id"])
        self.assertEqual(old.messages(), [])
        self.assertFalse((old.project / "plan.json").samefile(self.repo / original / key))
        self.assertEqual(self.db.database.read_bytes(), b"corrupt")

    def test_corrupt_object_or_manifest_does_not_publish_partial_run(self):
        folder = self.repo / self.capture()
        manifest = folder / "manifest.json"
        obj = folder / json.loads(manifest.read_text())["entries"]["project/plan.json"]
        obj.write_bytes(b"truncated")
        with self.assertRaises(RunError):
            restore(self.home, self.db.id)
        manifest.write_bytes(b"damaged")
        with self.assertRaises(RunError):
            restore(self.home, self.db.id, folder.name)
        self.assertIn("error", list_checkpoints(self.home, self.db.id)[0])
        self.assertEqual(run_ids(self.home), [self.db.id])

    def test_staging_skips_only_rebuildable_data_and_refuses_pending_commits(self):
        p = self.db.project
        cache = p / "left/.lake/build"
        cache.mkdir(parents=True)
        (cache / "temp").write_text("derived")
        (p / "left/Detail.lean").write_text("import Init\n")
        (self.db.path / "sessions").mkdir()
        (self.db.path / "sessions/old").write_text("old thread")
        pending = p / ".proof-pending.json"
        pending.write_text("interrupted")
        with self.assertRaises(ProofError):
            self.capture()
        self.assertEqual(pending.read_text(), "interrupted")
        self.assertEqual(list_checkpoints(self.home, self.db.id), [])
        pending.unlink()
        key = self.capture()
        copy = Journal.select(self.home, restore(self.home, self.db.id, key)["id"])
        self.assertTrue((copy.project / "left/Detail.lean").is_file())
        self.assertTrue((copy.project / "left/lake-manifest.json").is_file())
        self.assertFalse((copy.project / "left/.lake").exists())
        self.assertFalse((copy.path / "sessions").exists())

    def test_invalid_paths_and_symlinks(self):
        link = self.db.project / "external"
        link.symlink_to(self.home)
        with self.assertRaises((ProofError, RunError)):
            self.capture()
        self.assertFalse(list_checkpoints(self.home, self.db.id))
        link.unlink()
        folder = self.repo / self.capture()
        for source, key in [("../runs", folder.name), (self.db.id, "../outside")]:
            with self.assertRaises(RunError):
                restore(self.home, source, key)
        manifest = folder / "manifest.json"
        data = json.loads(manifest.read_text())
        data["entries"]["project/../../escape"] = data["entries"]["runtime.sqlite3"]
        raw = json.dumps(data).encode()
        manifest.write_bytes(raw)
        folder.rename(self.repo / hashlib.sha256(raw).hexdigest())
        with self.assertRaises(RunError):
            restore(self.home, self.db.id)
        self.assertEqual(run_ids(self.home), [self.db.id])

    def test_failed_health_check_keeps_source_untouched(self):
        key = self.capture()
        bad = dict(ok=False, issues=[dict(message="unsafe")])
        with patch("tenon_runtime.recovery.inspect_run", return_value=bad):
            with self.assertRaisesRegex(RunError, "unsafe"):
                restore(self.home, self.db.id, key)
        self.assertEqual(run_ids(self.home), [self.db.id])
        self.assertEqual(self.db.info()["state"], "paused")
