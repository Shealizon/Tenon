"""Exercise local commission versioning with no model, no inherited verdict."""

from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tenon.plan import Plan
from tenon_runtime import checkpoints, collections, commission, monitor_report, recovery, revisions, scope
from tenon_runtime.monitor_data import snapshot
from tenon_runtime.proof import ProofProject
from tenon_runtime.session import Session
from tenon_runtime.state import Journal, RunError


class RevisionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        run = commission.create(
            self.home, dict(problem="Original", system_env="basic", budget={"max_turns": 75})
        )
        self.db = Journal.select(self.home, run["id"])
        self.assign("first", "second")
        self.args = dict(action="revise", version=1, state="paused", problem="New goals")

    def api(self, **data):
        return revisions.dispatch(self.home, dict(data, run=self.db.id))

    def assign(self, *keys):
        p = ProofProject.open(self.db.project)
        items = [dict(goal=k, statement="Claim " + k, start=0, end=0) for k in keys]
        scope.materialize(
            self.db,
            p,
            scope.assign(self.db, p, "owner", items=items, assumptions="given", instruction="prove"),
        )
        scope.materialize(self.db, p, scope.mandate(self.db))

    def _handoff(self, body="exact True.intro"):
        p = ProofProject.open(self.db.project)
        p.declare(
            "first",
            dict(
                workspace="main",
                file="Main/first.lean",
                decl="Main.first",
                header="import Init\ntheorem Main.first : True := by",
            ),
        )
        spec = dict(goal="first", workspace="main", instruction="trial")
        (author,) = self.db.assign([dict(spec, agent="worker-1")])
        with Session._internal(self.db, p, author["agent"], author) as writer:
            writer.call("claim.create", decl="Main.unit", signature=": True", body=body)
            writer.call("proof.edit", proof="exact Main.unit\n")
        self.db.job(author, "rejected", "handoff")
        (job,) = self.db.assign([dict(spec, agent="worker-2")])
        (old,) = self.db.rows("SELECT * FROM drafts WHERE task='first'")
        with Session._internal(self.db, p, job["agent"], job) as worker:
            view, read = worker._read_bundle()
            args = dict(keep="bundle", receipt=read["receipt"], revision=view["revision"], base=view["base"])
            with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
                saved = worker._keep_bundle(args)
            self.assertEqual(saved["revision"], old["revision"] + 1)
            self.assertEqual(saved["author"], job["agent"])
        self.db.job(job, "rejected", "done")
        return dict(old)

    def test_handoff_reused_task_and_revision_have_separate_sources(self):
        first = self._handoff()
        self.api(**self.args)
        self.assign("first", "second")
        second = self._handoff("exact True.intro -- again")
        self.assertEqual(first["revision"], second["revision"])
        self.assertNotEqual(first["parts"], second["parts"])
        rows = self.db.rows("SELECT * FROM draft_handoff_history ORDER BY commission_revision")
        self.assertEqual([row["commission_revision"] for row in rows], [1, 2])
        for row, old in zip(rows, [first, second]):
            self.assertEqual(row["task"], "first")
            self.assertEqual(row["revision"], old["revision"])
            self.assertEqual(json.loads(row["source"]), old)
            self.assertEqual(row["source_hash"], hashlib.sha256(row["source"].encode()).hexdigest())
        (event,) = self.db.rows("SELECT data FROM events WHERE kind='draft_handoff'")
        self.assertEqual(json.loads(event["data"])["commission_revision"], 2)
        self.assertEqual(json.loads(event["data"])["source_hash"], rows[1]["source_hash"])

    def _legacy_handoff(self):
        """Reproduce the unversioned candidate's rows and its event without a commission field."""
        old = self._handoff()
        with self.db.connect(write=True) as db:
            db.execute("""CREATE TABLE draft_handoffs(
                task TEXT, revision INTEGER, source TEXT NOT NULL, PRIMARY KEY(task,revision))""")
            db.execute("INSERT INTO draft_handoffs SELECT task,revision,source FROM draft_handoff_history")
            db.execute("DROP TABLE draft_handoff_history")
            (data,) = db.execute("SELECT data FROM events WHERE kind='draft_handoff'").fetchone()
            event = json.loads(data)
            self.assertEqual(event.pop("commission_revision"), 1)
            db.execute("UPDATE events SET data=? WHERE kind='draft_handoff'", (json.dumps(event),))
        return old

    def _reject_handoff_replay(self, old):
        # Roll back just the synthetic head. A new valid job and fresh read must not replace history.
        (job,) = self.db.assign([dict(goal="first", workspace="main", instruction="replay", agent="worker-3")])
        p = ProofProject.open(self.db.project)
        with Session._internal(self.db, p, job["agent"], job) as worker:
            for stamp in (old["updated"], "2001-01-01"):
                with self.db.connect(write=True) as db:
                    db.execute(
                        "UPDATE drafts SET revision=?,author=?,updated=? WHERE task='first'",
                        (old["revision"], old["author"], stamp),
                    )
                view, read = worker._read_bundle()
                args = dict(keep="bundle", receipt=read["receipt"], revision=view["revision"], base=view["base"])
                with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
                    with self.assertRaisesRegex(RunError, "重复接手"):
                        worker._keep_bundle(args)
                (head,) = self.db.rows("SELECT * FROM drafts")
                self.assertEqual(dict(head), dict(old, updated=stamp))
                self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind='draft_handoff'")), 1)

    def test_handoff_same_commission_replay_cannot_overwrite_history(self):
        old = self._handoff()
        before = self.db.rows("SELECT * FROM draft_handoff_history")
        self._reject_handoff_replay(old)
        self.assertEqual(self.db.rows("SELECT * FROM draft_handoff_history"), before)

    def test_handoff_legacy_replay_rejected_before_first_revision_change(self):
        old = self._legacy_handoff()
        before = self.db.rows("SELECT * FROM draft_handoffs")
        self._reject_handoff_replay(old)
        self.assertEqual(self.db.rows("SELECT * FROM draft_handoffs"), before)
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_handoff_history'"))

    def test_handoff_legacy_preservation_is_atomic_with_revision_change(self):
        self._legacy_handoff()
        before = self.db.rows("SELECT * FROM draft_handoffs")
        drafts = self.db.rows("SELECT * FROM drafts")
        events = self.db.rows("SELECT * FROM events")
        with patch("tenon_runtime.revisions.record", side_effect=RunError("interrupt")):
            with self.assertRaisesRegex(RunError, "interrupt"):
                self.api(**self.args)
        self.assertEqual(self.db.rows("SELECT * FROM drafts"), drafts)
        self.assertEqual(self.db.rows("SELECT * FROM events"), events)
        self.assertEqual(self.db.rows("SELECT * FROM draft_handoffs"), before)
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_handoff_history'"))
        self.assertFalse((self.db.path / "revision.pending").exists())
        self.api(**self.args)
        (imported,) = self.db.rows("SELECT * FROM draft_handoff_history")
        self.assertEqual(imported["commission_revision"], 1)
        self.assertEqual(imported["source"], before[0]["source"])
        self.assertEqual(self.db.rows("SELECT * FROM draft_handoffs"), before)

    def test_handoff_legacy_mismatch_does_not_destroy_events(self):
        self._legacy_handoff()
        with self.db.connect(write=True) as db:
            db.execute("UPDATE draft_handoffs SET source=source || ' '")
        events = self.db.rows("SELECT * FROM events")
        with self.assertRaisesRegex(RunError, "来源与审计记录不符"):
            self.api(**self.args)
        self.assertEqual(self.db.rows("SELECT * FROM events"), events)
        self.assertEqual(self.db.info()["config"].get("revision", 1), 1)
        self.assertTrue(self.db.rows("SELECT 1 FROM drafts"))
        self.assertFalse((self.db.path / "revision.pending").exists())

    def test_handoff_upgrade_mid_commission_and_reimport_at_revision_boundary(self):
        first = self._legacy_handoff()
        (second,) = self.db.rows("SELECT * FROM drafts")
        (job,) = self.db.assign([dict(goal="first", workspace="main", instruction="again", agent="worker-3")])
        with Session._internal(self.db, ProofProject.open(self.db.project), job["agent"], job) as worker:
            view, read = worker._read_bundle()
            args = dict(keep="bundle", receipt=read["receipt"], revision=view["revision"], base=view["base"])
            with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
                worker._keep_bundle(args)
        self.db.job(job, "rejected", "done")
        query = "SELECT * FROM draft_handoff_history ORDER BY revision"
        rows = self.db.rows(query)
        self.assertEqual([json.loads(row["source"]) for row in rows], [first, second])
        self.assertEqual([row["commission_revision"] for row in rows], [1, 1])
        self.api(**self.args)
        self.assertEqual(self.db.rows(query), rows)

    def test_draft_presentation_and_formula_boundaries(self):
        with self.db.connect(write=True) as conn:
            conn.execute("CREATE TABLE drafts(task TEXT,revision INTEGER,updated TEXT,proof TEXT)")
            conn.execute("INSERT INTO drafts VALUES ('first',3,'2026-01-02','exact h')")
            conn.execute("INSERT INTO drafts VALUES ('second',1,'2026-01-02','  ')")
            conn.execute("""INSERT INTO jobs(goal,agent,workspace,instruction,state,updated)
                VALUES('first','worker','main','','rejected','2026-01-01')""")
        self.assertEqual(self.api()["items"][0]["state"], "draft")
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE jobs SET updated='2026-01-03'")
        first, second = self.api()["items"]
        self.assertEqual((first["state"], first["draft_version"]), ("failed_draft", 3))
        self.assertFalse(first["verified"])
        self.assertIsNone(second["draft_version"])
        for formula in ("$x \notin S$", "$a \times y$", "\\(x \x1cgcd y\\)", "$\rangle$"):
            with self.assertRaises(RunError):
                scope.validate_math_text(formula)
            clean = scope.readable_math("开头" + formula + "结尾$x+1$")
            self.assertIn("开头〔公式转义异常", clean)
            self.assertIn("结尾$x+1$", clean)
        text = "正常\n换行\t" + r"$x \notin S$，$\gcd(x,y)$"
        self.assertEqual(scope.validate_math_text(text), text)
        self.assertEqual(scope.readable_math(text), text)

    def test_regenerate_and_history(self):
        self.assertTrue(self.api()["can_edit"])
        self.api(**self.args)
        v = self.api(action="view", version=1)
        self.assertEqual(v["problem"], "Original")
        self.assertEqual([n["goal"] for n in v["nodes"]], ["first", "second"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertIsNone(scope.mandate(self.db))
        self.assertEqual(self.db.info()["config"]["max_turns"], 75)
        snap = snapshot(self.home, self.db.id, interactive=True)
        self.assertFalse(snap["can_edit"])
        self.assertEqual(snap["revision"], 2)
        self.assertIn("New goals", snap["statement"])
        self.assertEqual(list(snap["goals"]), [self.db.info()["goal"]])
        with self.assertRaises(RunError):
            self.api(**self.args)
        self.assign("second")
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.api(action="revise", version=2, state="paused", problem="Third")
        self.assertEqual(len(self.api()["history"]), 2)
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_archived_aliases_match_only_the_same_proof_version_and_goal(self):
        self.api(**self.args)
        file = self.db.path / "revisions/v1/history.json"
        history = json.loads(file.read_text())
        a, b = history["nodes"]
        self.assertEqual((a["display_id"], b["display_id"]), ("T01", "T02"))
        a.update(proof="main#old", state="done", decl="Main.original")
        config = self.db.info()["config"]
        config.update(
            prior_proofs={"main#old": "Main.original"},
            prior_goals={"main#old": "first"},
            prior_versions={"main#old": 1},
        )
        with self.db.connect(write=True) as db:
            db.execute("UPDATE run SET config=?", (json.dumps(config),))

        def alias(**changes):
            file.write_text(json.dumps(dict(history, **changes)))
            saved = file.read_bytes()
            (candidate,) = self.api()["candidates"]
            self.assertEqual(candidate["decl"], "Main.original")
            self.assertEqual(file.read_bytes(), saved)
            return candidate.get("display_id")

        self.assertEqual(alias(), "T01")
        for bad in (
            dict(proof="other#old"),
            dict(goal="unknown"),
            dict(decl="Later.original"),
            dict(state="blocked"),
            dict(display_id="T02"),
        ):
            self.assertIsNone(alias(nodes=[{**a, **bad}, b]))
        self.assertIsNone(alias(version=2))
        self.assertIsNone(alias(checkpoint="0" * 64))
        file.unlink()
        self.assertNotIn("display_id", self.api()["candidates"][0])

    def test_old_plan_replays_own_numbering_without_writing_archive(self):
        self.api(**self.args)
        file = self.db.path / "revisions/v1/history.json"
        history = json.loads(file.read_text())
        ids = {n["goal"]: n.pop("display_id") for n in history["nodes"]}
        file.write_text(json.dumps(history))
        saved = file.read_bytes()
        restored = revisions._legacy_ids(self.db, history)
        self.assertEqual({k: restored[k]["display_id"] for k in ids}, ids)
        self.assertEqual(file.read_bytes(), saved)
        history["nodes"][0]["statement"] = "Different"
        self.assertFalse(revisions._legacy_ids(self.db, history))

    def test_legacy_history_names_use_only_matching_proof_and_archived_workspace(self):
        index = self.db.project / "other/.tenon/nodes.json"
        index.parent.mkdir(parents=True)
        index.write_text(
            json.dumps(
                [
                    dict(id="old", lean_decl_name="Other.old"),
                    dict(id="ambiguous", lean_decl_name="One.same"),
                    dict(id="ambiguous", lean_decl_name="Two.same"),
                ]
            )
        )
        self.api(**self.args)
        index.write_text("[]")
        archive = self.db.path / "revisions/v1/history.json"
        legacy = json.loads(archive.read_text())
        legacy["nodes"] = [
            dict(goal="first", proof="main#old", state="done"),
            dict(goal="second", proof="other#old", state="done"),
            dict(goal="third", proof="other#ambiguous", state="done"),
            dict(goal="fourth", proof="unknown#old", state="done"),
            dict(goal="fifth", proof="main#pending", state="blocked"),
        ]
        archive.write_text(json.dumps(legacy))
        saved = archive.read_bytes()
        config = self.db.info()["config"]
        config.update(
            prior_proofs={"main#old": "Main.old", "unknown#old": "Later.old", "main#pending": "Main.notDone"},
            prior_versions={"main#old": 1, "unknown#old": 2, "main#pending": 1},
            prior_goals={"main#old": "first", "unknown#old": "fourth", "main#pending": "fifth"},
        )
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (json.dumps(config),))

        def names():
            return [n.get("decl") for n in self.api(action="view", version=1)["nodes"]]

        self.assertEqual(names(), ["Main.old", "Other.old", None, None, None])
        self.assertEqual(archive.read_bytes(), saved)
        folder = self.home / "checkpoints" / self.db.id / legacy["checkpoint"]
        obj = checkpoints._manifest(folder)["entries"]["project/other/.tenon/nodes.json"]
        (folder / obj).write_text('[{"id":"old","lean_decl_name":"Wrong.old"}]')
        self.assertEqual(names(), ["Main.old", None, None, None, None])
        archive.write_text(json.dumps(dict(legacy, checkpoint="0" * 64)))
        self.assertEqual(names(), [None] * 5)

    def test_new_revision_restarts_event_numbers_but_preserves_copy_usage(self):
        group = collections.dispatch(self.home, dict(action="save", version=0, name="Tests"))["groups"][0]
        collections.attach(self.home, self.db.id, group["id"])
        self.db.begin_turn("manager", "plan")
        self.db.event("token_usage", "manager", thread_id="old", total=125)
        self.db.end_turn("manager", 1, True)
        child = commission.duplicate(self.home, self.db.id)
        self.db = Journal.select(self.home, child["id"])
        self.api(**self.args)
        fresh = monitor_report.summary(self.home, self.db.id)
        self.assertEqual(fresh["usage_scope"], "revision")
        self.assertEqual((fresh["calls"], fresh["tokens"], fresh["partial"]), (0, 0, False))
        self.assertEqual((fresh["charged_calls"], fresh["cumulative_tokens"]), (1, 125))
        self.db.begin_turn("manager", "plan")
        self.db.event(
            "token_usage",
            "manager",
            thread_id="next",
            total=22,
            input_tokens=20,
            cached_input_tokens=10,
            output_tokens=2,
            turn_id="turn",
        )
        self.db.end_turn("manager", 1, True)
        second = monitor_report.summary(self.home, self.db.id)
        self.assertEqual((second["calls"], second["tokens"], second["fork"]["tokens"]), (1, 22, 22))
        self.assertEqual((second["charged_calls"], second["cumulative_tokens"]), (2, 147))
        total = collections.overview(self.home)["group_usage"][group["id"]]
        self.assertEqual((total["turns"], total["tokens"]), (2, 147))

    def test_append_selected_only(self):
        self.api(**self.args, keep=["second"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        with self.assertRaises(RunError):
            self.assign("second")
        self.assign("third")
        p = Plan.load(self.db.project / "plan.json")
        self.assertEqual(p.goals[p.root]["children"], ["second", "third"])
        self.assertNotIn("first", p.goals)
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_editable_states_and_stale_update(self):
        for state in ("paused", "blocked", "failed", "completed", "stopped", "running"):
            with self.db.connect(write=True) as conn:
                conn.execute("UPDATE run SET state=?", (state,))
            self.assertEqual(self.api()["can_edit"], state != "running")
        with self.assertRaises(RunError):
            self.api(**dict(self.args, state="running"))
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET state='paused'")
        with self.assertRaisesRegex(RunError, "更新"):
            self.api(**self.args, updated="stale")
        self.assertEqual(self.api()["version"], 1)

    def test_guarded_input_and_replanning(self):
        for bad in (
            "",
            " \n",
            "x" * 100001,
            "a\0",
            "[[claim:other/x]]",
            "[[claim:missing]]",
            "[[claim:first]]",
        ):
            with self.subTest(bad=bad[:16]), self.assertRaises(RunError):
                self.api(**dict(self.args, problem=bad))
        for extra in (
            dict(keep=["second", "second"]),
            dict(keep="first"),
            dict(reuse={"first": "direct"}),
            dict(single=1),
            dict(single=True, keep=["first"]),
            dict(reuse={"first": "always"}),
        ):
            with self.assertRaises(RunError):
                self.api(**self.args, **extra)
        same = dict(self.args, problem="Original")
        with self.assertRaisesRegex(RunError, "没有变化"):
            self.api(**same, keep=["first", "second"])
        with self.assertRaisesRegex(RunError, "重新规划"):
            self.api(**same, keep=["second"])
        self.assertEqual(self.api()["version"], 1)
        self.api(**same, keep=["second"], rebuild=True)
        self.assign()
        self.assertEqual([i["goal"] for i in self.api()["items"]], ["second"])
        text = "若 $x > 0$，check x² ≥ 0\n<code>ignored()</code>"
        self.api(**dict(self.args, version=2, problem=text))
        self.assertEqual(self.api()["problem"], text)
        self.assertEqual(self.api()["usage"], dict(requests=0, limit=75))

    def test_missing_old_receipt_and_colliding_archive(self):
        first = self.db.path / "revisions/v1"
        first.mkdir(parents=True)
        (first / "history.json").write_text("foreign", encoding="utf-8")
        result = self.api(**self.args)
        self.assertEqual(result["previous"]["archive"], "-" + result["previous"]["checkpoint"])
        self.assertEqual((first / "history.json").read_text(encoding="utf-8"), "foreign")
        self.assertEqual(self.api(action="view", version=1)["problem"], "Original")
        self.assertEqual(snapshot(self.home, self.db.id, interactive=True)["revision_requests_start"], 0)

    def test_restore_keeps_version_history_without_sessions(self):
        (self.db.path / "sessions").mkdir(exist_ok=True)
        (self.db.path / "sessions" / "old.txt").write_text("unused", encoding="utf-8")
        (self.db.path / "delivery.json").write_text(
            '{"accepted":false,"counts":{"pending":2}}', encoding="utf-8"
        )
        self.api(**self.args)
        self.assign("renamed")
        self.api(**dict(self.args, version=2, problem="Third"))
        self.assign("next")
        saved = checkpoints.checkpoint(self.db)
        restored = checkpoints.restore(self.home, self.db.id, saved["checkpoint"])
        db = Journal.select(self.home, restored["id"])
        for v, problem in enumerate(["Original", "New goals"], 1):
            history = revisions.dispatch(self.home, dict(run=db.id, action="view", version=v))
            self.assertEqual(history["problem"], problem)
            if v == 1:
                self.assertFalse(history["delivery"]["accepted"])
        self.assertFalse((db.path / "revisions/v1/sessions").exists())
        self.assertEqual(self.api()["version"], 3)
        self.assertTrue(recovery.inspect_run(db)["ok"])
        for path in (
            "revisions/v0/history.json",
            "revisions/v1/sessions/key",
            "revisions/v2-../delivery.json",
            "revisions/v1/../../../a",
            "revisions/v1/extra.json",
        ):
            self.assertIsNone(checkpoints._ARCHIVE.fullmatch(path))

    def test_interrupted_retained_append(self):
        self.api(**self.args, keep=["first"])
        project = ProofProject.open(self.db.project)
        data = scope.assign(
            self.db,
            project,
            "owner",
            items=[dict(goal="added", statement="New", start=0, end=0)],
            assumptions="none",
            instruction="prove",
        )
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        for _ in range(2):
            scope.materialize(self.db, project, data)
        self.assertEqual(Plan.load(project.plan).goals[project.goal]["children"], ["first", "added"])
        for kind in ("commission", "scope_materialized"):
            self.assertEqual(len(self.db.rows("SELECT 1 FROM events WHERE kind=?", (kind,))), 1)

    def test_stale_client_cannot_write_after_revision(self):
        from tenon_runtime import Session

        with Session.open(self.db.id, home=self.home) as old:
            self.api(**self.args)
            with self.assertRaisesRegex(RunError, "版本已变更"):
                old.call("role.grant", name="local", grant="manager")
        self.assertEqual(self.api()["version"], 2)
        self.assertIsNone(scope.mandate(self.db))
        with Session.open(self.db.id, home=self.home) as new:
            new.call("role.grant", name="local", grant="manager")

    def test_process_exit_either_side_of_commit(self):
        script = """
import os,sys,json
from tenon_runtime import revisions
from tenon_runtime.proof import ProofProject
from pathlib import Path
def crash(*args,**kwargs):
    os._exit(42)
if sys.argv[3]=='before':
    ProofProject.next=crash
else:
    revisions._finish=crash
revisions.dispatch(Path(sys.argv[1]),json.loads(sys.argv[2]))
"""
        for side in ("before", "after"):
            result = subprocess.run(
                [
                    sys.executable,
                    "-B",
                    "-c",
                    script,
                    str(self.home),
                    json.dumps(dict(self.args, run=self.db.id)),
                    side,
                ],
                timeout=20,
            )
            self.assertEqual(result.returncode, 42)
            self.assertTrue((self.db.path / "revision.pending").exists())
            snap = snapshot(self.home, self.db.id, interactive=True)
            self.assertFalse((self.db.path / "revision.pending").exists())
            self.assertEqual(snap["revision"], 1 if side == "before" else 2)
            self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertEqual(len(self.api()["history"]), 1)
        self.assertEqual(self.api(action="view", version=1)["problem"], "Original")

    def test_disk_full_and_denied_move_leave_old_state_intact(self):
        import errno

        old = self.api()
        delivery = self.db.path / "delivery.md"
        delivery.write_text("old", encoding="utf-8")
        real = revisions.write

        def fail(file, text):
            if file.name == "history.json":
                raise OSError(errno.ENOSPC, "full")
            real(file, text)

        with patch.object(revisions, "write", side_effect=fail), self.assertRaises(OSError):
            self.api(**self.args)
        self.assertEqual(self.api(), old)
        self.assertEqual(delivery.read_text(encoding="utf-8"), "old")
        original = Path.rename

        def denied(path, target):
            if path == delivery:
                raise PermissionError("denied")
            return original(path, target)

        with patch.object(Path, "rename", denied), self.assertRaises(PermissionError):
            self.api(**self.args)
        self.assertEqual(self.api(), old)
        self.assertFalse((self.db.path / "revision.pending").exists())
        self.assertTrue(recovery.inspect_run(self.db)["ok"])

    def test_ambiguous_history_and_live_project_are_separate(self):
        from tenon_runtime.state import encode

        config = dict(self.db.info()["config"], prior_proofs={"a#old": "A.old", "b#old": "B.old"})
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(config),))
        self.assertFalse(self.api()["candidates"])
        with self.assertRaisesRegex(RunError, "唯一"):
            self.api(**self.args, reuse={"old": "required"})
        other = commission.create(self.home, dict(problem="Other", system_env="basic"))
        active = Journal.select(self.home, other["id"])
        with active.lock():
            active.start()
            before = active.info()
            self.api(**self.args)
            self.assertEqual(active.info(), before)

    def test_reused_id_cannot_inherit_an_old_citation(self):
        from tenon_runtime import references

        def ref(action, **kw):
            return references.dispatch(self.home, dict(action=action, run=self.db.id, **kw))

        doc = ref("upload", file={"name": "source.md", "content": "Original"})
        ref("cite", id=doc["id"], goal="first", line=1)
        self.api(**self.args)
        self.assign("first")
        self.assertFalse(ref("detail", id=doc["id"])["citations"])
        self.assertEqual(self.api(action="view", version=1)["citations"][0]["goal"], "first")

    def test_rollback_and_guards(self):
        info = self.db.info()
        with self.db.lock(), self.assertRaises(RunError):
            self.api(**self.args)
        with self.assertRaises(RunError):
            self.api(**self.args, keep=["missing"])
        with (
            patch.object(ProofProject, "next", side_effect=RuntimeError("interrupted")),
            self.assertRaises(RuntimeError),
        ):
            self.api(**self.args)
        self.assertEqual(self.db.info()["config"], info["config"])
        self.assertTrue(recovery.inspect_run(self.db)["ok"])
        self.assertEqual(len(self.api()["items"]), 2)
        self.assertFalse((self.db.path / "revisions/v1").exists())
        self.api(**self.args)
        with self.db.connect(write=True) as db:
            db.execute("UPDATE events SET data='{}' WHERE kind='prepared'")
        self.assertFalse(recovery.inspect_run(self.db)["ok"])
