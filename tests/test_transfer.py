"""Cross-workspace copies must be explicit, offline and disjoint."""

from contextlib import closing
from hashlib import sha256
import json
import os
from pathlib import Path, PureWindowsPath
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from tenon.portable import extended_path
from tenon_runtime import budget, collections, commission, monitor_report, recovery, references, transfer
from tenon_runtime.roles import Roles
from tenon_runtime.state import Journal, RunError, encode, run_ids


class TransferTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        self.src, self.dst = root / "source", root / "target"
        for mock in (
            patch("tenon_runtime.runtime.launch", side_effect=AssertionError("Auto launch")),
            patch.dict(os.environ, {"XDG_STATE_HOME": str(root / "state")}),
        ):
            mock.start()
            self.addCleanup(mock.stop)
        key = commission.create(self.src, dict(problem="True", title="Demo"))["id"]
        self.j = Journal.select(self.src, key)
        Roles(self.j)
        self.j.begin_turn("manager", "plan")
        self.j.event("token_usage", "manager", thread_id="old-session", total=700, last=700)
        self.j.end_turn("manager", 5, True)
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg.update(codex="/untrusted", token_file="obsolete", model="other", session_id="old-session")
            cfg["meter"].update(last_account="other", incomplete=True)
            db.execute("UPDATE run SET config=?", (encode(cfg),))
            db.execute("UPDATE agents SET thread_id='old-session'")
            db.execute("INSERT INTO role_actors VALUES('worker','human',0,NULL)")
        (self.j.path / "sessions").mkdir(exist_ok=True)
        (self.j.path / "sessions" / "private").write_text("secret")
        self.j.state("blocked")

    def archive(self):
        return transfer.package(self.src, self.j.id)

    def test_transfer_preserves_proof_and_debits_but_not_authority(self):
        group = collections.dispatch(self.src, dict(action="save", version=0, name="Projects"))["groups"][0]
        collections.attach(self.src, self.j.id, group["id"])
        original = self.j.database.read_bytes()
        result = transfer.unpack(self.dst, self.archive())
        self.assertNotEqual(result["id"], self.j.id)
        copy = Journal.select(self.dst, result["id"])
        self.assertEqual(copy.info()["state"], "blocked")
        self.assertIsNone(copy.info()["pid"])
        self.assertNotIn(copy.id, collections.read(self.dst)["members"])
        self.assertFalse((copy.path / "sessions").exists())
        self.assertEqual(list(copy.rows("SELECT name FROM role_actors")), [{"name": "local"}])
        self.assertFalse(copy.rows("SELECT * FROM agents WHERE thread_id IS NOT NULL"))
        self.assertNotIn(b"old-session", copy.database.read_bytes())
        self.assertEqual(
            copy.rows("SELECT thread,total FROM budget_threads"), [dict(thread="history-0", total=700)]
        )
        self.assertEqual(copy.thread_total("old-session"), 0)
        report = recovery.inspect_run(copy)
        self.assertTrue(report["ok"], report["issues"])
        cfg = copy.info()["config"]
        self.assertNotIn("last_account", cfg["meter"])
        self.assertNotIn("token_file", cfg)
        self.assertNotIn("session_id", cfg)
        self.assertNotEqual(cfg["model"], "other")
        self.assertNotEqual(cfg["codex"], "/untrusted")
        fork = monitor_report.summary(self.dst, copy.id)["fork"]
        self.assertEqual((fork["inherited_turns"], fork["inherited_tokens"]), (1, 700))
        self.assertEqual(fork["tokens"], 0)
        self.assertTrue(fork["partial"])
        self.assertEqual(original, self.j.database.read_bytes())

    def test_anonymous_high_water_is_not_the_sum_of_budget_debits(self):
        # Manual turns still advance the thread's total. Repeats and decreases
        # must not make the next request debit its earlier history a second time.
        for thread, total, limited in (
            ("old-session", 875, False),
            ("old-session", 945, True),
            ("old-session", 945, True),
            ("old-session", 920, True),
            ("other-thread", 100, True),
        ):
            self.j.begin_turn("manager", "plan", limited=limited)
            self.j.event("token_usage", "manager", thread_id=thread, total=total, last=1)
            self.j.end_turn("manager", 2, True)
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg.update(max_turns=130, min_remaining_percent=12)
            cfg["meter"].update(
                quota_account="other-account",
                quota_retry=100,
                windows=[dict(name="primary", remaining=50)],
                checked=90,
                observed_at=80,
            )
            db.execute("UPDATE run SET config=?", (encode(cfg),))
        clone = transfer.unpack(self.dst, self.archive())
        copy = Journal.select(self.dst, clone["id"])
        report = recovery.inspect_run(copy)
        self.assertTrue(report["ok"], report["issues"])
        self.assertNotIn(b"other-account", copy.database.read_bytes())
        self.assertEqual(
            sorted(r["total"] for r in copy.rows("SELECT total FROM budget_threads")), [100, 945]
        )
        with copy.connect() as db:
            limits = budget.snapshot(db)
        self.assertEqual((limits["turns"], limits["tokens"], limits["responses"]), (5, 870, 5))
        self.assertEqual((limits["max_turns"], limits["min_remaining_percent"]), (130, 12))
        with self.assertRaises(budget.RefreshQuota):
            copy.begin_turn("manager", "plan")
        with patch.object(budget, "_query_quota", return_value=([dict(name="primary", remaining=99)], None)):
            budget.refresh(copy, "offline")
        copy.begin_turn("manager", "plan")
        copy.event("token_usage", "manager", thread_id="new-session", total=225, last=225)
        copy.end_turn("manager", 2, True)
        fork = monitor_report.summary(self.dst, copy.id)["fork"]
        self.assertEqual((fork["inherited_tokens"], fork["tokens"]), (870, 225))
        self.assertEqual(self.j.info()["config"]["meter"]["tokens"], 870)

    def test_bad_source_is_not_normalized_or_exported(self):
        with self.j.connect(write=True) as db:
            db.execute("DELETE FROM budget_threads")
        with self.assertRaises(RunError):
            transfer.package(self.src, self.j.id)
        self.assertFalse(list(run_ids(self.dst)))

    def test_old_package_restores_only_the_empty_quota_cache(self):
        from io import BytesIO
        from zipfile import ZipFile

        data = transfer.package(self.src, self.j.id)
        name = "runs/" + self.j.id + "/runtime.sqlite3"
        path = self.dst.parent / "old.sqlite3"
        with ZipFile(BytesIO(data)) as archive:
            path.write_bytes(archive.read(name))
            with closing(sqlite3.connect(path)) as db:
                self.assertFalse(db.execute("SELECT * FROM budget_threads").fetchall())
                cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
                meter = cfg["meter"]
                self.assertEqual((meter.pop("windows"), meter.pop("observed_at")), ([], None))
                meter["quota_source"] = "old-provider"

                def old_package(**fields):
                    db.execute("UPDATE run SET config=?", (encode(dict(cfg, meter=dict(meter, **fields))),))
                    db.commit()
                    out = BytesIO()
                    with ZipFile(out, "w") as file:
                        for item in archive.namelist():
                            file.writestr(item, path.read_bytes() if item == name else archive.read(item))
                    return out.getvalue()

                for bad in (old_package(tokens=699), old_package(windows=[]), old_package(responses=0)):
                    with self.assertRaises(RunError):
                        transfer.unpack(self.dst, bad, expected=sha256(bad).hexdigest())
                self.assertFalse(list(run_ids(self.dst)))
                old = old_package()
        result = transfer.unpack(self.dst, old, expected=sha256(old).hexdigest())
        copy = Journal.select(self.dst, result["id"])
        report = recovery.inspect_run(copy)
        self.assertTrue(report["ok"], report["issues"])
        meter = copy.info()["config"]["meter"]
        self.assertEqual((meter["windows"], meter["observed_at"], meter["checked"]), ([], None, None))
        self.assertNotIn("quota_source", meter)
        self.assertEqual(meter["tokens"], 700)

    def test_import_title_preserves_custom_names_and_avoids_double_suffix(self):
        key = commission.create(self.src, dict(problem="True", title="Delta · 隔离副本"))["id"]
        data = transfer.package(self.src, key)
        for expected in ("Delta · 隔离副本", "Delta · 隔离副本 2"):
            result = transfer.unpack(self.dst, data)
            self.assertEqual(result["title"], expected)
        for title in ("审稿快照", "明确写入 副本 副本"):
            result = transfer.unpack(self.dst, data, title=title)
            self.assertEqual(Journal.select(self.dst, result["id"]).info()["config"]["title"], title)
        with self.assertRaises(RunError):
            transfer.unpack(self.dst, data, title=" " * 4)

    def test_portable_pdf_keeps_the_logical_upload_and_reads_older_imports(self):
        from tenon_runtime.monitor_data import snapshot

        name = "Delta.pdf.txt"
        lines = ["text"] * 2010
        lines[1938] = "【PDF 第 42 页】"
        lines[1939] = "Proposition 5.3"
        lines[1950] = "【PDF 第 43 页】"
        lines[1998] = "Proposition 5.4"
        content = "\r\n".join(lines)
        source = commission.create(self.src, dict(problem="Paper", files=[dict(name=name, content=content)]))
        data = transfer.package(self.src, source["id"])
        copy = Journal.select(self.dst, transfer.unpack(self.dst, data)["id"])
        self.assertEqual(Path(copy.info()["source"]), copy.path / "input/.uploads" / name)
        self.assertEqual(snapshot(self.dst, copy.id)["input"]["file"], name)
        paper = copy.path / "input/paper.tex"
        with copy.connect(write=True) as db:
            db.execute("UPDATE run SET source=?", (str(paper),))
        self.assertEqual(snapshot(self.dst, copy.id)["input"]["file"], name)
        self.assertEqual(copy.info()["source"], str(paper))
        self.assertEqual(commission.template(self.dst, copy.id)["files"][0]["content"], content)
        paper.write_text("Different text")
        self.assertEqual(snapshot(self.dst, copy.id)["input"]["file"], "paper.tex")

    def test_packaged_multi_file_source_keeps_combined_ranges(self):
        from tenon_runtime.monitor_data import snapshot

        files = [dict(name=name, content="same") for name in ("a.tex", "b.tex")]
        source = commission.create(self.src, dict(problem="Paper", files=files))
        result = transfer.unpack(self.dst, transfer.package(self.src, source["id"]))
        info = snapshot(self.dst, result["id"])["input"]
        self.assertEqual(info["file"], "paper.tex")
        self.assertEqual([r["name"] for r in info["ranges"]], ["a.tex", "b.tex"])

    def test_single_legacy_paper_keeps_logical_name_and_private_input(self):
        name = "论文, v1.tex"
        paper = self.j.path / "input/paper.tex"
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg["input"] = "paper"
            cfg.pop("files", None)
            db.execute("UPDATE run SET config=?,source=?", (encode(cfg), "/external/base/" + name))
        for content in ("first\nsecond\n", "first\r\nsecond\r\n"):
            with self.subTest(content=content):
                raw = content.encode("utf-8")
                paper.write_bytes(raw)
                clone = transfer.unpack(self.dst, self.archive())
                row = Journal.select(self.dst, clone["id"]).info()
                self.assertEqual(Path(row["source"]), self.dst / "runs" / clone["id"] / "input/paper.tex")
                self.assertEqual(Path(row["source"]).read_bytes(), raw)
                self.assertEqual(row["config"]["paper_name"], name)
                self.assertEqual(
                    commission.template(self.dst, clone["id"])["files"], [dict(name=name, content=content)]
                )

        with self.j.connect(write=True) as db:
            db.execute("UPDATE run SET source='input'")
        self.assertEqual(commission.template(self.src, self.j.id)["files"][0]["name"], "paper.tex")

    def test_export_rechecks_source_and_ignores_caches(self):
        from zipfile import ZipFile

        for name in (".lake", ".git"):
            folder = self.j.project / name
            folder.mkdir(exist_ok=True)
            (folder / "private.txt").write_text("secret")
        (self.j.project / ".DS_Store").write_text("other")
        with tempfile.TemporaryFile() as out:
            digest = transfer.package(self.src, self.j.id, out=out)
            with ZipFile(out) as archive:
                self.assertFalse(any(n.endswith(("private.txt", ".DS_Store")) for n in archive.namelist()))
            result = transfer.unpack(self.dst, out, expected=digest)
            self.assertNotEqual(result["id"], self.j.id)
        with self.j.lock(), self.assertRaises(RunError):
            self.archive()
        with patch.dict(os.environ, {"TENON_TOKEN_FILE": "x"}), self.assertRaises(RunError):
            self.archive()

    def test_transaction_and_revalidation(self):
        pending = self.j.path / "revision.pending"
        pending.touch()
        with self.assertRaisesRegex(RunError, "事务"):
            self.archive()
        pending.unlink()
        with (
            patch.object(transfer, "_copy_papers", side_effect=lambda *_: self.j.event("changed")),
            self.assertRaisesRegex(RunError, "更改"),
        ):
            self.archive()
        self.assertEqual(list(run_ids(self.dst)), [])

    @unittest.skipIf(os.name == "nt", "requires symlink permission")
    def test_link_escape_rejected(self):
        (self.j.project / "escape").symlink_to(self.j.path / "sessions" / "private")
        with self.assertRaisesRegex(RunError, "链接"):
            transfer.unpack(self.dst, self.archive())
        self.assertEqual(list(run_ids(self.dst)), [])

    def test_private_files_rejected(self):
        (self.j.project / "auth.json").write_text("{}")
        with self.assertRaisesRegex(RunError, "不支持"):
            self.archive()
        self.assertEqual(list(run_ids(self.dst)), [])

    def originals(self):
        raw = b"source PDF"
        text = "text"
        key = sha256(raw).hexdigest()
        src = self.src / "pilot" / "papers"
        src.mkdir(parents=True, exist_ok=True)
        (src / key).write_bytes(raw)
        origin = references.receipt(self.src, dict(id=key, format="pdf", content=text))
        (self.j.path / "input" / ".uploads").mkdir(exist_ok=True)
        (self.j.path / "input" / ".uploads" / "demo.txt").write_text(text)
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg.update(origins={"demo.txt": origin})
            db.execute("UPDATE run SET config=?", (encode(cfg),))
        with closing(sqlite3.connect(self.j.path / "references.sqlite3")) as db:
            db.execute("CREATE TABLE files(raw TEXT, digest TEXT, content TEXT)")
            db.execute("INSERT INTO files VALUES(?,?,?)", (key, sha256(text.encode()).hexdigest(), text))
            db.commit()
        return src, key, origin, text, raw

    def test_originals_and_digest(self):
        src, key, origin, text, raw = self.originals()
        (src / key).write_bytes(b"corrupt")
        with self.assertRaisesRegex(RunError, "校验"):
            transfer.unpack(self.dst, self.archive())
        self.assertEqual(list(run_ids(self.dst)), [])
        (src / key).write_bytes(raw)
        transfer.unpack(self.dst, self.archive())
        self.assertEqual(references._origin(self.dst, origin, text)["id"], key)
        self.assertEqual((self.dst / "pilot/papers" / key).read_bytes(), raw)

    def test_detached_chat_is_scoped_and_survives_reexport(self):
        from io import BytesIO
        from zipfile import ZipFile

        path = self.src / "pilot/history.sqlite3"
        path.parent.mkdir(exist_ok=True)
        with closing(sqlite3.connect(path)) as db:
            db.executescript(
                "CREATE TABLE threads(id,run,legacy); CREATE TABLE messages(id,thread,time,role,text);"
            )
            db.executemany(
                "INSERT INTO threads VALUES(?,?,?)",
                [("tid", self.j.id, 0), ("hidden", self.j.id, 1), ("other", "elsewhere", 0)],
            )
            db.executemany(
                "INSERT INTO messages VALUES(?,?,1,'user',?)",
                [(1, "tid", "selected"), (2, "hidden", "legacy-secret"), (3, "other", "different-project")],
            )
            db.commit()
        self.assertIn("chat", transfer.available(self.src, self.j.id))
        partial = transfer.package(self.src, self.j.id, parts=["chat"])
        with ZipFile(BytesIO(partial)) as archive:
            self.assertEqual(set(archive.namelist()), {"tenon.json", "share/chat.txt"})
            text = archive.read("share/chat.txt")
        self.assertIn(b"selected", text)
        for token in [b"legacy-secret", b"different-project", b"old-session", b"tid"]:
            self.assertNotIn(token, text)
        copied = transfer.unpack(self.dst, self.archive())["id"]
        self.assertEqual((self.dst / "runs" / copied / "project-chat.txt").read_bytes(), text)
        self.assertFalse((self.dst / "pilot/history.sqlite3").exists())
        with ZipFile(BytesIO(transfer.package(self.dst, copied))) as archive:
            self.assertEqual(archive.read(f"runs/{copied}/project-chat.txt"), text)

    def test_inspection_checks_identity_and_type_without_publishing(self):
        data = self.archive()
        with patch.object(commission, "duplicate", side_effect=AssertionError("published during inspection")):
            state = transfer.unpack(self.dst, data, readonly=True, inspect_only=True)
            self.assertEqual(state, {"confirm": True, "source_title": "Demo"})
            with self.assertRaises(RunError):
                transfer.unpack(self.dst, data, expected="0" * 64, inspect_only=True)
            selection = transfer.package(self.src, self.j.id, parts=["request"])
            result = transfer.unpack(self.dst, selection, inspect_only=True)
            self.assertEqual(result["shared"], ["request"])
            self.assertNotIn("confirm", result)
            self.assertNotIn("source_title", result)
        self.assertFalse(list(run_ids(self.dst)))

    def test_title_preview_legacy_backup_and_private_share(self):
        from io import BytesIO
        from zipfile import ZipFile

        title = "最优耦合 · <稿件> & 距离"
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            db.execute("UPDATE run SET config=?", (encode(dict(cfg, title=title)),))
        original = self.archive()
        legacy = BytesIO()
        with ZipFile(BytesIO(original)) as archive, ZipFile(legacy, "w") as out:
            self.assertEqual(json.loads(archive.read("tenon.json")), {"version": 1, "id": self.j.id})
            self.assertIn(title.encode(), archive.getinfo("tenon.json").comment)
            for item in archive.namelist():
                out.writestr(item, archive.read(item))
        for data in (original, legacy.getvalue()):
            info = transfer.unpack(self.dst, data, expected=sha256(data).hexdigest(), inspect_only=True)
            self.assertEqual(info, {"confirm": True, "source_title": title})
        with ZipFile(legacy, "a") as archive:
            archive.getinfo("tenon.json").comment = b"tenon-title=Wrong project"
            archive.writestr(f"runs/{self.j.id}/input/readme.txt", "note")
        mismatched = legacy.getvalue()
        with self.assertRaisesRegex(RunError, "名称与项目记录不一致"):
            transfer.unpack(self.dst, mismatched, expected=sha256(mismatched).hexdigest())
        with ZipFile(BytesIO(transfer.package(self.src, self.j.id, parts=["request"]))) as share:
            self.assertFalse(share.getinfo("tenon.json").comment)
        self.assertFalse(list(run_ids(self.dst)))

    def test_share_hints_are_limited_to_repeated_originals(self):
        from io import BytesIO
        from zipfile import ZipFile

        data = BytesIO()
        with ZipFile(data, "w") as archive:
            archive.writestr("tenon.json", encode(dict(version=2, parts=["references"])))
            for i, pages in enumerate(([1, 2, 3], [1, 2, 3, 4, 5, 6], [1, 3]), 1):
                base = f"share/references/{i:03d}-scan"
                archive.writestr(base + ".pdf", b"P" * i)
                archive.writestr(base + ".txt", "\n".join(f"【PDF 第 {n} 页】" for n in pages))
            archive.writestr("share/references/004-proof.tex", b"one")
            archive.writestr("share/references/005-proof.tex", b"two")
            archive.writestr("share/references/006-other.tex", b"unique")
        result = transfer.unpack(self.dst, data, expected=sha256(data.getvalue()).hexdigest(), readonly=True)
        versions = result["versions"]
        self.assertEqual(len(versions), 5)
        self.assertEqual(versions["references/001-scan.pdf"], dict(bytes=1, pages=3))
        self.assertEqual(versions["references/002-scan.pdf"], dict(bytes=2, pages=6))
        self.assertEqual(versions["references/003-scan.pdf"], dict(bytes=3))
        self.assertNotEqual(
            versions["references/004-proof.tex"]["tag"], versions["references/005-proof.tex"]["tag"]
        )
        self.assertFalse(list(run_ids(self.dst)))

    def test_read_only_import_never_publishes_even_with_a_renamed_full_backup(self):
        with self.assertRaises(RunError):
            transfer.unpack(self.dst, self.archive(), readonly=True)
        self.assertFalse(list(run_ids(self.dst)))

    def test_legacy_upload_without_shelf_is_readable_but_only_if_selected(self):
        from io import BytesIO
        from zipfile import ZipFile

        (self.j.path / "input/paper.tex").write_text("proof text")
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg.update(input="paper")
            db.execute("UPDATE run SET config=?", (encode(cfg),))
        self.assertIn("references", transfer.available(self.src, self.j.id))
        data = transfer.package(self.src, self.j.id, parts=["references"])
        with ZipFile(BytesIO(data)) as archive:
            self.assertEqual(archive.read("share/references/001-paper.tex"), b"proof text")
        data = transfer.package(self.src, self.j.id, parts=["request"])
        with ZipFile(BytesIO(data)) as archive:
            self.assertEqual(set(archive.namelist()), {"tenon.json", "share/request.txt"})

    def test_streamed_archives_enforce_limits_and_refuse_an_incomplete_stream(self):
        from io import BytesIO

        data = self.archive()
        with patch.object(transfer, "PACKAGE_LIMIT", len(data) - 1), self.assertRaises(RunError):
            transfer.unpack(self.dst, BytesIO(data))
        with self.assertRaises(RunError):
            transfer.unpack(self.dst, BytesIO(data[:-8]), expected=sha256(data[:-8]).hexdigest())
        with patch.object(transfer, "_MAX_FILES", 1), self.assertRaises(RunError):
            transfer.unpack(self.dst, BytesIO(data))
        self.assertFalse(list(run_ids(self.dst)))

    def test_readonly_archive_filters_empty_private_and_invalid_selections(self):
        from io import BytesIO
        from zipfile import ZipFile

        for parts in ([], ["missing"], ["chat"], ["results"], ["request", "request"]):
            with self.assertRaises(RunError):
                transfer.package(self.src, self.j.id, parts=parts)
        data = transfer.package(self.src, self.j.id, parts=["request", "log"])
        result = transfer.unpack(self.dst, data)
        self.assertNotIn("id", result)
        self.assertEqual(result["files"], 2)
        self.assertEqual(result["entries"], ["log.jsonl", "request.txt"])
        with ZipFile(BytesIO(data)) as archive:
            self.assertEqual(set(archive.namelist()), {"tenon.json", "share/request.txt", "share/log.jsonl"})
            self.assertNotIn(b"old-session", archive.read("share/log.jsonl"))
        for name in ("share/../request.txt", "share/chat.txt", "runs/a/project/a.lean"):
            out = BytesIO(data)
            with ZipFile(out, "a") as archive:
                archive.writestr(name, b"extra")
            with self.assertRaises(RunError):
                transfer.unpack(self.dst, out, expected=sha256(out.getvalue()).hexdigest())
        self.assertFalse(list(run_ids(self.dst)))

    def test_share_references_are_readable_originals(self):
        from io import BytesIO
        from zipfile import ZipFile

        _, _, _, text, raw = self.originals()
        with closing(sqlite3.connect(self.j.path / "references.sqlite3")) as db:
            db.executescript(
                "ALTER TABLE files ADD COLUMN fmt TEXT DEFAULT 'pdf';ALTER TABLE files ADD COLUMN name TEXT DEFAULT '../demo.pdf';"
            )
        data = transfer.package(self.src, self.j.id, parts=["references"])
        with ZipFile(BytesIO(data)) as archive:
            self.assertEqual(archive.read("share/references/001-demo.txt"), text.encode())
            self.assertEqual(archive.read("share/references/001-demo.pdf"), raw)
        manifest = transfer.unpack(self.dst, data)
        self.assertEqual(manifest["shared"], ["references"])
        self.assertEqual(manifest["entries"], ["references/001-demo.pdf", "references/001-demo.txt"])
        self.assertEqual(manifest["bytes"], len(raw) + len(text.encode()))
        self.assertFalse(list(run_ids(self.dst)))

    def test_duplicate_cleanup_preserves_windows_volume_and_share(self):
        for folder, expected in (
            (r"C:\用户\runs", r"\\?\C:\用户\runs"),
            (r"\\server\share\runs", r"\\?\UNC\server\share\runs"),
            (r"\\?\C:\用户\runs", r"\\?\C:\用户\runs"),
        ):
            with self.subTest(folder=folder):
                self.assertEqual(str(extended_path(PureWindowsPath(folder))), expected)

    def test_publish_failure_does_not_leak_originals_or_new_checkpoint(self):
        from tenon_runtime import checkpoints

        self.originals()
        self.j.state("completed")
        papers = self.dst / "pilot/papers"
        backups = self.dst / "checkpoints"
        data = transfer.package(self.src, self.j.id)

        def fail(phase):
            if phase == "publish":
                self.assertFalse(papers.exists())
                raise RunError("abort")

        with self.assertRaisesRegex(RunError, "abort"):
            transfer.unpack(self.dst, data, progress=fail)

        def save(journal, _):
            checkpoints.checkpoint(journal, automatic=True)

        rename = Path.rename
        published = []

        def fail_rename(path, target):
            if target.parent == self.dst / "runs":
                self.assertEqual(len(list(papers.iterdir())), 2)
                backup = backups / target.name
                self.assertTrue(backup.is_dir())
                # This newly staged snapshot has no previous hard-linked objects.
                # On rollback it moves back under the longer duplicate directory.
                obj = next(p for p in backup.glob("*/*") if len(p.name) == 64)
                obj.chmod(0o400)
                published.append(target.name)
                raise OSError("rename failed")
            return rename(path, target)

        with patch.object(commission, "_ensure_dependency_checkpoint", save):
            with patch.object(Path, "rename", fail_rename), self.assertRaises(RunError):
                transfer.unpack(self.dst, self.archive())
            self.assertEqual(len(published), 1)
            self.assertFalse(list((self.dst / "runs").glob(".tenon-duplicate-*")))
            with (
                patch.object(Journal, "register_location", side_effect=OSError) as register,
                self.assertRaises(RunError),
            ):
                transfer.unpack(self.dst, self.archive())
            register.assert_called_once()
            self.assertFalse(list((self.dst / "runs").glob(".tenon-duplicate-*")))
            self.assertFalse(list(papers.iterdir()))
            self.assertFalse(list(backups.iterdir()))
            self.assertFalse(list(run_ids(self.dst)))
            result = transfer.unpack(self.dst, self.archive())
            self.assertTrue((backups / result["id"]).is_dir())
            self.assertEqual(len(list(papers.iterdir())), 2)

    def test_failure_preserves_existing_and_concurrently_replaced_originals(self):
        src, key, origin, _, raw = self.originals()
        papers = self.dst / "pilot/papers"
        papers.mkdir(parents=True)
        existing = papers / (origin + ".origin")
        existing.write_bytes((src / existing.name).read_bytes())
        previous = existing.stat()

        def fail():
            temp = papers / "other"
            temp.write_bytes(raw)
            temp.replace(papers / key)
            raise OSError("failed registration")

        with patch.object(Journal, "register_location", side_effect=fail), self.assertRaises(RunError):
            transfer.unpack(self.dst, self.archive())
        self.assertTrue(os.path.samestat(existing.stat(), previous))
        self.assertEqual((papers / key).read_bytes(), raw)
        self.assertFalse(list(run_ids(self.dst)))

    def test_package_is_not_self_authorizing_and_is_offline(self):
        from io import BytesIO
        from zipfile import ZipFile

        group = collections.dispatch(self.dst, dict(action="save", version=0, name="Imports"))["groups"][0]
        data = transfer.package(self.src, self.j.id)
        with ZipFile(BytesIO(data)) as archive:
            self.assertFalse(any("/sessions/" in name or "/.lake/" in name for name in archive.namelist()))
            journal = archive.read("runs/" + self.j.id + "/runtime.sqlite3")
            for value in (b"old-session", b"/untrusted", b"obsolete"):
                self.assertNotIn(value, journal)
        with self.assertRaises(RunError):
            transfer.unpack(self.dst, data + b"changed")
        with self.assertRaises(RunError):
            transfer.unpack(self.dst, data, expected="a" * 64)
        local = transfer.unpack(self.dst, data, collection=group["id"])
        self.assertEqual(collections.read(self.dst)["members"][local["id"]], group["id"])
        with patch.dict(os.environ, {"XDG_STATE_HOME": str(self.dst / "foreign")}):
            with self.assertRaisesRegex(RunError, "SHA-256"):
                transfer.unpack(self.dst, data)
            with self.assertRaises(RunError):
                transfer.unpack(self.dst, data, expected=sha256(data).hexdigest()[:16])
            remote = transfer.unpack(self.dst, data, expected=sha256(data).hexdigest())
        self.assertNotEqual(remote["id"], local["id"])
        copy = Journal.select(self.dst, remote["id"])
        self.assertEqual(copy.info()["state"], "blocked")
        self.assertEqual(copy.info()["config"]["duplicated_from"], self.j.id)
        self.assertFalse(copy.info()["pid"])
        self.assertFalse(copy.rows("SELECT * FROM role_actors WHERE name != 'local'"))
        self.assertFalse(copy.rows("SELECT * FROM agents WHERE thread_id is not null"))

    def test_even_explicitly_confirmed_archives_cannot_supply_external_paths_or_executables(self):
        from io import BytesIO
        from zipfile import ZipFile, ZipInfo

        data = transfer.package(self.src, self.j.id)
        with patch("tenon_runtime.transfer._MAX_EXPANDED", 10), self.assertRaises(RunError):
            transfer.unpack(self.dst, data)
        for value in (
            "../escape",
            "sessions/key",
            "project/.git/config",
            "project/run.exe",
            "project/alt:stream.lean",
            "project/CON.lean",
            "project/.env/secret.txt",
            "project/x.lean",
            "project/symlink.lean",
        ):
            with self.subTest(name=value):
                file = BytesIO(data)
                with ZipFile(file, "a") as out:
                    entry = ZipInfo("runs/" + self.j.id + "/" + value)
                    if value.endswith("x.lean"):
                        entry.external_attr = 0o100755 << 16
                    if value.endswith("symlink.lean"):
                        entry.external_attr = 0o120777 << 16
                    out.writestr(entry, b"test")
                with self.assertRaises(RunError):
                    transfer.unpack(self.dst, file.getvalue(), expected=sha256(file.getvalue()).hexdigest())
        self.assertFalse(list(run_ids(self.dst)))

    def test_revision_session_is_not_carried_over(self):
        rev = self.j.path / "revisions" / "v1"
        (rev / "sessions").mkdir(parents=True)
        (rev / "sessions" / "test").write_text("secret")
        (rev / "history.json").write_text("{}")
        with self.j.connect(write=True) as db:
            cfg = json.loads(db.execute("SELECT config FROM run").fetchone()[0])
            cfg.update(revisions=[dict(version=1)])
            db.execute("UPDATE run SET config=?", (encode(cfg),))
        copy = transfer.unpack(self.dst, self.archive())
        archive = Journal.select(self.dst, copy["id"]).path / "revisions/v1"
        self.assertTrue((archive / "history.json").is_file())
        self.assertFalse((archive / "sessions").exists())
