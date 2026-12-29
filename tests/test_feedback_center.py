"""User-wide feedback is opt-in at CLI/desktop startup, isolated in embedded workspaces."""

import base64
from concurrent.futures import ThreadPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon.portable import private_dir
from tenon_runtime import cli, feedback, pilot_images
from tenon_runtime.state import RunError


RUN = "20260101-120000-1234567890"
PNG = base64.b64decode(
    "iVBORw0KGgoAAAANSUhEUgAAAAQAAAAECAYAAACp8Z5+AAAAEklEQVR4nGNQDL79HxkzkC4AAM0wJOHfxc+uAAAAAElFTkSuQmCC"
)
OPTIONS = dict(
    run=RUN,
    source="doctor",
    goal="t",
    category="bug",
    priority="P1",
    title="依赖缺失",
    detail="核验失败",
    evidence="事件 13",
    fingerprint="stop:test",
)


class FeedbackCenterTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name).resolve()
        self.primary = root / "state" / "tenon"
        self.other = root / "workspace"
        env = patch.dict(
            os.environ,
            HOME=str(root),
            USERPROFILE=str(root),
            XDG_STATE_HOME=str(root / "state"),
            TENON_HOME=str(self.other),
        )
        env.start()
        self.addCleanup(env.stop)
        for key in ("TENON_FEEDBACK_HOME", "TENON_TOKEN_FILE", "TENON_PRACTICE"):
            os.environ.pop(key, None)

    def invoke(self, *args, home=None, code=0):
        flags = ["--home", str(home)] if home is not None else []
        out, err = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            self.assertEqual(cli.main(["--json", *flags, "feedback", *args]), code, err.getvalue())
        return json.loads((err if code else out).getvalue())

    def test_cli_shares_database_with_per_workspace_run_identity(self):
        add = (
            "add",
            "--run",
            RUN,
            "--category",
            "bug",
            "--priority",
            "P1",
            "--title",
            "t",
            "--detail",
            "d",
            "--evidence",
            "e",
        )
        primary = self.invoke(*add, home=self.primary)
        other = self.invoke(*add)
        self.assertNotIn("TENON_FEEDBACK_HOME", os.environ)
        self.assertNotIn("workspace", primary)
        self.assertNotEqual(primary["id"], other["id"])
        self.assertEqual(self.invoke(*add, home=self.other), other)
        self.assertFalse((self.other / "feedback").exists())
        self.assertNotEqual(primary["panel_id"], other["panel_id"])
        self.assertEqual([r["id"] for r in self.invoke("list")], [other["id"]])
        self.assertEqual([r["id"] for r in self.invoke("list", "--latest", "1", home=self.primary)], [1])
        self.assertEqual(len(self.invoke("list", "--all-workspaces", home=self.primary)), 2)
        self.invoke("list", "--all-workspaces", code=2)
        self.invoke("show", "2", "--all-workspaces", "--mark-read", home=self.primary, code=2)
        self.assertEqual([row["id"] for row in self.invoke("list", "--run", RUN)], [other["id"]])
        self.assertEqual([row["feedback_id"] for row in self.invoke("log", "--run", RUN)], [other["id"]])
        for action in [("show", "1"), ("log", "1"), ("set", "1", "--status", "accepted")]:
            self.assertIn("未找到", self.invoke(*action, code=2)["error"])
            self.assertIn("未找到", self.invoke(*action, "--run", RUN, code=2)["error"])
        self.assertEqual(self.invoke("show", "1", home=self.primary), primary)

    def test_local_and_practice_never_publish(self):
        local = feedback.submit(self.other, **OPTIONS)
        self.assertNotIn("workspace", local)
        self.assertFalse(self.invoke("list"))
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(self.invoke("show", "1"), local)
        feedback.configure()
        with patch.dict(os.environ, TENON_PRACTICE="1"):
            self.assertEqual(feedback.submit(self.other, **OPTIONS), local)
            self.assertEqual(self.invoke("show", "1"), local)
        self.assertFalse(self.invoke("list"))
        self.assertFalse(self.primary.exists())

    def manual(self, *files, home=None, code=0):
        return self.invoke(
            "add",
            "--run",
            "global",
            "--category",
            "ux",
            "--priority",
            "P3",
            "--title",
            "向导",
            "--detail",
            "现象",
            "--evidence",
            "复现步骤",
            *(part for path in files for part in ("--image", str(path))),
            home=home,
            code=code,
        )

    def test_exact_id_and_phrase_rank_above_mentions_and_scattered_words(self):
        for i, title in enumerate(("Mathlib 安装", "Mathlib 安装 1", "安装时检测 Mathlib 1")):
            feedback.collaborate(
                self.other, dict(title=title, detail="测试 1", request_id=f"q{i}"), channel="panel"
            )

        def ids(query):
            return [r["id"] for r in feedback.inbox(self.other, query=query)]

        self.assertEqual(ids("＃ １"), [1])
        self.assertEqual(ids("1"), [1, 3, 2])
        self.assertEqual(ids("mathlib 安装"), [2, 1, 3])
        self.assertEqual(feedback.inbox(self.primary, query="1"), [])

    def test_issue_retry_and_legacy_read(self):
        def submit(**changes):
            fields = dict(title="same", detail="text", request_id="form")
            return feedback.collaborate(self.other, fields | changes, channel="panel")["id"]

        first = submit()
        self.assertEqual(submit(), first)
        self.assertNotEqual(submit(author="Bob", tags=["UX"]), first)
        self.assertNotEqual(submit(request_id="another"), first)
        with self.assertRaises(RunError):
            submit(links=["issue:404"])
        with feedback._store(self.other, write=True) as db:
            db.execute("DROP TABLE events")
        self.assertEqual(feedback.inbox(self.other, first)["revision"], 0)
        self.assertEqual(len(feedback.inbox(self.other, query="same")), 3)

    def test_issue_one_thread_across_channels_private_and_stale_safe(self):
        os.environ["TENON_FEEDBACK_HOME"] = str(self.primary)
        with patch("sys.stdin", StringIO(json.dumps(dict(title="首次报告", detail="正文", tags=["预设"])))):
            first = self.invoke("issue", "--write")
        self.assertEqual(first["updates"][0]["channel"], "cli")
        n = first["id"]
        reply = dict(
            id=n,
            revision=first["revision"],
            message="补充核验",
            author="测试者",
            status="closed",
            quote=first["revision"],
            links=["commit:abc", "event:5", "entity:T03"],
        )
        feedback.collaborate(self.other, reply, channel="panel")
        for bad in (reply, dict(reply, identity="verified"), dict(reply, channel="model")):
            with self.assertRaises(RunError):
                feedback.collaborate(self.other, bad, channel="panel")
        self.assertEqual(self.invoke("issue", "--search", "测试者 entity:T03")[0]["id"], n)
        self.assertEqual(self.invoke("issue", "--search", "＃ １")[0]["id"], n)
        latest = self.invoke("issue", str(n))
        self.assertEqual(latest["updates"][0]["identity"], "declared")
        self.assertEqual(latest["status"], "closed")
        feedback.collaborate(
            self.other,
            dict(id=n, revision=latest["revision"], title="修订", status="unread"),
            channel="model",
            verified_actor="host-agent",
        )
        result = self.invoke("issue", str(n))
        self.assertEqual(result["updates"][0]["changes"]["title"], ["首次报告", "修订"])
        self.assertEqual(result["updates"][0]["identity"], "verified")
        self.assertEqual(result["links"], reply["links"])
        self.assertEqual(result["status"], "unread")
        self.invoke("set", str(n), "--note", "私密处理备注")
        self.assertNotIn("私密处理备注", str(self.invoke("issue", str(n))))
        self.assertEqual(self.invoke("issue", "--search", "私密处理备注"), [])
        self.assertEqual(self.invoke("issue", home=self.primary), [])
        for field in (dict(links=["issue:1"]), dict(links=["file:/tmp"]), dict(links=["issue:foo"])):
            with self.assertRaises(RunError):
                feedback.collaborate(self.primary, dict(title="x", detail="y", **field), channel="panel")
        self.assertEqual(self.invoke("issue", home=self.primary), [])

    def test_workspace_api_does_not_impersonate_model_or_grant_project_access(self):
        from tenon_runtime import Workspace

        ws = Workspace.open(self.other)
        first = ws.call("feedback.write", title="诊断", detail="用户提交")
        self.assertEqual(ws.call("feedback.issue", id=first["id"]), first)
        result = ws.call(
            "feedback.write", id=first["id"], revision=first["revision"], author="Pilot", message="已记录"
        )
        self.assertEqual(result["updates"][0]["channel"], "workspace")
        self.assertEqual(result["updates"][0]["identity"], "declared")
        self.assertEqual(ws.call("feedback.issue", search="Pilot 已记录")[0]["id"], first["id"])
        with self.assertRaises(RunError):
            ws.call("feedback.write", channel="model", verified_actor="X", title="test", detail="test")
        with patch.dict(os.environ, TENON_TOKEN_FILE="/no/delegated"):
            with self.assertRaises(RunError):
                ws.call("feedback.issue")

    def test_issue_import_rebases_quotes_and_links(self):
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            first = feedback.collaborate(self.other, dict(title="one", detail="A"), channel="panel")
            second = feedback.collaborate(
                self.other, dict(title="two", detail="B", links=["issue:1"]), channel="cli"
            )
            self.assertEqual(first["id"], 1)
            revision = feedback.inbox(self.other, second["id"])["revision"]
            feedback.collaborate(
                self.other, dict(id=2, revision=revision, quote=revision, message="答复"), channel="model"
            )
        self.manual(home=self.primary)
        self.invoke("import")
        result = self.invoke("issue", "3")
        self.assertEqual(result["links"], ["issue:2"])
        self.assertEqual(result["updates"][0]["quote"], result["updates"][1]["id"])

    def test_feedback_documents_round_trip_without_relaxing_path_redaction(self):
        url = "https://www.w3.org/TR/screen-capture/"
        note = f"参见 [公开规范]({url})后文。\n另参见《{url}》！"
        body = {"title": "参考文档", "detail": note, "request_id": "example"}
        item = feedback.collaborate(self.other, body, channel="panel")
        number = item["id"]
        old = feedback.inbox(self.other, number)
        feedback.collaborate(
            self.other, dict(id=number, revision=old["revision"], message=note), channel="panel"
        )
        result = feedback.inbox(self.other, number)
        self.assertEqual(result["updates"][0]["note"], note)
        self.assertEqual(result["detail"], note)
        self.assertEqual(len(feedback.inbox(self.other, query=url)), 1)
        self.assertEqual(feedback._feedback_text(f"{url}，/Users/local/test。"), f"{url}，…。")
        self.assertEqual(feedback._feedback_text("C:\\Private\\folder\n" + url), "…\n" + url)
        self.assertNotIn("abcdef", feedback._feedback_text(url + "\napi_key=abcdef"))
        self.assertNotIn(url[:20], feedback._feedback_text(url, 26))
        together = f"[A]({url})[B]({url})　后文。"
        self.assertEqual(feedback._feedback_text(together), together)
        self.assertEqual(feedback._feedback_text(f"姓名 a@example.invalid　{url}"), f"姓名 …　{url}")
        for unsafe in (
            url + "?token=private",
            url + "%2eprivate",
            "https://www.w3.org/TR/../private",
            "https://www.w3.org.invalid/TR/test",
            "https://user:pass@www.w3.org/TR/foo/",
            "http://127.0.0.1/a/b",
            "http://[::1]:8080/home",
            "file:///Users/site/a",
            "//private/path",
            "mailto:someone@example.com",
            "https://private/path_(v1)",
        ):
            with self.subTest(unsafe=unsafe):
                text = f"前文 [标题]({unsafe})。后文\n{url}"
                self.assertEqual(feedback._feedback_text(text), f"前文 [标题](链接已隐藏)。后文\n{url}")

    def test_settings_inbox_is_private_and_does_not_acknowledge(self):
        picture = self.other.parent / "shot.png"
        picture.write_bytes(PNG)
        number = self.manual(picture)["id"]
        with patch.dict(os.environ, TENON_FEEDBACK_HOME=str(self.primary)):
            self.assertEqual(feedback.inbox(self.primary), [])
            self.assertEqual([r["id"] for r in feedback.inbox(self.other)], [number])
            for image in (None, 0):
                with self.assertRaises(RunError):
                    feedback.inbox(self.primary, number, image=image)
            self.assertEqual(feedback.inbox(self.other, number, image=0), PNG)
            self.assertEqual(feedback.inbox(self.other, number)["images"], 1)
            self.assertEqual(self.invoke("show", str(number), "--peek")["status"], "unread")
            self.invoke("set", str(number), "--status", "accepted", "--note", "仅供内部调试")
            self.invoke("set", str(number), "--status", "implemented", "--note", "公开说明：本版已修复")
            result = feedback.inbox(self.other, number)
            self.assertNotIn("内部", str(result))
            self.assertNotIn(str(self.primary), str(result))
            self.assertEqual(result["updates"][0]["note"], "本版已修复")

    def test_admin_combines_explicit_local_ledgers_without_changing_them(self):
        self.manual(home=self.primary)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.manual()
        args = ["list", "--include-local", str(self.other)]
        self.invoke(*args, code=2)
        rows = self.invoke(*args, "--include-local", str(self.other), "--all-workspaces", home=self.primary)
        self.assertEqual(len(rows), 2)
        self.assertEqual(sum(bool(r.get("local")) for r in rows), 1)
        self.assertEqual([r["status"] for r in rows], ["unread"] * 2)
        self.assertEqual(len(self.invoke("list", "--all-workspaces", home=self.primary)), 1)

    def test_admin_discovers_owned_profiles_without_reopening_imported_issues(self):
        base = self.primary.parents[1] / ".local/share/tenon"
        one, two = (base / name / "workspace" for name in ("test", "other"))
        for folder in (one, two):
            private_dir(folder.parent, parents=True)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            for folder in (one, two, base / "test/releases/snapshot/workspace"):
                self.manual(home=folder)
            self.assertEqual(self.invoke("list", "--all-workspaces", home=self.primary), [])
        self.manual(home=self.primary)

        def listing(*args):
            return self.invoke("list", "--all-workspaces", *args, home=self.primary)

        self.assertEqual(len(self.invoke("list", home=self.primary)), 1)
        rows = listing("--include-local", str(one))
        self.assertEqual([r["id"] for r in rows], [1, 1, 1])
        self.assertEqual(len({r["panel_id"] for r in rows}), 3)
        self.assertEqual(len(listing("--latest", "2")), 2)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME=str(self.primary)):
            feedback.import_history(one)
            feedback.update(one, 2, status="implemented")
            self.assertEqual(len(feedback.inbox(one)), 1)
            self.assertEqual(len(feedback.inbox(self.primary)), 1)
        self.assertEqual(len(listing("--status", "unread")), 2)
        self.assertEqual(len(listing()), 3)
        self.assertTrue(all("fingerprint" not in r for r in listing()))
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(self.invoke("list", home=one)[0]["status"], "unread")
            one.rename(one.parent / "previous")
            self.manual(home=one)
        # Same directory, run and report content but a new independent panel identity.
        self.assertEqual(len(listing("--status", "unread")), 3)
        self.assertEqual(len(listing()), 4)

    @unittest.skipIf(os.name == "nt", "POSIX symlinks")
    def test_admin_discovery_skips_linked_workspaces_and_broken_receipts(self):
        base = self.primary.parents[1] / ".local/share/tenon"
        profile = base / "testing"
        private_dir(profile, parents=True)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.manual()
        folder = profile / "workspace"
        folder.symlink_to(self.other, target_is_directory=True)
        self.assertEqual(self.invoke("list", "--all-workspaces", home=self.primary), [])
        folder.unlink()
        self.other.rename(folder)
        # A moved panel fails the original identity check. Never rebind it on read.
        self.assertEqual(self.invoke("list", "--all-workspaces", home=self.primary), [])
        self.invoke("list", "--all-workspaces", "--include-local", str(folder), code=2, home=self.primary)

    def test_manual_images_are_private_copies_and_retries_are_idempotent(self):
        picture = self.other.parent / "安装 截图.png"
        picture.write_bytes(PNG)
        row = self.manual(picture, picture)
        self.assertEqual(row["source"], "manual")
        picture.unlink()
        self.assertEqual(self.manual(picture), row)
        result = self.invoke("show", str(row["id"]), "--peek")
        self.assertEqual(result["status"], "unread")
        self.assertEqual(len(result["images"]), 1)
        saved = Path(result["images"][0])
        self.assertEqual(saved.parent, self.primary / "feedback/images")
        self.assertEqual(saved.read_bytes(), PNG)
        self.assertFalse((self.other / "pilot").exists())
        self.assertEqual(len(self.invoke("log")), 1)
        same = self.manual(saved, home=self.primary)
        self.invoke("show", str(same["id"]), code=2)
        self.assertEqual(self.invoke("show", str(same["id"]), home=self.primary)["images"], result["images"])

    def test_manual_image_order_survives_deduplication_and_import(self):
        # Evidence is submitted in workflow order, not sorted by its digest.
        shots = sorted((b"before", b"after"), key=lambda s: sha256(s).hexdigest(), reverse=True)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            with patch.object(pilot_images, "read_png_file", side_effect=[*shots, shots[0]]):
                self.manual("first.png", "next.png", "first.png")
            local = self.invoke("show", "1", "--peek")["images"]
            self.assertEqual([Path(path).read_bytes() for path in local], shots)
        self.assertEqual(self.invoke("import")["added"], 1)
        imported = self.invoke("show", "1", "--peek")["images"]
        self.assertEqual([Path(path).read_bytes() for path in imported], shots)

    def test_manual_images_import_without_accessing_pilot(self):
        picture = self.other.parent / "shot.png"
        picture.write_bytes(PNG)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.manual(picture)
            saved = Path(self.invoke("show", "1")["images"][0])
            self.assertEqual(saved.parent, self.other / "feedback/images")
        self.assertFalse(self.primary.exists())
        self.assertFalse((self.other / "pilot").exists())
        self.assertEqual(self.invoke("import")["added"], 1)
        saved.unlink()
        self.assertEqual(Path(self.invoke("show", "1")["images"][0]).read_bytes(), PNG)
        self.assertEqual(self.invoke("import")["added"], 0)

    def test_manual_images_reject_invalid_and_indirect_files_as_a_unit(self):
        good = self.other.parent / "ok.png"
        good.write_bytes(PNG)
        bad = good.with_name("invalid.png")
        self.manual(bad, code=2)
        for content in (b"not an image", PNG[:-1], bytes(4 * 1024 * 1024 + 1)):
            bad.write_bytes(content)
            self.manual(good, bad, code=2)
        self.manual(*[good] * 5, code=2)
        if os.name != "nt":
            bad.unlink()
            bad.symlink_to(good)
            self.manual(bad, code=2)
        with self.assertRaises(RunError):
            feedback.submit(self.other, **OPTIONS, image_files=[good])
        with self.assertRaises(RunError):
            feedback.submit(self.other, **dict(OPTIONS, source="manual"), images=[sha256(PNG).hexdigest()])
        self.assertFalse(self.invoke("list"))
        self.assertFalse((self.primary / "feedback/images").exists())

    def test_concurrent_submissions_do_not_share_assessments_or_followups(self):
        feedback.configure()

        def submit(home):
            return feedback.submit(home, **OPTIONS)

        with ThreadPoolExecutor(max_workers=4) as pool:
            rows = list(pool.map(submit, [self.primary, self.other] * 4))
        self.assertEqual(len({row["id"] for row in rows}), 2)
        self.assertEqual(len(self.invoke("log")), 1)
        self.assertEqual(len(self.invoke("log", "--all-workspaces", home=self.primary)), 2)
        for home, row in zip((self.primary, self.other), rows):
            feedback.save_assessment(home, RUN, dict(metrics={}, feedback_ids=[row["id"]]))
        for home, row in zip((self.primary, self.other), rows):
            self.assertEqual(feedback.read_assessment(home, RUN)["feedback_ids"], [row["id"]])
        with patch.object(feedback, "_followup", return_value=[]) as followup:
            self.invoke("show", str(rows[1]["id"]), "--all-workspaces", home=self.primary)
            followup.assert_not_called()
            self.invoke("show", str(rows[1]["id"]))
            followup.assert_called_once()

    def screenshot(self, content):
        (self.other / "pilot").mkdir(parents=True, exist_ok=True)
        with patch.object(pilot_images, "_png", return_value=content):
            return pilot_images.attach(self.other, {"images": ["test"]})[0]["image"]

    def test_import_remaps_events_assessments_and_only_confirmed_images(self):
        key = self.screenshot(b"confirmed")
        self.screenshot(b"private")
        first = feedback.submit(self.other, **OPTIONS)
        feedback.update(self.other, first["id"], status="accepted", note="已采纳")
        fields = dict(OPTIONS, source="pilot", images=[key], fingerprint="pilot:test")
        legacy = feedback.submit(self.other, **fields)
        feedback.save_assessment(self.other, RUN, dict(metrics={}, feedback_ids=[1, 2]))
        feedback.configure()
        primary = feedback.submit(self.primary, **OPTIONS)
        self.assertEqual(primary["id"], 1)
        result = self.invoke("import")
        self.assertEqual(result, dict(added=2, existing=0, ids={"1": 2, "2": 3}, assessments=1))
        self.assertEqual(feedback.read_assessment(self.other, RUN)["feedback_ids"], [2, 3])
        self.assertEqual(self.invoke("show", "2")["status"], "accepted")
        self.assertEqual(self.invoke("log", "2")[-1]["note"], "已采纳")
        feedback.update(self.other, 2, run=RUN, status="implemented")
        self.assertEqual(self.invoke("import"), dict(added=0, existing=2, ids=result["ids"], assessments=0))
        self.assertEqual(len(self.invoke("log", "2")), 3)
        self.assertEqual(self.invoke("show", "2")["status"], "implemented")
        self.assertEqual(feedback.submit(self.other, **fields)["id"], 3)
        self.assertEqual(self.invoke("show", "1", home=self.primary), primary)
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(feedback.submit(self.other, **fields), legacy)
        pilot_images.image_path(self.other, key).unlink()
        self.invoke("show", "3", home=self.primary, code=2)
        path = Path(self.invoke("show", "3", "--all-workspaces", home=self.primary)["images"][0])
        self.assertEqual(path.read_bytes(), b"confirmed")
        self.assertEqual(list((self.primary / "feedback/images").iterdir()), [path])
        self.assertFalse((self.primary / "pilot").exists())

    def test_damaged_screenshot_never_creates_a_receipt_or_cross_workspace_read(self):
        key = self.screenshot(b"confirmed")
        feedback.configure()
        fields = dict(OPTIONS, source="pilot", images=[key], fingerprint="pilot:test")
        with self.assertRaises(RunError):
            feedback.submit(self.other.parent / "unrelated", **fields)
        pilot_images.image_path(self.other, key).write_bytes(b"changed")
        with self.assertRaises(RunError):
            feedback.submit(self.other, **fields)
        self.assertFalse(self.invoke("list"))
        self.assertFalse((self.primary / "feedback/images").exists())
        self.assertFalse((self.primary / "pilot").exists())

    def test_no_partial_migration_when_approved_image_is_missing(self):
        feedback.submit(self.other, **OPTIONS)
        fields = dict(
            OPTIONS, source="pilot", images=[sha256(b"missing").hexdigest()], fingerprint="pilot:test"
        )
        feedback.submit(self.other, **fields)
        self.invoke("import", code=2)
        self.assertFalse(self.invoke("list"))
        self.assertFalse(self.invoke("log"))
        with patch.dict(os.environ, TENON_FEEDBACK_HOME="local"):
            self.assertEqual(len(self.invoke("list")), 2)

    def test_identity_fails_closed_on_key_loss(self):
        from tenon.portable import write_private

        feedback.configure()
        first = feedback.submit(self.other, **OPTIONS)
        key = self.other / ".feedback-key"
        self.assertEqual(len(key.read_bytes()), 32)
        self.assertEqual(self.invoke("show", "1", "--peek"), first)
        prior = key.read_bytes()
        key.write_bytes(bytes(32))
        self.invoke("list", code=2)
        self.invoke("show", "1", code=2)
        self.invoke("set", "1", "--status", "accepted", code=2)
        key.unlink()
        with self.assertRaises(RunError):
            feedback.submit(self.other, **OPTIONS)
        self.assertFalse(key.exists())
        write_private(key, prior)
        self.assertEqual(feedback.submit(self.other, **OPTIONS), first)

    def test_old_ledger_is_scoped_before_first_write_and_keeps_receipts(self):
        feedback.configure()
        feedback.submit(self.primary, **OPTIONS)
        other = feedback.submit(self.other, **OPTIONS)
        with feedback._store(self.primary, write=True) as db:
            db.execute("DROP TABLE panels")
        (self.other / ".feedback-key").unlink()
        self.assertEqual([r["id"] for r in self.invoke("list")], [other["id"]])
        self.assertFalse((self.other / ".feedback-key").exists())
        self.assertEqual(feedback.submit(self.other, **OPTIONS)["id"], other["id"])
        self.assertEqual(len(self.invoke("log")), 1)
        self.assertTrue(self.invoke("list")[0]["panel_id"])
