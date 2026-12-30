"""Project-free regression tests. Stop at the environment-preparation boundary."""

from hashlib import sha256
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import commission, papers, pilot, pilot_drafts as drafts, references as refs
from tenon_runtime.state import RunError, encode, now


class CommissionSelection(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        with pilot._store(self.home) as db:
            db.execute("UPDATE preferences SET access='confirm'")
            self.key = pilot._thread(db, "", "", create=True)["id"]
            db.execute("UPDATE threads SET model_thread='test-context' WHERE id=?", (self.key,))
        self.params = dict(
            title="Notes",
            problem="Compare labels",
            mode="economy",
            strategy="auto",
            max_agents=4,
            system_env="basic",
        )
        self.other = dict(name="other.tex", content="earlier")
        self.a = dict(name="notes.tex", content="text")
        self.b = dict(name="notes.tex", content="revised")

    def add(self, *files, thread=None, card=None):
        with pilot._store(self.home) as db:
            return db.execute(
                "INSERT INTO messages(thread,time,role,text,card,files,names) VALUES(?,?,?,?,?,?,?)",
                (
                    thread or self.key,
                    now(),
                    "pilot" if card else "user",
                    "sample",
                    encode(card) if card else None,
                    encode(files),
                    encode([{"name": v["name"]} for v in files]),
                ),
            ).lastrowid

    def draft(self, files):
        card = drafts.make(self.home, "", self.params, files, {})
        with pilot._store(self.home) as db:
            drafts.save(db, self.key, None, card, "Review", files)
        return card["proposal"]

    def ask(self, action, **kwargs):
        return pilot.dispatch(self.home, dict(action=action, thread=self.key, **kwargs))

    def pdf(self, label, number=""):
        raw = b"%PDF-1.4\n" + label.encode() + b"\n%%EOF"
        entry = papers._save(
            self.home, raw, "sample.pdf.txt", "same transcription", "", format="pdf", pages=2, arxiv=number
        )
        return dict(
            name=entry["name"], content=entry["content"], origin=refs.receipt(self.home, entry)
        ), entry

    def test_no_implicit_files_including_pair_and_single(self):
        pair = [dict(name="arXiv-2601.00042v1." + ext, content=ext) for ext in ("pdf.txt", "tex")]
        action = dict(
            title="Notes", value="Compare", mode="economy", strategy="auto", max_agents=4, environment="basic"
        )
        for files in ([self.a], [self.a, self.other], pair):
            card = drafts.propose(self.home, "", action, {}, None, files)
            self.assertEqual(card["params"]["files"], [])
        card = drafts.propose(
            self.home, "", dict(action, attachments=["notes.tex"]), {}, None, [self.other, self.a]
        )
        self.assertEqual(card["params"]["files"], [drafts.reference(self.a)])
        with self.assertRaises(RunError):
            drafts.propose(self.home, "", dict(action, attachments=["notes.tex"]), {}, None, [self.a, self.b])

    def test_message_scope_and_handoff(self):
        first = self.add(self.other, self.a)
        last = self.add(self.b)

        def select(at, **kwargs):
            return self.ask("commission_file", at=at, name="notes.tex", **kwargs)

        self.assertEqual(select(first)["content"], "text")
        self.assertEqual(select(last)["content"], "revised")
        with self.assertRaises(RunError):
            select(first, key=drafts.reference(self.b)["key"])
        with pilot._store(self.home) as db:
            second = pilot._thread(db, "", "", create=True)["id"]
            db.execute("UPDATE threads SET handoff=? WHERE id=?", (first, self.key))
        for at in (first, self.add(self.a, thread=second)):
            with self.assertRaises(RunError):
                select(at)
            with self.assertRaises(RunError):
                self.library("attach", at=at, name="notes.tex")
        self.assertEqual(select(last)["content"], "revised")
        self.assertEqual(
            self.library("attached", items=[dict(at=first, name="notes.tex")]), {"added": [False]}
        )

    def test_pinned_pdf_same_text_name_different_originals(self):
        a, f1 = self.pdf("edition one", "2601.00042v1")
        b, f2 = self.pdf("edition two", "2601.00042v2")
        self.assertEqual(drafts.reference(a)["key"], drafts.reference(b)["key"])
        self.assertNotEqual(drafts.reference(a)["edition"], drafts.reference(b)["edition"])
        proposal = self.draft([a])
        self.add(b)
        self.assertEqual(self.ask("get_draft", proposal=proposal)["files"], [a])
        for file, entry in ((a, f1), (b, f2)):
            ref = drafts.manifest(self.home, [file])[0]
            self.assertEqual((ref["id"], ref["arxiv"], ref["pages"]), (entry["id"], entry["arxiv"], 2))
            self.assertEqual(self.ask("preview_file", **drafts.reference(file)), file)
            raw, *_ = refs.dispatch(
                self.home, dict(action="original", origin=file["origin"], digest=refs._hash(file["content"]))
            )
            self.assertEqual(sha256(raw).hexdigest(), entry["id"])
        with self.assertRaises(RunError):
            self.ask("preview_file", key=drafts.reference(a)["key"], edition="0" * 64)
        for bad in ([1], "x", "0" * 32):
            with self.assertRaises(RunError):
                drafts.manifest(self.home, [dict(a, origin=bad)])

    def test_selection_is_ordered_and_rechecked_at_submission(self):
        pdf, _ = self.pdf("figure")
        files = [self.a, pdf]
        manifest = [
            dict(name=f["name"], origin=f.get("origin", ""), digest=refs._hash(f["content"])) for f in files
        ]
        data = dict(self.params, files=files, selection=manifest)
        with (
            patch.object(commission, "_prepare", return_value={"id": "synthetic"}) as prepare,
            patch.object(commission, "_reserve") as reserve,
        ):
            for changed in (
                [self.b, pdf],
                [self.a],
                files[::-1],
                files + [self.other],
                [self.a, dict(pdf, origin=None)],
            ):
                with self.assertRaises(RunError):
                    commission.submit(self.home, dict(data, files=changed))
            prepare.assert_not_called()
            commission.submit(self.home, data)
            args, sent, _, intake, _ = prepare.call_args.args
            self.assertEqual(sent["files"], files)
            self.assertNotIn("selection", sent)
            self.assertEqual(intake["origins"], {pdf["name"]: pdf["origin"]})
            self.assertTrue(args.paused)
            reserve.assert_not_called()

    def test_background_preserves_thread_and_idempotent_receipt(self):
        self.add(self.other)
        proposal = self.draft([self.a])
        self.add(self.b)

        def call(**kw):
            return self.ask("confirm_draft", proposal=proposal, **kw)

        def accept(home, data, *, start, _receipt, background_setup, **kw):
            self.assertEqual(data["files"], [self.a])
            self.assertFalse(start)
            self.assertTrue(background_setup)
            self.assertNotIn("thread", kw)
            _receipt("paused")
            raise RunError("lost acknowledgement")

        with patch.object(commission, "create", side_effect=accept) as create:
            for kw in (dict(start=True, background=True), dict(background=1)):
                with self.assertRaises(RunError):
                    call(**kw)
            create.assert_not_called()
            with self.assertRaisesRegex(RunError, "lost acknowledgement"):
                call(background=True)
            self.assertEqual(call(background=True), dict(id="paused", background=True, applied=True))
            self.assertEqual(call(start=True), dict(id="paused", background=True, applied=True))
            self.assertEqual(create.call_count, 1)
        data = self.ask("read", confirmation=proposal)
        self.assertNotIn("confirmed", data)
        self.assertEqual(data["thread"]["id"], self.key)
        self.assertEqual(data["messages"][1]["card"]["project"], "paused")
        with pilot._store(self.home) as db:
            row = pilot._thread(db, "", self.key)
            self.assertEqual(row["model_thread"], "test-context")
            self.assertFalse(row["pending"])
            self.assertFalse(pilot._thread(db, "paused", "")["id"])

    def test_background_retries_and_then_another_project(self):
        ids = iter(("first", "second"))

        def accept(home, data, *, _receipt, **kw):
            value = next(ids)
            _receipt(value)
            return {"id": value}

        for document, name in ((self.a, "first"), (self.other, "second")):
            proposal = self.draft([document])
            opts = dict(proposal=proposal, background=True)
            with patch.object(commission, "create", side_effect=RunError("rejected")) as fail:
                with self.assertRaisesRegex(RunError, "rejected"):
                    self.ask("confirm_draft", **opts)
            with patch.object(commission, "create", side_effect=accept) as ok:
                self.assertEqual(self.ask("confirm_draft", **opts), dict(id=name, background=True))
            self.assertEqual(fail.call_args.args[1], ok.call_args.args[1])
            self.assertEqual(ok.call_args.args[1]["files"], [document])
        cards = self.ask("read")["messages"]
        self.assertEqual([m["card"]["project"] for m in cards], ["first", "second"])

    def test_main_action_enters_without_running(self):
        proposal = self.draft([])
        with (
            patch.object(commission, "_prepare", return_value={"id": "foreground"}) as prep,
            patch.object(commission, "_reserve") as reserve,
        ):
            self.ask("confirm_draft", proposal=proposal, start=False)
            prep.assert_called_once()
            reserve.assert_not_called()
        self.assertEqual(self.ask("read", confirmation=proposal)["confirmed"], "foreground")
        with pilot._store(self.home) as db:
            self.assertIsNone(pilot._thread(db, "foreground", self.key)["model_thread"])

    def library(self, op, **data):
        return refs.dispatch(self.home, dict(action=op, thread=self.key, run="@library", **data))

    def test_library_membership_per_version_and_context(self):
        a, _ = self.pdf("v1", "2601.00042v1")
        b, _ = self.pdf("v2", "2601.00042v2")
        slots = [dict(at=self.add(file), **drafts.reference(file)) for file in (a, b)]

        def check(*states):
            self.assertEqual(self.library("attached", items=slots), {"added": list(states)})

        check(False, False)
        first = self.library("attach", **slots[0])
        check(True, False)
        same = self.library("attach", **slots[0])
        self.assertEqual(same["id"], first["id"])
        second = self.library("attach", **slots[1])
        self.assertNotEqual(second["id"], first["id"])
        check(True, True)
        with pilot._store(self.home) as db:
            thread = pilot._thread(db, "project", "", create=True)["id"]
        local = dict(at=self.add(a, thread=thread), **drafts.reference(a))
        folder = self.home / "test-shelf"
        folder.mkdir()

        def project(op, **data):
            return refs._dispatch(
                self.home,
                dict(action=op, thread=thread, **data),
                folder,
                {"state": "preparing"},
                {},
                "project",
            )

        self.assertEqual(project("attached", items=[local]), {"added": [False]})
        project("attach", **local)
        self.assertEqual(project("attached", items=[local]), {"added": [True]})
        with self.assertRaises(RunError):
            project("attached", items=[slots[0]])
        self.library("remove", id=first["id"])
        check(False, True)
        self.assertEqual(project("attached", items=[local]), {"added": [True]})
        with self.assertRaises(RunError):
            self.library("attached", items=slots * 17)

    def test_complete_pair_and_no_partial_success(self):
        number = "2601.00042v1"
        pdf, item = self.pdf("quoted", number)
        tex = papers._save(self.home, b"source", "sample.tex", "source", "", format="tex")
        src = dict(name=tex["name"], content=tex["content"], origin=refs.receipt(self.home, tex))
        paper = dict(
            title="Paired paper",
            arxiv=number,
            url="https://arxiv.org/abs/" + number,
            files=[
                dict(drafts.reference(f), id=m["id"], format=m["format"])
                for f, m in ((src, tex), (pdf, item))
            ],
        )
        at = self.add(src, pdf, card=dict(type="research", papers=[paper]))
        opts = dict(at=at, **drafts.reference(src))
        self.library("attach", at=self.add(pdf), **drafts.reference(pdf))
        self.assertEqual(self.library("attached", items=[opts]), dict(added=[False]))
        self.library("attach", **opts)
        self.assertEqual(self.library("attached", items=[opts]), dict(added=[True]))
        tampered = dict(opts, edition="0" * 64)
        self.assertEqual(self.library("attached", items=[tampered]), dict(added=[False]))
        with self.assertRaises(RunError):
            self.library("attach", **tampered)

    def test_verified_editions_share_an_unchanged_file_without_merging_records(self):
        number = "2601.00042v"
        saved = []
        slots = []
        for ver in ("1", "2"):
            key = number + ver
            pdf, raw = self.pdf("chart " + ver, key)
            tex = papers._save(self.home, b"same bytes", "paired.tex", "shared text", "", format="tex")
            doc = dict(
                name=tex["name"], content=tex["content"], origin=refs.receipt(self.home, tex, {"arxiv": key})
            )
            paper = dict(
                title="Companion editions",
                arxiv=key,
                url="https://arxiv.org/abs/" + key,
                files=[
                    dict(drafts.reference(f), id=orig["id"], format=orig["format"])
                    for f, orig in ((doc, tex), (pdf, raw))
                ],
            )
            at = self.add(doc, pdf, card=dict(type="research", papers=[paper]))
            slots.append(dict(at=at, **drafts.reference(doc)))
            self.assertEqual(self.library("attached", items=slots)["added"], [True] * len(saved) + [False])
            saved.append(self.library("attach", **slots[-1])["id"])
        self.assertNotEqual(*saved)
        self.assertEqual(self.library("attached", items=slots)["added"], [True, True])
        for slot, key in zip(slots, saved):
            self.assertEqual(self.library("attach", **slot)["id"], key)
        self.library("remove", id=saved[0])
        self.assertEqual(self.library("attached", items=slots)["added"], [False, True])

    def tearDown(self):
        self.assertFalse(list(self.home.rglob("runtime.sqlite3")))
