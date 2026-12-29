"""Reading identity vs. trial identity. Synthetic SQLite memory markers only."""
import json
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import declarations, session
from tenon_runtime.state import encode, RunError
if __package__:
    from .test_bundle_pages_memory import Memory, keep
else:
    from test_bundle_pages_memory import Memory, keep


class ReadDiagnostics(unittest.TestCase):
    def setUp(self):
        support = patch.object(declarations, "support_modules", lambda target: target["modules"])
        support.start()
        self.addCleanup(support.stop)

    def pair(self, **kwargs):
        f = Memory(**kwargs)
        self.addCleanup(f.mem.close)
        config = dict(revision=2, management="layered", context_scope="branch")
        f.mem.execute("UPDATE run SET config=?", (encode(config),))
        f.mem.commit()
        f.db.info = lambda: dict(state="running", config=config)
        f.inputs.goal = "root"
        f.inputs.load_plan = lambda: SimpleNamespace(
            contains=lambda root, item: root == "root" and item in ("t", "q", "root")
        )
        m = f.worker()
        m.actor = m.roles.internal("manager:q")
        m.task = m.workspace = None

        def diagnose(ok=True):
            m._lean.check = Mock(return_value=dict(ok=ok, diagnostics=[]))
            result = m._model_call("lean.check", task="t", workspace="w")
            m._lean.check.assert_called_once()
            self.assertEqual(f.head()["diagnostics"], encode(result))

        return f, diagnose

    def read(self, f):
        cursor = None
        while True:
            _, page = f.s._read_bundle(paged=True, cursor=cursor)
            cursor = page.get("cursor")
            if not cursor:
                return keep(page)

    def test_latest_diagnostic_is_archived_not_inherited(self):
        for opts in ({}, dict(modules=[], parts=[]),
                     dict(body="x", parts=[dict(decl=x, body=x) for x in "uv"])):
            with self.subTest(fields=tuple(opts)):
                f, diagnose = self.pair(**opts)
                args = self.read(f)
                diagnose(ok=False)
                source = dict(f.mem.execute("SELECT * FROM drafts").fetchone())
                f.s._keep_bundle(args)
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                f.check.assert_called_once()
                head = f.head()
                self.assertEqual((head["revision"], head["author"], head["diagnostics"]), (8, "prover:t", None))
                archive = f.mem.execute("SELECT source FROM draft_handoff_history").fetchall()
                self.assertEqual([json.loads(row[0]) for row in archive], [source])
                self.assertEqual([r[0] for r in f.mem.execute("SELECT kind FROM events")], ["draft_handoff"])
                self.assertFalse(any(kw.get("tool") == "proof.submit" for _, kw in f.events))

    def test_successful_diagnostic_cannot_replace_current_trial_or_digest(self):
        for reason in ("trial", "digest", "base"):
            with self.subTest(reason=reason):
                f, diagnose = self.pair()
                args = self.read(f)
                diagnose()
                before = f.head()
                if reason == "trial":
                    f.check.return_value = dict(ok=False, diagnostics=[])
                if reason == "base":
                    f.inputs.base = lambda *a: "new"
                preview = (lambda *a: "different") if reason == "digest" else session.preview
                with patch.object(session, "preview", preview), self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                self.assertEqual(f.check.call_count, int(reason != "base"))
                self.assertEqual(f.head(), before)
                self.assertFalse(f.mem.execute("SELECT 1 FROM events").fetchone())

    def test_only_diagnostics_can_change_before_trial(self):
        for final in (False, True):
            for sql in (
                "UPDATE drafts SET updated='later'", "UPDATE drafts SET revision=8",
                "UPDATE drafts SET author='third'", "UPDATE drafts SET proof='changed'",
                "UPDATE drafts SET parts=json_set(parts,'$[1].body','different')",
                "UPDATE drafts SET blocks=json_set(blocks,'$.reuse[0]','other')",
                "UPDATE drafts SET blocks=json_set(blocks,'$.modules[0].header','new')",
                "ALTER TABLE drafts ADD COLUMN future", "UPDATE jobs SET nonce='different'",
                "UPDATE jobs SET workspace='v'", "UPDATE jobs SET agent='other'",
                "UPDATE run SET config='{\"revision\":3}'",
                "INSERT INTO jobs VALUES(4,'t','w','other','conditional','c')",
            ):
                with self.subTest(final=final, sql=sql):
                    f, diagnose = self.pair()
                    token = self.read(f) if final else f.s._read_bundle(paged=True)[1]["cursor"]
                    diagnose()
                    f.mem.execute(sql)
                    f.mem.commit()
                    with self.assertRaises((RunError, session.ProofError)):
                        if final:
                            f.s._keep_bundle(token)
                        else:
                            f.s._read_bundle(paged=True, cursor=token)
                    f.check.assert_not_called()
                    self.assertIsNone(f.s._bundle)
                    self.assertIsNone(f.s._bundle_page)
                    self.assertFalse(f.mem.execute("SELECT 1 FROM events").fetchone())

    def test_diagnostic_change_during_trial_or_before_write_rejects(self):
        for stage in ("trial", "write"):
            with self.subTest(stage=stage):
                f, diagnose = self.pair()
                args = self.read(f)
                original = f.head()
                save = f.s._save_draft

                def interpose(*a, **kw):
                    diagnose()
                    return save(*a, **kw) if stage == "write" else dict(ok=True, diagnostics=[])

                if stage == "write":
                    f.s._save_draft = interpose
                else:
                    f.check.side_effect = interpose
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                with self.assertRaises(RunError):
                    f.s._keep_bundle(args)
                f.check.assert_called_once()
                self.assertEqual([k for k, v in f.head().items() if v != original[k]], ["diagnostics"])
                self.assertFalse(f.mem.execute("SELECT 1 FROM events").fetchone())
                self.assertIsNone(f.s._taking)

    def test_publication_guard_still_compares_complete_rows(self):
        f, _ = self.pair()
        f.mem.execute("ALTER TABLE jobs ADD COLUMN result")
        f.mem.execute("UPDATE drafts SET author='prover:t'")
        head = f.head()
        data = {key: head[key] for key in ("proof", "base", "revision", "parts", "modules", "reuse")}
        f.mem.execute("UPDATE jobs SET state='applying',result=?", (encode(data),))
        f.mem.commit()
        f.s._submission = data
        guard = f.s._bundle_publication_guard(dict(data, author="prover:t"))
        guard()
        f.mem.execute("UPDATE drafts SET diagnostics='{}'")
        f.mem.commit()
        with self.assertRaises(session.StaleCandidate):
            guard()


if __name__ == "__main__":
    unittest.main()
