"""An authorized preview must not invalidate an in-flight saved bundle. In memory only."""
from contextlib import nullcontext
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import declarations
from tenon_runtime.session import DraftChanged, RunError, StaleCandidate
from tenon_runtime.state import encode
if __package__:
    from .test_bundle_pages_memory import Memory
else:
    from test_bundle_pages_memory import Memory


class PublicationPreview(unittest.TestCase):
    def case(self):
        f = Memory(body="x", parts=[dict(decl=k,body=k) for k in "uv"])
        self.addCleanup(f.mem.close)
        with f.mem as db:
            db.execute("ALTER TABLE jobs ADD COLUMN result")
            db.execute("UPDATE drafts SET author='prover:t', diagnostics='{}'")
            data = f.head()
            result = {k: data[k] for k in ("proof", "revision", "base", "parts", "modules", "reuse")}
            db.execute("UPDATE jobs SET state='applying',result=?", (encode(result),))
        f.s._submission = result
        f.candidate = dict(result,author="prover:t")
        m = f.worker()
        m.actor = m.roles.internal("director:q")
        m.task = m.workspace = None
        m._queue = SimpleNamespace(checking=lambda *a, **k:nullcontext(), read=nullcontext)
        f.preview = lambda: m._model_call("lean.check", task="t", workspace="w")
        return f

    def setUp(self):
        stub = patch.object(declarations, "support_modules", lambda t: t["modules"])
        stub.start()
        self.addCleanup(stub.stop)

    def test_preview_does_not_touch_held_row_or_replay(self):
        for passed in (False, True):
            with self.subTest(passed=passed):
                f = self.case()
                before = f.head()
                guard = f.s._bundle_publication_guard(f.candidate)
                f.check.return_value = dict(ok=passed, diagnostics=[])
                reply = f.preview()
                self.assertIs(reply["ok"], passed)
                self.assertEqual(f.head(), before)
                self.assertIs(reply["diagnostics_saved"], False)
                self.assertTrue(reply["notice"])
                f.check.assert_called_once()
                marker = Mock()
                guard()
                marker()
                marker.assert_called_once_with()

    def test_no_presumption_from_incomplete_or_different_delivery(self):
        for field in ("base", "proof", "revision", "parts", "modules", "reuse", "premises",
                      "missing", "other", "invalid", "duplicate"):
            with self.subTest(field=field):
                f = self.case()
                data = dict(f.s._submission)
                if field == "other":
                    f.mem.execute("UPDATE jobs SET workspace='z'")
                elif field == "duplicate":
                    f.mem.execute("INSERT INTO jobs SELECT 4,goal,workspace,agent,state,nonce,result FROM jobs")
                elif field == "invalid":
                    f.mem.execute("UPDATE jobs SET result='{'")
                elif field == "missing":
                    f.mem.execute("UPDATE jobs SET result=NULL")
                else:
                    data[field] = ["p"] if field=="premises" else None
                    f.mem.execute("UPDATE jobs SET result=?", (encode(data),))
                f.mem.commit()
                reply = f.preview()
                self.assertNotIn("diagnostics_saved",reply)
                self.assertEqual(f.head()["diagnostics"],encode(reply))
                f.check.assert_called_once()

    def test_original_guard_still_rejects_changes(self):
        for sql in ("UPDATE drafts SET diagnostics=NULL", "UPDATE drafts SET author='z'",
                    "UPDATE jobs SET state='released'", "UPDATE jobs SET result=NULL"):
            with self.subTest(sql=sql):
                f = self.case()
                guard = f.s._bundle_publication_guard(f.candidate)
                f.preview()
                f.mem.execute(sql)
                f.mem.commit()
                with self.assertRaises((StaleCandidate,RunError)):
                    guard()
                f.check.assert_called_once()

    def test_revision_race_remains_a_failure(self):
        f = self.case()
        def changed(*a,**kw):
            f.mem.execute("UPDATE drafts SET revision=8")
            f.mem.commit()
            return dict(ok=True,diagnostics=[])
        f.check.side_effect=changed
        with self.assertRaises(DraftChanged):
            f.preview()
        self.assertEqual((f.head()["revision"],f.head()["diagnostics"]), (8,"{}"))
        f.check.assert_called_once()


if __name__ == "__main__":
    unittest.main()
