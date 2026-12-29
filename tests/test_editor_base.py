"""Real editor session state with a synthetic, in-memory Lean transport."""

from contextlib import nullcontext
import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon_runtime.lean import LeanTools
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import BASIC_LAKEFILE
from tenon_runtime.session import Session


class EditorGuard(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        self.project = p = ProofProject(root, "plan.json", "t")
        p.workspaces = ["main"]
        p.plan.write_text(json.dumps(dict(goals={"t": {"statement": "T"}})))
        self.ws = ws = root / "main"
        (ws / "Main").mkdir(parents=True)
        (ws / "lakefile.toml").write_text(BASIC_LAKEFILE)
        (ws / "lean-toolchain").write_text("v1")
        (ws / "Main/A.lean").write_text("import Main.B\n")
        (ws / "Main/B.lean").write_text("import Init\n")
        self.target = p.targets["t"] = dict(workspace="main", decl="Main.t", file="Main/T.lean",
                                           header="import Main.A\ntheorem Main.t : True := by")
        self.s = s = Session.__new__(Session)
        s._project, s._lean, s.db = p, LeanTools(), Mock()
        s._queue = SimpleNamespace(read=nullcontext, checking=lambda *a, **kw: nullcontext())
        self.addCleanup(s._lean.close)

    @unittest.skipUnless(shutil.which("lake"), "needs Lean")
    def test_real_header_and_alternating_diagnostics(self):
        (self.ws / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
        self.target["header"] = "import Init\ntheorem Main.t : True := by"
        unused = self.ws / "Main/Unused.lean"
        unused.write_text("-- original")
        self.s._header_failure("t", self.target)
        for i in range(1, 8):
            if i == 4:
                unused.write_text("-- changed comment")
            body = "exact True.intro" if i % 2 else "exact unknownItem"
            data = self.s._lean.check(
                self.ws, self.target["file"], self.target["header"] + "\n  " + body + "\n",
                revision=self.s._editor_revision(self.project, "t", self.target),
            )
            self.assertTrue(data["reused"], i)
            self.assertEqual(data["ok"], bool(i % 2))
            if not i % 2:
                self.assertTrue(any("unknownItem" in d["message"] for d in data["diagnostics"]))

    @patch("tenon_runtime.lean.Server")
    def test_header_uses_guard_and_keeps_diagnostics(self, factory):
        server = factory.return_value
        server.proc.poll.return_value = None
        server.version = 1
        point = dict(line=1, character=1)
        bad = dict(message="unknown identifier", severity=1, range=dict(start=point, end=point))
        server.check.side_effect = [[bad], []] * 4
        original = self.target["header"]
        for i in range(256):
            (self.ws / f"Main/Other{i}.lean").write_text("-- A")
        with patch("tenon_runtime.session._interface_error", return_value=None) as classify:
            self.s._header_failure("t", self.target)
        first = classify.call_args.args[-1]
        seen = [(first["reused"], first["ok"], len(first["diagnostics"]))]
        for i in range(1, 8):
            if i == 4:
                (self.ws / "Main/Other0.lean").write_text("-- different")
            result = self.s._lean.check(
                self.ws, self.target["file"], original + f"\n  skip -- {i}\n",
                revision=self.s._editor_revision(self.project, "t", self.target),
            )
            seen.append((result["reused"], result["ok"], len(result["diagnostics"])))
        self.assertEqual(seen, [(i != 0, i % 2 == 1, int(i % 2 == 0)) for i in range(8)])
        self.assertEqual(factory.call_count, 1)

    def test_changed_input_or_unknown_disables_reuse(self):
        p = self.project
        initial = p.editor_base("t", self.target)
        self.assertIsNotNone(initial)
        self.assertEqual(initial, p.base("t"))
        for path, value in (("Main/A.lean", "import Init"), ("Main/B.lean", "import Init\n-- change"),
                            ("lean-toolchain", "v2"), ("lakefile.toml", BASIC_LAKEFILE + "moreLeanArgs=[]"),
                            ("lake-manifest.json", '{"packages":[{"type":"git","rev":"new"}]}')):
            f = self.ws / path
            old = f.read_bytes() if f.exists() else None
            f.write_text(value)
            self.assertNotEqual(initial, p.editor_base("t", self.target))
            f.unlink() if old is None else f.write_bytes(old)
        for header in ("import Main.Missing", "import Other", "import Main.A Main.B", "import «Main.A»"):
            self.assertIsNone(p.editor_base("t", dict(self.target, header=header)))
        (self.ws / "Main/B.lean").write_text("import Unknown")
        self.assertIsNone(p.editor_base("t", self.target))

    @patch("tenon_runtime.lean.Server")
    def test_race_discards_header_and_closes_server(self, factory):
        def change(*args, **kwargs):
            (self.ws / "Main/B.lean").unlink()
            return []
        factory.return_value.check.side_effect = change
        self.assertIsNone(self.s._header_failure("t", self.target))
        factory.return_value.close.assert_called_once_with(force=True)
        self.s.db.event.assert_not_called()

    def test_type_probe_and_fallback_without_queue(self):
        self.s._queue = None
        p = self.project
        with patch.object(p, "premises", return_value=[]):
            query = Mock()
            self.s._lookup(p, "t", "main", query, {}, None)
            version, current = query.call_args.kwargs["revision"]
            self.assertEqual(version, current())
            (self.ws / "Main/B.lean").unlink()
            self.assertIsNone(current())
            self.s._lookup(p, "t", "main", query, {}, None)
            self.assertIsNone(query.call_args.kwargs["revision"])
