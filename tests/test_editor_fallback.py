"""Content uncertainty in unscoped editor sessions. No compiler or model."""
import unittest
from pathlib import Path
from unittest.mock import patch

from tenon_runtime.lean import LeanError, LeanInputsChanged
from tempfile import TemporaryDirectory
from tenon_runtime.lean import LeanTools


class FallbackTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.ws = Path(tmp.name).resolve()
        (self.ws / "Main").mkdir()
        (self.ws / "lakefile.toml").write_bytes(b'name = "Demo"\n')
        (self.ws / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.35.0\n")
        self.target = dict(file="Main/T.lean", header="import Main.A\ntheorem demo : True := by")
        self.tools = LeanTools(timeout=30)
        self.addCleanup(self.tools.close)
        self.direct = self.ws / "Main/A.lean"
        self.dep = self.ws / "Main/B.lean"
        self.direct.write_bytes(b"import Main.B -- non-simple\n")
        self.dep.write_bytes(b"def b : Nat := 0\n")
        server = patch("tenon_runtime.lean.Server")
        self.server = server.start().return_value
        self.addCleanup(server.stop)
        self.server.version = 1
        self.server.proc.poll.return_value = None
        self.server.check.return_value = []

    def check(self, extra=""):
        return self.tools.check(self.ws, self.target["file"], self.target["header"] + "\n  skip\n" + extra)

    def test_identical_stat_data_cannot_hide_source_or_config_change(self):
        paths = [self.dep, self.direct, self.ws / "lean-toolchain", self.ws / "lakefile.toml"]
        manifest = self.ws / "lake-manifest.json"
        manifest.write_bytes(b'{"packages":[],"name":"x"}')
        paths.append(manifest)
        frozen = {p: p.stat() for p in paths}
        real = Path.stat

        def unchanged(p, *args, **kwargs):
            return frozen[p] if p in frozen else real(p, *args, **kwargs)

        with patch.object(Path, "stat", unchanged):
            self.assertFalse(self.check()["reused"])
            self.assertTrue(self.check()["reused"])
            for p in paths:
                with self.subTest(name=p.name):
                    before = p.read_bytes()
                    if p == self.dep:
                        after = before.replace(b"Nat", b"Int")
                    elif p == manifest:
                        after = before.replace(b'"x"', b'"y"')
                    else:
                        after = before.swapcase()
                    self.assertNotEqual(before, after)
                    self.assertEqual(len(before), len(after))
                    p.write_bytes(after)
                    self.assertEqual(self.check().get("cold_reason"), "inputs_changed")
                    self.assertTrue(self.check()["reused"])

    def test_opaque_timestamp_change_during_check_discards_late_answer(self):
        real, frozen = Path.stat, self.dep.stat()
        self.check()

        def unchanged(p, *args, **kwargs):
            return frozen if p == self.dep else real(p, *args, **kwargs)

        def mutate(*args, **kwargs):
            self.dep.write_bytes(b"def b : Int := 0\n")
            return []

        with patch.object(Path, "stat", unchanged), patch.object(self.server, "check", side_effect=mutate):
            with self.assertRaises(LeanInputsChanged):
                self.check("-- new")
        self.assertFalse(self.tools._servers)
        self.server.close.assert_called_with(force=True)
        self.assertFalse(self.check()["reused"])

    def test_first_open_cannot_adopt_a_changed_import_as_its_initial_version(self):
        def start(*args, **kwargs):
            self.dep.write_bytes(b"def b : Int := 0\n")

        self.server.start.side_effect = start
        with self.assertRaises(LeanInputsChanged):
            self.check()
        self.assertFalse(self.tools._servers)
        self.server.check.assert_not_called()
        self.server.start.side_effect = lambda *a, **kw: (self.ws / "lake-manifest.json").write_text(
            '{"packages":[]}'
        )
        self.assertTrue(self.check()["ok"])

    def test_new_nonempty_manifest_at_startup_requires_fresh_inputs(self):
        self.server.start.side_effect = lambda *a, **kw: (self.ws / "lake-manifest.json").write_text(
            '{"packages":[{"name":"added"}]}'
        )
        with self.assertRaises(LeanInputsChanged):
            self.check()
        self.assertFalse(self.tools._servers)
        self.server.check.assert_not_called()

    def test_failed_rescan_retires_only_the_uncertain_editor(self):
        self.check()
        with patch("tenon_runtime.lean._fingerprint", side_effect=PermissionError("input unavailable")):
            with self.assertRaises(LeanError):
                self.check()
        self.assertFalse(self.tools._servers)
        self.server.close.assert_called_with(force=True)
        self.assertFalse(self.check()["reused"])

    def test_replacement_and_exact_scope(self):
        self.check()
        fresh = self.dep.with_suffix(".tmp")
        fresh.write_bytes(b"def b : Int := 0\n")
        fresh.replace(self.dep)
        self.assertEqual(self.check()["cold_reason"], "inputs_changed")
        self.direct.write_bytes(b"import Main.B\n")
        with patch("tenon_runtime.lean._fingerprint", side_effect=AssertionError("unnecessary scan")):
            for i in range(2):
                (self.ws / "Main/Unused.lean").write_text("-- " + str(i))
                # A legacy caller supplies a revision pair, without the later editor_base API.
                revision = ("caller-stamp", lambda: "caller-stamp")
                result = self.tools.check(
                    self.ws, self.target["file"], self.target["header"] + "\n  skip\n", revision=revision
                )
                self.assertEqual(result["reused"], bool(i))

    def test_directory_link_is_not_a_regular_input(self):
        (self.ws / "Alias").symlink_to(self.ws / "Main", target_is_directory=True)
        with self.assertRaises(LeanError):
            self.check()
        self.server.start.assert_not_called()

    def test_multiple_names_do_not_share_one_source(self):
        (self.ws / "Main/C.lean").hardlink_to(self.dep)
        with self.assertRaises(LeanError):
            self.check()
        self.server.start.assert_not_called()

    def basic(self):
        from tenon_runtime.protocol import BASIC_LAKEFILE

        (self.ws / "lakefile.toml").write_text(BASIC_LAKEFILE)
        self.direct.write_text("import Main.B\n")

    def test_standalone_import_scope_and_relevant_edit(self):
        self.basic()
        extra = self.ws / "Main/Extra.lean"
        extra.write_text("-- unrelated")
        with patch("tenon_runtime.lean._fingerprint", side_effect=AssertionError("unexpected scan")):
            self.assertEqual(self.check()["input_scope"], "imports")
            extra.write_text("-- changed")
            self.assertTrue(self.check("-- next")["reused"])
            self.dep.write_text("def b : Int := 0\n")
            self.assertEqual(self.check()["cold_reason"], "inputs_changed")
            self.direct.write_text("import Init\n")
            self.assertEqual(self.check()["cold_reason"], "inputs_changed")
            self.dep.unlink()
            self.assertTrue(self.check()["reused"])

    def test_uncertain_standalone_inputs_stay_conservative(self):
        self.basic()
        for source in ["import Unknown", "import Main.Absent", "import Main.B Main.C",
                       "import Main.B\n Main.C", "import «Main.B»", "import Main.B\n#eval 42"]:
            with self.subTest(source=source):
                self.direct.write_text(source + "\n")
                self.assertEqual(self.check()["input_scope"], "directory")
                (self.ws / "Main/Extra.lean").write_text("-- " + source)
                self.assertEqual(self.check()["cold_reason"], "inputs_changed")
        self.direct.write_text("import Main.B\n")
        (self.ws / "lake-manifest.json").write_text('{"packages":[{}]}')
        self.assertEqual(self.check()["input_scope"], "directory")

    def test_changed_import_during_standalone_query_discards_answer(self):
        self.basic()
        self.check()
        def change(*args, **kwargs):
            self.dep.write_text("def b : Nat := 1\n")
            return []
        self.server.check.side_effect = change
        with self.assertRaises(LeanInputsChanged):
            self.check("-- new input")
        self.assertFalse(self.tools._servers)
        self.server.close.assert_called_with(force=True)
