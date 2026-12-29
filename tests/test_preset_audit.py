"""Read-only external presets. All writes use the test's own temporary catalog."""

import base64
from io import BytesIO
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from tests.local_workers import spawn

from tenon_runtime import presets, preset_audit as audit
from tenon_runtime.proof import elan_toolchain
from tenon_runtime.state import RunError


def archive(**files):
    data = BytesIO()
    with ZipFile(data, "w") as z:
        for name, text in files.items():
            z.writestr(name, text)
    return data.getvalue()


def upload(filename, raw):
    return dict(source="file", filename=filename, content=base64.b64encode(raw).decode())


class AuditTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        self.project = self.home / "Example"
        self.project.mkdir()
        (self.project / "lakefile.toml").write_text('name = "Main"\ndefaultTargets=["Main"]\n')
        (self.project / "lean-toolchain").write_text(audit.DEFAULT_TOOLCHAIN)
        (self.project / "Main.lean").write_text("theorem ok : True := by trivial\n")
        self.folder = dict(source="directory", path=str(self.project))

    def act(self, action, **kwargs):
        return presets.dispatch(self.home, dict(action=action, **kwargs))

    def pin(self, **kwargs):
        item = self.act("import", **(kwargs or self.folder))
        return {field: item[field] for field in ("id", "version")}

    def check(self, pin, **scope):
        self.assertEqual(self.act("audit", **pin, **scope)["state"], "running")
        deadline = time.monotonic() + 75
        while time.monotonic() < deadline:
            status = self.act("audit_status", **pin)
            if status["state"] != "running":
                return status
            time.sleep(0.1)
        self.fail("audit did not terminate")

    def test_catalog_revisions_are_immutable_and_never_live_environments(self):
        hidden = self.project / ".lake"
        hidden.mkdir()
        (hidden / "Injected.lean").write_text("axiom bad : False")
        (self.project / "Main.olean").write_bytes(b"invalid")
        pin = self.pin()
        self.assertTrue(self.act("list")["presets"][0]["external"])
        with self.assertRaisesRegex(RunError, "隔离核验"):
            presets.environment(self.home, self.home / "stage", pin)
        with self.assertRaisesRegex(RunError, "没有变化"):
            self.pin(id=pin["id"], base=1, **self.folder)
        (self.project / "Main.lean").write_text("theorem value : True := trivial")
        self.assertEqual(self.pin(id=pin["id"], base=1, **self.folder)["version"], 2)
        with self.assertRaisesRegex(RunError, "新版本"):
            self.pin(id=pin["id"], base=1, **self.folder)
        self.assertEqual(self.act("restore", base=2, **pin)["version"], 3)
        self.assertEqual([b["name"] for b in self.act("detail", id=pin["id"])["blocks"]], ["ok"])
        for version in (1, 2, 3):
            self.assertEqual(self.act("audit_status", id=pin["id"], version=version)["state"], "idle")

    def test_history_preserves_legacy_receipts_and_isolates_versions(self):
        pin = self.pin()
        digest = audit._digest(audit._item(self.home, pin))
        with presets._db(self.home) as db:
            db.execute("DROP TABLE audits")
            db.execute(
                "CREATE TABLE audits (id TEXT, version TEXT, digest TEXT, report TEXT, PRIMARY KEY(id, version))"
            )
            db.execute(
                "INSERT INTO audits VALUES (?,?,?,?)",
                (pin["id"], pin["version"], digest, audit.encode(dict(state="passed", mode="full"))),
            )
        original = self.act("audit_status", **pin)
        self.assertEqual(original["state"], "passed")
        with patch.object(audit.sys, "platform", "unsupported"), patch.object(audit, "spawn", spawn):
            one = self.check(pin, mode="target", target=" ok ")
            two = self.check(pin, mode="quick")
        self.assertEqual([h["mode"] for h in two["history"]], ["quick", "target", "full"])
        self.assertEqual(self.act("audit_status", **pin, receipt=one["receipt"])["target"], "ok")
        self.assertEqual(self.act("audit_status", **pin, receipt=original["receipt"])["state"], "passed")
        self.assertEqual(self.act("audit_status", **pin)["state"], "static")
        (self.project / "Main.lean").write_text("theorem value : True := trivial")
        other = self.pin(id=pin["id"], base=1, **self.folder)
        with self.assertRaises(RunError):
            self.act("audit_status", **other, receipt=original["receipt"])
        with self.assertRaises(RunError):
            self.act("audit_status", **pin, receipt=True)
        with patch.object(audit, "_digest", return_value="changed"):
            self.assertEqual(self.act("audit_status", **pin), {"state": "idle"})

    def test_repository_fixed_commit_and_archive_validation(self):
        sha = "a" * 40
        zipdata = archive(
            **{
                "test/Main.lean": "theorem ok : True := trivial",
                "test/lean-toolchain": audit.DEFAULT_TOOLCHAIN,
            }
        )
        with patch.object(audit, "_download", side_effect=[sha.encode(), zipdata]) as calls:
            pin = self.pin(source="github", url="https://github.com/org/demo/tree/test")
            self.assertEqual(calls.call_args.args[0], f"https://codeload.github.com/org/demo/zip/{sha}")
            self.assertEqual(
                self.act("detail", **pin)["origin"], dict(repo="org/demo", ref="test", commit=sha)
            )
            for url in (
                "http://github.com/org/test",
                "https://example.org/org/test",
                "https://github.com/org/../tree/test",
                "https://github.com/../test",
            ):
                with self.assertRaises(RunError):
                    self.pin(source="github", url=url)
        self.assertEqual(self.pin(**upload("file.zip", zipdata))["version"], 1)
        for invalid in ("/Main.lean", "../Main.lean", "lib\\Main.lean"):
            with self.assertRaisesRegex(RunError, "不安全"):
                self.pin(**upload("bad.zip", archive(**{invalid: "axiom fake : False"})))
        (self.project / "Bad.lean").symlink_to(self.project / "Main.lean")
        with self.assertRaisesRegex(RunError, "普通源码"):
            self.pin()

    def test_audit_uses_active_elan_only_and_rejects_unpinned_or_wrong_version(self):
        spec = audit.DEFAULT_TOOLCHAIN
        managed = self.home / "isolated"
        with patch.object(Path, "home", return_value=self.home), patch.dict(os.environ, ELAN_HOME=""):
            default = elan_toolchain(spec)
            self.assertEqual(default.parent, self.home / ".elan/toolchains")
            with patch.dict(os.environ, ELAN_HOME=str(managed)):
                tool = elan_toolchain(spec)
                self.assertEqual(tool.parent, managed / "toolchains")
                with self.assertRaisesRegex(audit._Unavailable, "未锁定"):
                    audit._toolchain("leanprover/lean4:stable")
                if sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").is_file():
                    for root in (default, tool):
                        lean = root / "bin/lean"
                        lean.parent.mkdir(parents=True)
                        lean.touch(mode=0o700)
                        if root == default:
                            with self.assertRaisesRegex(audit._Unavailable, "需要 Lean"):
                                audit._toolchain(spec)
                    self.assertEqual(audit._toolchain(spec), tool)
                with patch.object(audit, "_isolated", return_value="Lean (version 4.3.0, other)"):
                    with self.assertRaisesRegex(audit._Unavailable, "版本不符"):
                        audit._check_version(self.home, tool, spec)

    @patch.object(audit, "spawn", spawn)
    def test_no_isolation_or_no_toolchain_never_executes_source(self):
        with patch.object(audit.subprocess, "Popen", side_effect=AssertionError):
            pin = self.pin(**upload("Source.lean", b"import Mathlib\ntheorem hole : True := by sorry\n"))
            with patch.object(audit.sys, "platform", "unsupported"):
                result = self.check(pin)
            self.assertEqual(result["state"], "static")
            self.assertIn("hole", result["errors"][0]["message"])
            self.assertEqual(self.act("detail", **pin)["origin"]["mathlib"], audit.MATHLIB_REVISION)
            pin = self.pin(**upload("Other.zip", archive(**{"Main.lean": "theorem ok : True := trivial"})))
            self.assertEqual(self.check(pin)["state"], "static")

    def test_no_name_fallback_and_no_untrusted_exemption(self):
        (self.project / "Main.lean").write_text("private theorem marker : True := trivial\n")
        (self.project / "Aux.lean").write_text("private theorem marker : True := by sorry\n")
        (self.project / "More.lean").write_text("theorem Main : True := trivial\n")
        pin = self.pin()
        item = self.act("detail", **pin)
        private = [b for b in item["blocks"] if b["name"] == "marker"]
        self.assertEqual(len(private), 2)
        self.assertTrue(all(b["private"] and not b["public"] for b in private))
        self.assertEqual(item["count"], 1)
        for ambiguous in ("marker", "Main"):
            result = self.check(pin, mode="target", target=ambiguous)
            self.assertEqual(result["state"], "failed")
            self.assertIn("歧义", result["message"])
        with patch.object(audit.sys, "platform", "unsupported"), patch.object(audit, "spawn", spawn):
            self.assertFalse(self.check(pin, mode="target", target="Main#")["errors"])
        report = dict(rows=[], errors=[])
        row = dict(module="Main", skip=False, localSorry=False, axioms=["propext"], refs=[])
        audit._result(report, dict(blocks=[]), {"Main"}, {"propext": row}, None)
        self.assertEqual(report["counts"], {"axiom": 1})
        with self.assertRaises(audit._Unavailable):
            audit._dependencies(
                self.home,
                "",
                {"main/lakefile.toml": "[[require]]", "main/lake-manifest.json": '{"packages":[]}'},
                "main",
            )

    @unittest.skipUnless(
        sys.platform == "darwin" and Path("/usr/bin/sandbox-exec").exists(), "macOS sandbox required"
    )
    def test_real_isolated_kernel_replay(self):
        try:
            audit._toolchain(audit.DEFAULT_TOOLCHAIN)
        except audit._Unavailable:
            self.skipTest("Lean toolchain not installed")
        marker = self.home / "must-not-exist"
        (self.project / "Main.lean").write_text("""
axiom assumptionX : False
theorem fake : False := assumptionX
theorem unfinished : False := by sorry
theorem indirect : False := unfinished
theorem good : True := by trivial
""")
        (self.project / "Detached.lean").write_text("theorem other : True := trivial")
        pin = self.pin()
        result = self.check(pin)
        self.assertEqual(result["state"], "partial", result)
        self.assertEqual(result["outside"], ["Detached"])
        self.assertEqual(result["counts"]["sorry"], 1)
        self.assertEqual(result["counts"]["dependent"], 1)
        self.assertEqual(result["counts"]["axiom"], 2)
        single = self.check(pin, mode="target", target="good")
        self.assertEqual(single["state"], "passed", single)
        self.assertEqual(single["omitted"], ["Detached"])
        self.assertEqual(single["passed"], 1)
        source = f'#eval IO.FS.writeFile "{marker}" "x"\ntheorem good : True := trivial'
        with patch.object(audit, "_visible", return_value=True):
            unsafe = self.pin(**upload("Denied.lean", source.encode()))
        self.assertEqual(self.check(unsafe)["state"], "failed")
        self.assertFalse(marker.exists())
        (self.project / "Detached.lean").write_text("private theorem same : True := by trivial\n")
        (self.project / "Main.lean").write_text("import Detached\nprivate theorem same : True := by sorry\n")
        new = self.pin(id=pin["id"], base=1, **self.folder)
        self.assertEqual(self.check(new, mode="target", target="Detached#same")["state"], "passed")
        failed = self.check(new, mode="target", target="Main#same")
        self.assertEqual(failed["state"], "partial", failed)
        self.assertEqual(failed["counts"], {"sorry": 1})
        self.assertEqual(failed["rows"][0]["module"], "Main")
