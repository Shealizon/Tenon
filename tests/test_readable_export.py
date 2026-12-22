"""Module relocation never grants semantic approval, even with a collision-free map."""

from io import BytesIO
import json
import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from zipfile import ZipFile

from tenon_runtime import presets, readable_export as readable
from tenon_runtime.state import RunError

BLOCK = "Block" + "a" * 16
SECOND = "Block" + "b" * 16
CORE = "TenonCore" + "a" * 24


def snapshot():
    return dict(
        id="1" * 24,
        version=1,
        entry="main",
        files={
            "main/lean-toolchain": "leanprover/lean4:v4.35.0",
            "main/lakefile.toml": 'name="Main"',
            f"main/Main/{CORE}.lean": f"theorem Main.{CORE} : True := trivial\n",
            f"main/Main/{BLOCK}.lean": (
                f"import Main.{CORE}\n"
                "theorem Main.banach_fixed_point : True := by\n"
                f"  exact @_root_.Main.{CORE}\n"
            ),
            "main/Main.lean": (
                f"public import Main.«{BLOCK}» -- import Main.{BLOCK}\n"
                f'/-\nimport Main.{BLOCK}\n-/\nexample := "import Main.{BLOCK}"\n'
            ),
        },
        public={"Main.banach_fixed_point": {"path": f"main/Main/{BLOCK}.lean"}},
    )


class ReadableTests(unittest.TestCase):
    def test_only_module_tokens_change_and_snapshot_stays_intact(self):
        item = snapshot()
        with TemporaryDirectory() as folder, patch.object(presets, "_verify", return_value={}) as check:
            _, data = readable.preset(Path(folder), item)
        with ZipFile(BytesIO(data)) as archive:
            text = archive.read("main/Main/BanachFixedPoint.lean").decode()
            self.assertIn("import Main.BanachFixedPointProof\n", text)
            self.assertIn(f"exact @_root_.Main.{CORE}", text)
            self.assertEqual(
                archive.read("main/Main.lean").decode(),
                item["files"]["main/Main.lean"].replace(f"«{BLOCK}»", "BanachFixedPoint"),
            )
        self.assertEqual(item, snapshot())
        self.assertEqual(check.call_count, 2)
        self.assertEqual(check.call_args.kwargs["export"]["Main.BanachFixedPoint"], "Main." + BLOCK)

    @unittest.skipUnless(shutil.which("lake"), "needs Lean")
    def test_rebuild_and_import_conditional_helpers(self):
        item = snapshot()
        item["files"].pop("main/Main.lean")
        item["files"]["main/lakefile.toml"] = (
            'name="Main"\ndefaultTargets=["Main"]\n[[lean_lib]]\nname="Main"\nglobs=["Main.+"]\n'
        )
        item["blocks"] = []
        item["public"]["Main.banach_fixed_point"].update(header=None, kind="theorem")
        with TemporaryDirectory() as folder:
            _, data = readable.preset(Path(folder).resolve(), item)
        with ZipFile(BytesIO(data)) as archive:
            self.assertIn("main/Main/BanachFixedPoint.lean", archive.namelist())
            self.assertIn("main/Main/BanachFixedPointProof.lean", archive.namelist())
            self.assertFalse(any(".lake/" in p for p in archive.namelist()))

    def test_collisions_are_portable_and_order_independent(self):
        files = snapshot()["files"]
        files.update(
            {
                "main/Main/banachfixedpoint.lean": "-- unrelated",
                f"main/Main/{SECOND}.lean": "theorem Main.aux : True := trivial",
            }
        )
        a, paths = readable._rename(files, "main")
        b, _ = readable._rename(dict(reversed(list(files.items()))), "main")
        self.assertEqual(a, b)
        self.assertEqual(len({key.casefold() for key in a}), len(files))
        self.assertRegex(paths[f"main/Main/{BLOCK}.lean"], r"BanachFixedPoint_[0-9a-f]{8}\.lean")
        self.assertIn("main/Main/LemmaAux.lean", a)

    def test_hygienic_module_prefix_only_in_binders(self):
        marker = 'inst.«_@».Main.Fresh 123 "_hyg"'
        tokens = ["forall " + marker, "Lean.Expr.const " + marker, "let inst.«_@».Main.Fresh 123"]
        row = dict(module="Main.Fresh", type=json.dumps([[], tokens]))
        readable._binder_origin(row, {"Main.Fresh": "Main.Original"})
        tokens[0] = tokens[0].replace("Fresh", "Original")
        self.assertEqual(json.loads(row["type"]), [[], tokens])

    def test_reject_ambiguous_configuration_external_snapshots_or_changed_audit(self):
        item = snapshot()
        with (
            TemporaryDirectory() as folder,
            patch.object(
                presets, "_verify", side_effect=[{"name": ([], [])}, {"name": (["sorryAx"], [])}]
            ) as check,
        ):
            with self.assertRaisesRegex(RunError, "只可整理"):
                readable.preset(Path(folder), dict(item, external=True))
            check.assert_not_called()
            with self.assertRaisesRegex(RunError, "公理"):
                readable.preset(Path(folder), item)
            item["files"]["main/lakefile.toml"] += f'\nroots=["Main.{BLOCK}"]'
            with self.assertRaisesRegex(RunError, "Lake"):
                readable.preset(Path(folder), item)
