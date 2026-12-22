"""Source-only snapshots, isolated trial imports and immutable version pins.

No real model, current project, user settings or subscriber quota is touched.
"""

import json
from pathlib import Path
import shutil
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime import commission, presets
from tenon_runtime.state import RunError, encode


class LeanPresetTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.run = "20261214-001122-0123456789"
        self.folder = self.home / "runs" / self.run
        self.root = self.folder / "project/main"
        (self.root / "Main").mkdir(parents=True)
        state = self.root / ".tenon"
        (state / "snapshots").mkdir(parents=True)
        self.sources = {
            "lean-toolchain": "leanprover/lean4:v4.35.0\n",
            "lakefile.toml": 'name = "Main"\ndefaultTargets = ["Main"]\n[[lean_lib]]\nname = "Main"\nglobs = ["Main.+"]\n',
            "Main/Seed.lean": "def Main.seed : Nat := 0\n",
            "Main/Hidden.lean": "import Main.Seed\ntheorem Main.aux : Main.seed = 0 := rfl\n",
            "Main/Keep.lean": (
                "import Main.Hidden\ntheorem Main.keep : Main.seed = 0 := Main.aux\n"
                "theorem Main.neighbor : True := trivial\n"
            ),
            "Main/Other.lean": "theorem Main.other : True := trivial\n",
        }
        self.goals = {"root": dict(kind="group", children=["keep", "neighbor", "other"])}
        nodes, receipts = [], []
        for key, module in (("seed", "Seed"), ("keep", "Keep"), ("neighbor", "Keep"), ("other", "Other")):
            definition = key == "seed"
            self.goals[key] = dict(
                kind="definition" if definition else "claim",
                statement=key,
                children=["seed"] if key == "keep" else [],
                proof="main#" + key,
            )
            nodes.append(
                dict(
                    id=key,
                    kind="definition" if definition else "lemma",
                    lean_decl_name="Main." + key,
                    lean_file="Main/" + module + ".lean",
                    status="fully_verified",
                    header_hash=None,
                )
            )
            receipts.append(
                encode(
                    dict(node_id=key, run_id=self.run, verifier="lean_kernel", passed=True, has_sorry=False)
                )
            )
        (state / "verifications.jsonl").write_text("\n".join(receipts))
        self.sources[".tenon/nodes.json"] = encode(nodes)
        (self.root.parent / ".proof-project.json").write_text(
            encode(dict(plan="plan.json", goal="root", workspaces=["main"], targets={}))
        )
        (self.root.parent / "plan.json").write_text(encode({"goals": self.goals}))
        (self.folder / "delivery.json").write_text(
            encode(
                dict(
                    id=self.run,
                    state="completed",
                    accepted=True,
                    counts={"proved": 3},
                    items=[
                        dict(goal="keep", status="proved", statement="keep", evidence=dict(proof="main#keep"))
                    ],
                )
            )
        )
        db = sqlite3.connect(self.folder / "runtime.sqlite3")
        db.executescript("""
            CREATE TABLE run(id,goal,state,config);
            CREATE TABLE events(id INTEGER PRIMARY KEY,time,agent,kind,data);
        """)
        db.execute(
            "INSERT INTO run VALUES (?,?,?,?)",
            (self.run, "root", "completed", encode(dict(plan="plan.json", max_agents=2))),
        )
        db.commit()
        db.close()
        self.seal()

    def seal(self):
        for name, source in self.sources.items():
            (self.root / name).write_text(source)
        manifest = encode({k: presets._digest(v.encode()) for k, v in self.sources.items()})
        digest = presets._digest(manifest.encode())
        (self.root / ".tenon/snapshots" / digest).write_text(manifest)
        (self.root / ".tenon/operations.jsonl").write_text(encode(dict(snapshot=digest)))

    def act(self, action, **fields):
        return presets.dispatch(self.home, dict(action=action, **fields))

    def prepare(self, mode="direct", **fields):
        return self.act("prepare", run=self.run, mode=mode, **fields)

    def publish(self, **fields):
        return self.act("publish", token=self.prepare(**fields)["token"])

    def test_preview_does_not_invoke_model_or_build(self):
        with (
            patch.object(presets, "_curate", side_effect=AssertionError),
            patch.object(presets, "_verify", side_effect=AssertionError),
        ):
            info = self.act("preview", run=self.run, goals=["keep", "keep"])
            self.assertEqual(info.pop("labels")["Main.aux"], "Aux")
            self.assertEqual(
                info,
                dict(
                    selected=["keep"], dependencies=["seed"], internal=["Main.aux"], extra=["Main.neighbor"]
                ),
            )
            for keys in ([], ["root"], ["missing"], [None]):
                with self.assertRaises(RunError):
                    self.act("preview", run=self.run, goals=keys)

    @unittest.skipUnless(shutil.which("lake"), "needs Lean")
    def test_direct_import_immutable_version_and_intake(self):
        with patch.object(presets, "_curate", side_effect=AssertionError):
            pending = self.prepare(name="简单测试", goals=["keep"])
        self.assertFalse(pending["curator"])
        self.assertFalse(self.act("list")["presets"])
        pin = self.act("publish", token=pending["token"])
        with self.assertRaises(RunError):
            self.act("publish", token=pending["token"])
        self.assertEqual(self.act("list", query="Main.keep")["presets"][0]["name"], "简单测试")
        self.assertFalse(self.act("list", query="Main.other")["presets"])
        detail = self.act("detail", id=pin["id"])
        self.assertEqual({b["name"] for b in detail["blocks"] if b["public"]}, {"Main.keep", "Main.seed"})
        self.assertIn("Main.aux", next(b for b in detail["blocks"] if b["name"] == "Main.keep")["refs"])
        new = commission.create(self.home, dict(problem="Test preset", preset=pin))["id"]
        self.assertEqual(self.act("list", run=new)["current"], pin)
        self.assertEqual(commission.template(self.home, new)["preset"], pin)
        self.assertEqual(self.act("detail", id=pin["id"])["usage"][0]["id"], new)
        workspace = self.home / "runs" / new / "project/main"
        self.assertTrue((workspace / "Main/Hidden.lean").is_file())
        self.assertFalse((workspace / "Main/Other.lean").exists())
        self.assertFalse((workspace / ".tenon/nodes.json").exists())
        with self.assertRaises(RunError):
            commission.create(self.home, dict(problem="Test", preset=pin, environment=str(self.root)))

    @unittest.skipUnless(shutil.which("lake"), "needs Lean")
    def test_unverified_axiom_in_import_is_rejected(self):
        self.sources["Main/Hidden.lean"] = "import Main.Seed\naxiom Main.aux : Main.seed = 0\n"
        self.seal()
        with self.assertRaisesRegex(RunError, "额外公理"):
            self.prepare(name="伪造", goals=["keep"])
        self.assertFalse(self.act("list")["presets"])

    @unittest.skipUnless(shutil.which("lake"), "needs Lean")
    def test_real_import_again_after_merge_and_preserve_old_project(self):
        one = self.publish(name="测试合并", goals=["seed"])
        reply = dict(name="另名", summary="基础工具", sections=[dict(title="通用", goals=["keep"])])
        with patch.object(presets, "_curate", return_value=(reply, {"tokens": 12})):
            proposal = self.prepare(id=one["id"], base=1, goals=["keep"])
        self.assertEqual(proposal["reused"], ["Main.seed"])
        self.assertEqual(proposal["name"], "测试合并")
        self.assertEqual(proposal["sections"], ["通用"])
        pin = self.act("publish", token=proposal["token"])
        self.assertEqual(self.act("detail", id=one["id"])["count"], 2)
        before = self.act("detail", id=one["id"], version=1)
        self.assertEqual(before["count"], 1)
        self.assertEqual(pin["version"], 2)
        self.assertFalse((self.root / ".lake").exists())

    @patch.object(presets, "_verify")
    def test_auto_and_all_keep_selection_and_check_subscription(self, check):
        reply = dict(name="基础", summary="定理集", sections=[dict(title="通用", goals=["other"])])
        with (
            patch("tenon_runtime.startup.codex_path", return_value="/uninvoked"),
            patch("tenon_runtime.pilot.check_quota") as quota,
            patch("tenon_runtime.codex.Codex") as codex,
        ):
            codex.return_value.__enter__.return_value.turn.return_value = ("test", reply)
            direct = self.prepare(goals=["other"])
            self.assertTrue(direct["curator"])
            self.assertEqual(direct["name"], "基础")
            self.assertEqual(direct["selected"], ["other"])
            quota.assert_called_once_with(self.home, self.run, executable="/uninvoked")
            full = self.prepare(mode="all", name="保留")
            self.assertEqual(full["name"], "保留")
            self.assertEqual(set(full["selected"]), {"keep", "seed", "neighbor", "other"})
            with self.assertRaisesRegex(RunError, "范围外"):
                self.prepare(goals=["keep"])
            quota.side_effect = RunError("额度不足")
            with self.assertRaisesRegex(RunError, "额度不足"):
                self.prepare(goals=["other"])
            self.assertEqual(codex.call_count, 3)

    @patch.object(presets, "_verify")
    def test_reject_changed_definition_and_dependency_lock(self, check):
        one = self.publish(name="只读", goals=["seed"])
        reply = dict(name="默认", summary="旧版", sections=[])
        with patch.object(presets, "_curate", return_value=(reply, {})):
            self.sources["Main/Seed.lean"] = "def Main.seed : Nat := 1\n"
            self.seal()
            with self.assertRaisesRegex(RunError, "冲突"):
                self.prepare(id=one["id"], base=1, goals=["seed"])
            self.sources["lean-toolchain"] = "leanprover/lean4:v4.30.0\n"
            self.seal()
            with self.assertRaisesRegex(RunError, "工具链"):
                self.prepare(id=one["id"], base=1, goals=["other"])
        self.assertEqual(check.call_count, 1)
        self.assertEqual(self.act("detail", id=one["id"])["version"], 1)

    @patch.object(presets, "_verify")
    def test_conditional_names_and_read_only_source_preview(self, check):
        core = "Main.TenonCore" + "abcdef0123456789abcdef01"
        filename = core.replace(".", "/") + ".lean"
        code = f"import Main.Seed\n-- 原始文件\ntheorem {core} : Main.seed = 0 := rfl\n"
        self.sources[filename] = code
        self.sources["Main/Keep.lean"] = (
            f"import {core}\ntheorem Main.keep : Main.seed = 0 := by\n  exact @_root_.{core}\n"
            f"theorem Main.neighbor : True := by\n  /-\n  exact @_root_.{core}\n  -/\n  trivial\n"
        )
        self.goals["keep"]["statement"] = "初值恒等式：当参数取零时，归一化后的初值保持不变。"
        (self.root.parent / "plan.json").write_text(encode({"goals": self.goals}))
        delivery = self.folder / "delivery.json"
        report = json.loads(delivery.read_bytes())
        report["items"][0]["statement"] = self.goals["keep"]["statement"]
        delivery.write_text(encode(report))
        self.seal()
        args = dict(run=self.run, goals=["keep"])
        label = "初值恒等式 · 条件证明"
        self.assertEqual(self.act("preview", **args)["labels"][core], label)
        proposal = self.act("prepare", **args, mode="direct", name="预览")
        token = proposal["token"]
        self.assertEqual(proposal["labels"][core], label)
        entries = self.act("contents", token=token)
        self.assertTrue(all("code" not in b for b in entries["blocks"]))
        block = next(b for b in entries["blocks"] if b["name"] == core)
        self.assertEqual(block["label"], label)
        self.assertEqual(block["line"], 3)
        path = "main/" + filename
        self.assertEqual(next(f["label"] for f in entries["files"] if f["path"] == path), label)
        file = self.act("file", token=token, path=path)
        self.assertEqual(file, dict(path=path, label=label, content=code))
        self.assertEqual(
            self.act("file", token=token, path="main/lean-toolchain")["content"],
            self.sources["lean-toolchain"],
        )
        for key in (
            None,
            "..",
            "../plan.json",
            "/tmp/test",
            "main/Main/Other.lean",
            "main/.tenon/nodes.json",
            "main/Main/Keep.lean/../Keep.lean",
        ):
            with self.assertRaises(RunError):
                self.act("file", token=token, path=key)
        pin = self.act("publish", token=token)
        with self.assertRaises(RunError):
            self.act("contents", token=token)
        with self.assertRaises(RunError):
            self.act("contents", token=token, id=pin["id"], version=1)
        (self.root / filename).write_text("changed")
        self.assertEqual(self.act("file", id=pin["id"], version=1, path=path), file)
        detail = self.act("detail", id=pin["id"])
        self.assertEqual(detail["files"], entries["files"])
        self.assertEqual(next(b["label"] for b in detail["blocks"] if b["name"] == core), label)
        self.assertEqual(check.call_count, 1)

    @patch.object(presets, "_verify")
    def test_preview_rejects_stale_and_modified_drafts(self, check):
        for change in ("expires=0", "payload='{}'"):
            token = self.prepare(name="草稿", goals=["seed"])["token"]
            with presets._db(self.home) as db:
                db.execute(f"UPDATE drafts SET {change} WHERE token=?", (token,))
            with self.assertRaisesRegex(RunError, "预览已过期"):
                self.act("contents", token=token)
            with self.assertRaisesRegex(RunError, "预览已过期"):
                self.act("file", token=token, path="main/Main/Seed.lean")

    def test_core_uses_verified_refs_or_a_neutral_label(self):
        core = "Main.TenonCore" + "a" * 24
        data = [{"name": core, "code": "", "refs": []}]
        self.assertEqual(presets._labels(data)[core], "条件证明 01")
        data.append(
            {
                "name": "Main.sampleDilationLp",
                "code": "",
                "refs": [core],
                "statement": "任意假设：在所有参数满足假设的情形。",
            }
        )
        self.assertEqual(presets._labels(data)[core], "Sample Dilation Lp · 条件证明")
        data.append({"name": "Other.sampleDilationLp", "code": "", "refs": []})
        labels = presets._labels(data)
        self.assertIn("Main.sampleDilationLp", labels[core])
        self.assertNotEqual(labels["Other.sampleDilationLp"], labels["Main.sampleDilationLp"])

    @patch.object(presets, "_verify")
    def test_curator_selection_merge_restore_and_stale_base(self, check):
        reply = dict(name="基础", summary="基础引理", sections=[dict(title="常数", goals=["seed"])])
        with patch.object(presets, "_curate", return_value=(reply, {"tokens": 32})) as model:
            create = self.prepare(mode="basic")
            self.assertTrue(create["curator"])
            self.assertEqual(create["selected"], ["seed"])
            one = self.act("publish", token=create["token"])
            key = one["id"]
            first = commission.create(self.home, dict(problem="test", preset=one))["id"]
            reply["sections"] = []
            second = self.prepare(id=key, base=1, goals=["other"])
            stale = self.prepare(id=key, base=1, goals=["keep"])
            self.assertEqual(second["diff"]["added"], ["Main.other"])
            self.assertEqual(self.act("publish", token=second["token"])["version"], 2)
            with self.assertRaisesRegex(RunError, "新版本"):
                self.act("publish", token=stale["token"])
            self.assertEqual(self.act("restore", id=key, version=1, base=2)["version"], 3)
            self.assertEqual(self.act("list", run=first)["current"], one)
            self.assertEqual(self.act("detail", id=key, version=2)["count"], 2)
            restored = self.act("detail", id=key)
            self.assertEqual(restored["count"], 1)
            self.assertEqual(restored["diff"]["removed"], ["Main.other"])
            self.assertEqual(len(restored["versions"]), 3)
            self.assertEqual(model.call_count, 3)

    @patch.object(presets, "_verify")
    def test_proposals_bound_to_source_and_tampered_versions_rejected(self, check):
        pick = self.prepare(name="新建", goals=["other"])
        (self.root / "Main/Other.lean").write_text("changed")
        with self.assertRaises(RunError):
            self.act("publish", token=pick["token"])
        self.seal()
        pin = self.publish(name="新建", goals=["other"])
        with self.assertRaises(RunError):
            self.prepare(name="新建", goals=["seed"])
        with presets._db(self.home) as db:
            db.execute("UPDATE versions SET payload='{}'")
        with self.assertRaisesRegex(RunError, "校验失败"):
            self.act("detail", id=pin["id"])
        with self.assertRaises(RunError):
            commission.create(self.home, dict(problem="test", preset=pin))
