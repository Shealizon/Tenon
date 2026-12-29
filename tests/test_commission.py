"""Web intake uses local, paused projects. Never run a model or a submitted file."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from cases.prepare import small_workspace
from tenon_runtime.checkpoints import checkpoint, restore
from tenon_runtime.commission import create, inspect_directory, template
from tenon_runtime.proof import ProofProject
from tenon_runtime.monitor_data import list_runs, snapshot
from tenon_runtime.recovery import inspect_run
from tenon_runtime.runtime import launch, supervise
from tenon_runtime.source import source_lookup
from tenon_runtime.state import Journal, RunError, run_ids


def attachment(name, content="A small supporting text."):
    return dict(name=name, content=content)


class CommissionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="tenon local intake ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.home = self.root / "home"
        reject = patch(
            "tenon_runtime.runtime.launch", side_effect=AssertionError("Creation must not launch an agent")
        )
        reject.start()
        self.addCleanup(reject.stop)

    def prepare(self, **fields):
        result = create(self.home, fields)
        self.assertEqual(set(result), {"id"})
        db = Journal.select(self.home, result["id"])
        info = db.info()
        self.assertEqual((info["state"], info["config"]["owner"]), ("paused", "llm"))
        self.assertTrue(info["config"]["inventory"])
        self.assertFalse(db.agents())
        self.assertTrue(Path(info["source"]).is_relative_to(db.path / "input"))
        self.assertTrue(Path(info["source"]).is_file())
        self.assertTrue(inspect_run(db)["ok"])
        return db

    def test_user_text_does_not_become_cli_options(self):
        text = "--owner human --codex unknown\n对任意自然数 n，证明 n + 0 = n。"
        db = self.prepare(problem=text, title=" 加零 ")
        config = db.info()["config"]
        self.assertEqual((config["title"], config["request"]), ("加零", text))
        self.assertEqual((config["max_agents"], config["max_turns"]), (4, 60))
        self.assertEqual(config["lean_slots"], 0)
        self.assertEqual(config["strategy"], "auto")
        self.assertIsNone(config["document"])
        self.assertNotEqual(self.prepare(problem=text).id, db.id)

    def test_concurrency_cli(self):
        from tenon_runtime import cli

        db = self.prepare(problem="one")
        parser = cli.parser()
        start = parser.parse_args(["start", "--max-agents", "8", "--lean-slots", "auto"])
        self.assertEqual((start.max_agents, start.lean_slots), (8, 0))

        def concurrency(*changes):
            args = parser.parse_args(
                ["concurrency", "--home", str(self.home), "--run", db.id, "--json", *changes]
            )
            with patch("builtins.print") as output:
                self.assertEqual(cli.command(args), 0)
            data = json.loads(output.call_args.args[0])
            return data["max_agents"], data["lean_slots"]

        self.assertEqual(concurrency(), (4, 0))
        self.assertEqual(concurrency("--max-agents", "8", "--lean-slots", "6"), (8, 6))
        self.prepare(edit=db.id, problem="two")
        self.assertEqual(concurrency(), (8, 6))
        self.assertEqual(concurrency("--lean-slots", "auto"), (8, 0))
        self.assertEqual(concurrency(), (8, 0))

    def test_evaluation_is_opt_in_and_preserved_for_edits_and_copies(self):
        db = self.prepare(problem="one")
        self.assertIs(db.info()["config"]["evaluate_on_completion"], False)
        self.prepare(edit=db.id, problem="two", evaluate_on_completion=True)
        self.prepare(edit=db.id, problem="three")
        saved = template(self.home, db.id)
        self.assertIs(saved["evaluate_on_completion"], True)
        other = self.prepare(problem=saved["problem"], evaluate_on_completion=saved["evaluate_on_completion"])
        self.prepare(edit=db.id, problem="four", evaluate_on_completion=False)
        self.assertIs(other.info()["config"]["evaluate_on_completion"], True)
        self.assertIs(db.info()["config"]["evaluate_on_completion"], False)

    def test_file_only_single_line_numbers_and_checkpoint(self):
        raw = "% header\r\n\\begin{theorem}\\label{th:x} X \\end{theorem}\r\n% footer"
        db = self.prepare(files=[attachment("第 1 章.tex", raw)])
        info = db.info()
        self.assertEqual(info["config"]["files"], ["第 1 章.tex"])
        self.assertEqual(info["config"]["document"]["statements"], [2])
        self.assertEqual(Path(info["source"]).read_bytes(), raw.encode())
        with db.lock():
            key = checkpoint(db)["checkpoint"]
        shutil.rmtree(db.path)
        clone = Journal.select(self.home, restore(self.home, db.id, key)["id"])
        origin = Path(clone.info()["source"])
        self.assertTrue(origin.is_relative_to(clone.path))
        self.assertEqual(origin.read_bytes(), raw.encode())
        doc = source_lookup(clone.path / "input/paper.tex", "source.read", {"label": "th:x"})
        self.assertEqual(doc["excerpt"][0][0], 2)

    def test_multiple_files_do_not_enter_lake_or_replace_inputs(self):
        uploads = [
            attachment("paper.tex", "first"),
            attachment("lakefile.lean", "not Lean"),
            attachment("notes.MD", "second"),
            attachment("书摘.txt", "third"),
        ]
        db = self.prepare(problem="只看第一节", title="摘录", files=uploads, max_agents=2, strategy="grouped")
        config = db.info()["config"]
        self.assertEqual(config["files"], [f["name"] for f in uploads])
        self.assertEqual(config["max_agents"], 2)
        self.assertEqual(config["strategy"], "grouped")
        self.assertEqual(Path(db.info()["source"]), db.path / "input/paper.tex")
        self.assertEqual(
            (db.path / "input/paper.tex").read_text().splitlines(),
            [s for f in uploads for s in ("% 文件 " + f["name"], f["content"])],
        )
        for f in uploads:
            self.assertEqual((db.path / "input/.uploads" / f["name"]).read_text(), f["content"])
            self.assertFalse(list(db.project.rglob(f["name"])))
        self.assertEqual(ProofProject.open(db.project).workspaces, ["main"])

    def test_environment_copies_dependency_and_leaves_source_untouched(self):
        lib, shared = self.root / "workspace", self.root / "shared"
        small_workspace(shared, "Shared")
        small_workspace(lib, "Base", [("Shared", "../shared")])
        (lib / "Data.lean").write_text("import Shared\n")
        (shared / "Shared.lean").write_text("import Init\n")
        (lib / "private.log").write_text("local only")
        with patch.dict(os.environ, {"HOME": str(self.root)}):
            db = self.prepare(problem="问题", environment="~/workspace", files=[attachment("Data.lean")])
        self.assertEqual(db.info()["config"]["environment"], str(lib))
        p = ProofProject.open(db.project)
        self.assertEqual(p.environment, "workspace")
        self.assertEqual(set(p.workspaces), {"workspace", "shared"})
        self.assertEqual((lib / "Data.lean").read_text(), "import Shared\n")
        self.assertFalse((lib / ".tenon").exists())
        self.assertFalse((p.root / "workspace/private.log").exists())
        shutil.rmtree(shared)
        shutil.rmtree(lib)
        self.assertEqual((p.root / "workspace/Data.lean").read_text(), "import Shared\n")
        self.assertEqual((p.root / "shared/Shared.lean").read_text(), "import Init\n")

    def test_reject_bad_schema_names_duplicates_sizes_and_untrusted_paths(self):
        invalid = [
            [],
            None,
            {},
            {"title": "未填委托"},
            {"problem": " \n "},
            {"problem": 7},
            {"problem": "\ud800"},
            {"problem": "x" * 50001},
            {"problem": "x", "title": "x" * 81},
            {"problem": "x", "owner": "human"},
            {"problem": "x", "paused": False},
            {"problem": "x", "codex": "app"},
            {"problem": "x", "environment": "../app"},
            {"problem": "x", "environment": str(self.root)},
            {"files": "hello"},
            {"files": [{"name": "a.tex", "content": "x", "command": "start"}]},
            {"files": [attachment("A.MD"), attachment("a.md")]},
            {"files": [attachment("á.md"), attachment("a\u0301.md")]},
            {"files": [attachment("math.tex", " ")]},
            {"files": [attachment("a.md", "x\0x")]},
            {"files": [attachment(f"{i}.tex") for i in range(9)]},
        ]
        invalid += [dict(problem="x", max_agents=n) for n in (True, 0, -1, 9, 1.0, None)]
        invalid += [dict(problem="x", lean_slots=n) for n in (True, -1, 9, 1.0, None)]
        invalid += [dict(problem="x", evaluate_on_completion=n) for n in (1, 0, "false", [], None)]
        invalid += [dict(problem="x", strategy=s) for s in ("--home", "direct", None, True, [])]
        invalid += [
            dict(files=[attachment(name)])
            for name in ("", "a.pdf", ".hidden.md", "x.cmd", "../a.tex", "/a.md", "a\\b.txt", "a\nb.tex")
        ]
        for i, fields in enumerate(invalid):
            with self.subTest(i=i), self.assertRaises(RunError):
                create(self.home, fields)
        with patch("tenon_runtime.commission._MIB", 1):
            with self.assertRaises(RunError):
                create(self.home, {"files": [attachment("a.tex", "数" * 4)]})
            with self.assertRaises(RunError):
                create(self.home, {"files": [attachment(f"{i}.md", "x" * 7) for i in range(3)]})
        self.assertFalse(run_ids(self.home))

    def test_unsafe_or_broken_environment_does_not_publish_project_or_path(self):
        workspace = self.root / "workspace"
        small_workspace(workspace, "Base")
        (workspace / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"type": "path", "dir": str(self.root / "secret")}]})
        )
        with self.assertRaises(RunError) as exc:
            create(self.home, dict(problem="问题", environment=str(workspace)))
        self.assertNotIn(str(self.root), str(exc.exception))
        self.assertFalse(list((self.home / "runs").iterdir()))
        (self.home / "runs").rmdir()
        (self.home / "runs").symlink_to(workspace)
        with self.assertRaises(RunError):
            create(self.home, dict(problem="问题"))
        self.assertFalse(run_ids(workspace))

    def test_inspect_environment_and_its_path_dependency_without_copying(self):
        workspace = self.root / "project"
        small_workspace(self.root / "shared", "Shared")
        small_workspace(workspace, "Main", [("Shared", "../shared")])
        inspect = dict(kind="environment", path=str(workspace))
        details = inspect_directory(inspect)
        self.assertEqual(details["dependencies"], ["Shared"])
        self.assertEqual(details["version"], "4.35.0")
        self.assertFalse(details["mathlib"])
        self.assertFalse((workspace / ".tenon").exists())
        self.assertFalse((workspace / ".lake").exists())
        shutil.rmtree(self.root / "shared")
        with self.assertRaises(RunError):
            inspect_directory(inspect)
        for fields in (
            dict(kind="location", path="../escape"),
            dict(kind="location", path="/missing/path"),
            dict(kind="other", path=str(self.root)),
            dict(kind="environment", path=str(self.root)),
        ):
            with self.assertRaises(RunError):
                inspect_directory(fields)

    def test_background_intake_never_reserves_inside_lean_source(self):
        source = self.root / "source"
        small_workspace(source, "Main")
        before = set(source.iterdir())
        with self.assertRaisesRegex(RunError, "背景工程以外"):
            create(
                self.home,
                dict(problem="test", environment=str(source), location=str(source)),
                start=True,
            )
        self.assertEqual(set(source.iterdir()), before)

    def test_custom_location_remains_visible_and_restorable_but_cannot_be_redirected(self):
        location = self.root / "保存位置"
        location.mkdir()
        self.assertEqual(inspect_directory(dict(kind="location", path=str(location)))["path"], str(location))
        db = self.prepare(problem="one", location=str(location))
        self.assertEqual(db.path, location / db.id)
        self.assertEqual(list_runs(self.home)[0]["id"], db.id)
        self.assertTrue(snapshot(self.home, db.id, interactive=True)["interactive"])
        self.assertEqual(template(self.home, db.id)["location"], str(location))
        self.assertEqual(db.home, self.home)
        with db.lock():
            key = checkpoint(db)["checkpoint"]
        self.assertTrue((self.home / "checkpoints" / db.id / key).is_dir())
        for path in (db.path, db.project):
            with self.assertRaises(RunError):
                create(self.home, dict(problem="nested", location=str(path)))
        actual = location / "renamed"
        db.path.rename(actual)
        db.path.symlink_to(actual)
        self.assertFalse(run_ids(self.home))
        with self.assertRaises(RunError):
            Journal.select(self.home, db.id)
        db.path.unlink()
        shutil.copytree(actual, db.path)
        with self.assertRaises(RunError):
            Journal.select(self.home, db.id)
        self.assertFalse(list_runs(self.home))
        restored = Journal.select(self.home, restore(self.home, db.id, key)["id"])
        self.assertTrue(inspect_run(restored)["ok"])

    def test_idempotent_submit_and_no_override_of_budget_or_model_authority(self):
        form = dict(
            problem="one",
            request_id="C" * 32,
            budget=dict(max_turns=47, min_remaining_percent=15),
            models=dict(owner="gpt-6.3-astra"),
        )
        with ThreadPoolExecutor(max_workers=2) as pool:
            first, second = pool.map(lambda _: create(self.home, form), [1, 2])
        self.assertEqual(first, second)
        self.assertEqual(run_ids(self.home), [first["id"]])
        new = template(self.home, first["id"])
        self.assertEqual(new["budget"]["max_turns"], 47)
        self.assertEqual(new["budget"]["min_remaining_percent"], 15)
        self.assertEqual(new["models"]["owner"], "gpt-6.3-astra")
        for fields in (
            dict(problem="changed", request_id=form["request_id"]),
            dict(request_id="../"),
            dict(budget=dict(charged_turns=0)),
            dict(budget=dict(max_turns=0)),
            dict(models=dict(owner="--bad")),
            dict(models=dict(bogus=None)),
        ):
            with self.assertRaises(RunError):
                create(self.home, {"problem": "x", **fields})
        self.assertEqual(run_ids(self.home), [first["id"]])

    def test_reupload_retry_compares_both_originals_and_all_other_inputs(self):
        from tenon_runtime import papers, references

        self.home.mkdir(mode=0o700)

        def receipt(raw, text):
            item = papers._save(self.home, raw, "paper.pdf.txt", text, "", format="pdf")
            return references.receipt(self.home, item)

        def request(raw=b"first", scan=b"scan", text="same text"):
            return dict(
                request_id="X" * 32,
                system_env="basic",
                problem="Check",
                files=[dict(name="paper.pdf.txt", content=text, origin=receipt(raw, text))],
                reference_files=[dict(name="scan.pdf.txt", origin=receipt(scan, ""))],
            )

        first = request()
        key = create(self.home, first)["id"]
        second = request()
        self.assertNotEqual(second["files"], first["files"])
        self.assertEqual(create(self.home, second)["id"], key)
        self.assertEqual(
            template(self.home, key)["rawDigests"],
            {
                "paper.pdf.txt": hashlib.sha256(b"first").hexdigest(),
                "scan.pdf.txt": hashlib.sha256(b"scan").hexdigest(),
            },
        )
        for altered in (
            request(raw=b"other"),
            request(scan=b"else"),
            request(text="different"),
            dict(second, problem="Replaced"),
        ):
            with self.assertRaisesRegex(RunError, "提交内容已更改"):
                create(self.home, altered)
        self.assertEqual(list(run_ids(self.home)), [key])

    def test_retry_needs_an_owned_receipt_and_never_reuses_a_restored_copy(self):
        form = dict(problem="one", system_env="basic", request_id="Z" * 32)
        journal = self.prepare(**form)
        with journal.lock():
            key = checkpoint(journal)["checkpoint"]
        clone = restore(self.home, journal.id, key)["id"]
        with patch("tenon_runtime.commission.run_ids", return_value=[clone, journal.id]):
            self.assertEqual(create(self.home, form)["id"], journal.id)
        with patch("tenon_runtime.monitor_data._local_owner", return_value=False):
            with self.assertRaisesRegex(RunError, "所有者"):
                create(self.home, form)
        with journal.connect() as db:
            db.execute("BEGIN EXCLUSIVE")
            with self.assertRaisesRegex(RunError, "稍后重试"):
                create(self.home, form)
        self.assertEqual(set(run_ids(self.home)), {journal.id, clone})

    def test_handoff_respects_intervening_pause_or_commission_edit(self):
        from tenon_runtime import project_actions

        with patch.object(project_actions, "_execute_action") as resume:
            journal = self.prepare(problem="one", system_env="basic")
            journal.control("pause")
            project_actions._finish_submission(journal)
            other = self.prepare(problem="two", system_env="basic")
            self.prepare(edit=other.id, problem="new", system_env="basic")
            project_actions._finish_submission(other)
            resume.assert_not_called()

    def test_confirmation_survives_client_exit_and_duplicate_request(self):
        import subprocess
        import sys
        import time

        form = dict(problem="one", system_env="basic", request_id="C" * 32, budget=dict(max_turns=1))
        env = dict(
            os.environ,
            TENON_HOME=str(self.home),
            CODEX_HOME=str(self.root / "empty"),
            TENON_CODEX=shutil.which("false"),
        )
        cmd = [
            sys.executable,
            "-c",
            "from tenon_runtime.commission import create; import json,sys; "
            "print(json.dumps(create(None, json.loads(sys.argv[1]), start=True)))",
            json.dumps(form),
        ]
        key = json.loads(subprocess.check_output(cmd, env=env, timeout=10))["id"]
        stage = Journal.select(self.home, key)
        self.assertEqual(create(self.home, form, start=True), {"id": key})
        with self.assertRaisesRegex(RunError, "提交内容已更改"):
            create(self.home, form)
        deadline = time.monotonic() + 20
        while time.monotonic() < deadline:
            if not stage.owned() and stage.info()["state"] not in ("preparing", "paused"):
                break
            time.sleep(0.1)
        events = [e["kind"] for e in stage.events()]
        self.assertEqual(events.count("prepared"), 1)
        self.assertEqual(events.count("start"), 1)
        self.assertFalse(stage.owned())
        self.assertEqual(run_ids(self.home), [key])

    def test_resume_requires_confirmation_after_account_switch(self):
        from tenon_runtime import connections, workspace

        db = self.prepare(problem="one", system_env="basic")
        resume = dict(action="resume", expected_state="paused")
        first, second = "codex:" + "a" * 20, "codex:" + "b" * 20
        with (
            patch.object(connections, "account_ref", return_value=first) as account,
            patch("tenon_runtime.runtime.launch") as launch,
        ):
            # Neither first use nor resuming under the same account needs confirmation.
            self.assertTrue(workspace.control(self.home, db.id, resume)["ok"])
            db.begin_turn("manager", "plan")
            db.event("turn_started", "manager")
            db.end_turn("manager", 1, True)
            self.assertTrue(workspace.control(self.home, db.id, resume)["ok"])
            account.return_value = second
            launch.reset_mock()
            before = db.events()
            for fields in ({}, {"expected_account": None}, {"expected_account": first}):
                with self.assertRaisesRegex(workspace.ActionConflict, "重新确认"):
                    workspace.control(self.home, db.id, dict(resume, **fields))
            launch.assert_not_called()
            self.assertEqual(before, db.events())
            self.assertTrue(workspace.control(self.home, db.id, dict(resume, expected_account=second))["ok"])
            launch.assert_called_once()

    def test_manual_binding_and_action_guards(self):
        from tenon_runtime import pilot, workspace

        form = dict(problem="one", system_env="basic", request_id="D" * 32)
        with self.assertRaises(RunError):
            create(self.home, form, thread="missing")
        self.assertEqual(run_ids(self.home), [])
        with pilot._store(self.home) as db:
            thread = pilot._thread(db, "", "", create=True)["id"]
        result = create(self.home, form, thread=thread)
        self.assertEqual(create(self.home, form, thread=thread), result)
        key = result["id"]
        view = pilot.dispatch(self.home, dict(action="read", run=key, thread=thread))
        self.assertEqual(view["thread"]["run"], key)
        with self.assertRaises(workspace.ActionConflict):
            workspace.control(self.home, key, dict(action="stop", expected_state="running"))
        with self.assertRaises(workspace.InvalidAction):
            workspace.control(self.home, key, dict(action="resume", actor="owner"))
        with patch.dict(os.environ, TENON_TOKEN_FILE="untrusted"), self.assertRaises(workspace.ActionDenied):
            workspace.control(self.home, key, dict(action="stop"))
        self.assertTrue(workspace.control(self.home, key, dict(action="stop"))["ok"])
        self.assertEqual(Journal.select(self.home, key).info()["state"], "stopped")

    def test_edit_replaces_only_unstarted_input_and_preserves_metadata(self):
        db = self.prepare(problem="old", budget=dict(min_remaining_percent=15))
        before = db.info()
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (json.dumps(dict(before["config"], favorite=True)),))
        uploads = [attachment("a.tex", "heading\r\nbody\r\n"), attachment("ref.txt", "more")]
        request = dict(edit=db.id, title="new", files=uploads, max_agents=2)
        self.assertEqual(create(self.home, request), {"id": db.id})
        row = db.info()
        self.assertEqual(row["config"]["title"], "new")
        self.assertEqual(row["created"], before["created"])
        self.assertTrue(row["config"]["favorite"])
        self.assertEqual(row["config"]["min_remaining_percent"], 15)
        self.assertEqual(template(self.home, db.id)["files"], uploads)
        self.assertTrue(inspect_run(db)["ok"])
        lines = (db.path / "input/paper.tex").read_text().splitlines()
        for span, doc in zip(row["config"]["file_ranges"], uploads):
            self.assertEqual(lines[span["start"] - 1 : span["end"]], doc["content"].splitlines())
        # A failure midway through publication must put the whole old input back.
        rename = Path.rename

        def fail(path, target):
            if path.name == "project" and target == db.project:
                raise OSError("test rollback")
            return rename(path, target)

        with patch("pathlib.Path.rename", fail), self.assertRaises(RunError):
            create(self.home, dict(edit=db.id, problem="other"))
        self.assertTrue(inspect_run(db)["ok"])
        self.assertEqual(template(self.home, db.id)["files"], uploads)
        db.start()
        db.state("paused")
        self.assertFalse(template(self.home, db.id)["editable"])
        with self.assertRaises(RunError):
            create(self.home, request)

    def test_template_uses_saved_material_and_no_external_file_links(self):
        folder = self.root / "background"
        small_workspace(folder, "Base")
        db = self.prepare(problem="one", files=[attachment("note.txt")], environment=str(folder))
        shutil.rmtree(folder)
        link = db.path / "input/.uploads/note.txt"
        link.unlink()
        link.symlink_to(db.database)
        saved = template(self.home, db.id)
        self.assertTrue(saved["environment_missing"])
        self.assertEqual(saved["missing"], ["note.txt"])
        self.assertEqual(saved["files"], [])
        self.assertFalse(saved["can_reuse"])
        with self.assertRaises(RunError):
            create(self.home, dict(problem="two", reuse=db.id))

    def test_explicit_reuse_checks_exported_hashes_and_excludes_prior_state(self):
        db = self.prepare(problem="original")
        db.state("completed")
        root = db.project / "main"
        (root / "Result.lean").write_text("import Init\n")
        sources = {f"main/{p.name}": (p, hashlib.sha256(p.read_bytes()).hexdigest()) for p in root.iterdir()}
        (root / "Private.lean").write_text("not in manifest")
        with patch("tenon_runtime.monitor_report.verified_sources", return_value=(root, sources)):
            self.assertTrue(template(self.home, db.id)["can_reuse"])
            replica = self.prepare(problem="new", reuse=db.id)
            self.assertTrue((replica.project / "main/Result.lean").is_file())
            self.assertFalse((replica.project / "main/Private.lean").exists())
            self.assertFalse((replica.project / "main/.tenon").exists())
            self.assertEqual(template(self.home, replica.id)["environment"], "")
            (root / "Result.lean").write_text("changed")
            with self.assertRaisesRegex(RunError, "变更"):
                create(self.home, dict(problem="another", reuse=db.id))

    def test_supervisor_handoff_keeps_external_workspace_and_shared_home(self):
        parent = self.root / "custom"
        parent.mkdir()
        journal = self.prepare(problem="test", location=str(parent))

        def run(supervisor):
            self.assertEqual(supervisor.db.home, self.home)
            self.assertEqual(supervisor.db.path, parent / journal.id)
            supervisor.db.state("paused")

        def handoff(command, **options):
            self.assertEqual(command[-1], str(self.home))
            (fd,) = options["pass_fds"]
            supervise(Path(command[-3]), os.dup(fd), home=Path(command[-1]))

        with (
            patch("tenon_runtime.runtime.subprocess.Popen", handoff),
            patch("tenon_runtime.runtime.signal.signal"),
            patch("tenon_runtime.runtime.Supervisor.run", run),
        ):
            launch(journal)
        self.assertEqual(journal.info()["state"], "paused")
        self.assertTrue((self.home / "checkpoints" / journal.id).is_dir())
        self.assertFalse((parent.parent / "checkpoints").exists())
        self.assertTrue(inspect_run(journal)["ok"])
