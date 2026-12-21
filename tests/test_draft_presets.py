"""Version-bound diagnostics and lightweight, scoped task interfaces."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tenon_runtime.lean import LeanError
from tenon_runtime.proof import ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.session import DraftChanged, Session
from tenon_runtime.state import Journal, RunError, encode


def target(key):
    return dict(
        workspace="main",
        file=f"Main/{key}.lean",
        decl=f"Main.{key}",
        header=f"import Init\ntheorem Main.{key} : True := by",
    )


def child(key):
    return dict(id=key, statement=key, target=target(key))


class DraftPresetTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.home = Path(temp.name).resolve()
        db = self.db = Journal.new(self.home)
        source = new_input(db.path / "input", "Parent", None, None, "leanprover/lean4:v4.35.0")
        self.p = ProofProject.prepare(source, db.project)
        self.p.route(
            "problem", "combine", [child("left"), child("right")], steps=["combine"], target=target("parent")
        )
        db.init(
            self.p,
            source,
            dict(
                plan="plan.json",
                management="layered",
                max_agents=4,
                max_turns=10,
                attempts=2,
                codex="disabled",
                lean_timeout=5,
            ),
        )
        self.owner = self.open()

    def open(self, **kwargs):
        s = Session.open(self.db.id, home=self.home, **kwargs)
        self.addCleanup(s.close)
        return s

    def worker(self, key="left"):
        name = "prover:" + key
        (job,) = self.db.assign([dict(agent=name, goal=key, workspace="main", instruction="test")])
        s = Session._internal(self.db, self.p, name, job)
        self.addCleanup(s.close)
        return s

    def test_edit_checks_exact_saved_revision_without_formal_submission(self):
        s = self.worker()

        def inspect(folder, file, text, *, modules, revision):
            self.assertIn("sentinel", text)
            # A second connection can take a write transaction during the check.
            with self.db.connect(write=True) as db:
                row = db.execute("SELECT revision,base,proof FROM drafts WHERE task='left'").fetchone()
            self.assertEqual(tuple(row), (1, revision[0], "sentinel"))
            self.assertEqual(revision[0], revision[1]())
            return dict(
                ok=False, diagnostics=[dict(severity="error", message="unsolved goals\n⊢ first\n\n⊢ last")]
            )

        with patch.object(s._lean, "check", side_effect=inspect) as checker:
            result = s.call("proof.edit", proof="sentinel", revision=0, check=True)
            self.assertEqual(checker.call_count, 1)
            trial = result["check"]
            self.assertFalse(trial["ok"])
            self.assertEqual(trial["first_goal"], "unsolved goals\n⊢ first")
            self.assertEqual((trial["revision"], trial["base"]), (1, result["base"]))
            self.assertEqual(s.call("lean.diagnostics")["result"], trial)
            self.assertNotIn("check", s.call("proof.edit", proof="second", revision=1, check=False))
            self.assertEqual(checker.call_count, 1)
        self.assertIsNone(s.call("lean.diagnostics")["result"])
        self.assertFalse((self.p.root / "main/Main/left.lean").exists())
        self.assertEqual(self.db.pending()[0]["state"], "assigned")

    def test_conditional_overlay_and_unavailable_checker_preserve_edit(self):
        s = self.worker("problem")
        with patch.object(s._lean, "check", return_value=dict(ok=True, diagnostics=[])) as checker:
            result = s.call("proof.edit", proof="sentinel", check=True)
        self.assertIn("«Main.left»", checker.call_args.args[2])
        self.assertTrue(result["check"]["ok"])
        self.assertFalse(self.db.conditions())
        with patch.object(s._lean, "check", side_effect=LeanError("timeout")):
            result = s.call("proof.edit", proof="second", check=True)
        self.assertFalse(result["check"]["ok"])
        self.assertEqual(result["check"]["error"], "timeout")
        self.assertEqual(s.call("proof.read")["proof"], "second")

    def test_uses_same_lean_document_for_first_failing_tactic(self):
        s = self.worker()
        error = dict(severity="error", message="unknown tactic", line=3, column=3)
        with (
            patch.object(s._lean, "check", return_value=dict(ok=False, diagnostics=[error])) as check,
            patch.object(s._lean, "goals", return_value=dict(goals=["open", "other"])) as goals,
        ):
            result = s.call("proof.edit", proof="sentinel", check=True)
        self.assertEqual(result["check"]["first_goal"], "open")
        self.assertEqual(result["check"]["error_region"], "proof")
        with patch("tenon_runtime.session.preview", return_value="changed"):
            self.assertTrue(s.call("lean.diagnostics")["stale"])
        self.assertEqual(goals.call_args.args, check.call_args.args)
        self.assertEqual(goals.call_args.kwargs["revision"], check.call_args.kwargs["revision"])
        self.assertEqual(goals.call_args.kwargs["line"], 3)
        (log,) = self.owner.call("log.query", tool="proof.edit")
        self.assertTrue(log["check"])
        self.assertFalse(log["ok"])
        self.assertNotIn("sentinel", encode(log))

    def test_version_conflict_returns_metadata_and_never_overwrites(self):
        s = self.worker()
        saved = s.call("proof.edit", proof="private_content")
        with self.assertRaises(DraftChanged) as stale:
            s.call("proof.edit", revision=0, proof="replaced", check=True)
        self.assertEqual(stale.exception.current["revision"], 1)
        self.assertEqual(stale.exception.current["changed"], ["revision"])
        self.assertNotIn("private_content", encode(stale.exception.current))
        (self.p.root / "main/lean-toolchain").write_text("changed")
        with self.assertRaises(DraftChanged) as changed:
            s.call("proof.edit", revision=1, proof="new", base=saved["base"], check=True)
        self.assertEqual(changed.exception.current["changed"], ["base"])
        self.assertTrue(changed.exception.current["stale"])
        self.assertNotEqual(changed.exception.current["base"], saved["base"])
        self.assertEqual(s.call("proof.read")["proof"], "private_content")

    def test_race_during_check_cannot_attach_results_to_another_edit(self):
        s = self.worker()

        def concurrent_edit(*args, **kwargs):
            s._save_draft("left", "newer", 1, base=self.p.base("left"))
            return dict(ok=True, diagnostics=[])

        with patch.object(s._lean, "check", side_effect=concurrent_edit), self.assertRaises(DraftChanged):
            s.call("proof.edit", proof="first", check=True)
        self.assertEqual(s.call("proof.read")["proof"], "newer")
        self.assertEqual(s.call("lean.diagnostics"), dict(task="left", revision=2, result=None))

    def test_interfaces_across_sessions_and_route_changes(self):
        def read(since=""):
            return self.open().call("task.context", task="problem", view="interfaces", since=since)

        with patch.object(ProofProject, "context", side_effect=AssertionError("full workspace walk")):
            first = read()
            self.assertFalse(first["delta"])
            self.assertNotIn("_hashes", first)
            self.assertEqual(set(first["interfaces"]), {"problem", "left", "right"})
            self.assertEqual(first["interfaces"]["left"]["header"], target("left")["header"])
            self.assertEqual(first["interfaces"]["left"]["reuse"], "premise")
            self.assertEqual(first["interfaces"]["problem"]["dependencies"], ["left", "right"])
            self.assertEqual(read(first["version"])["interfaces"], {})
            self.assertFalse(read("unknown")["delta"])
        self.p.route("problem", "change", [child("fresh"), "right"], reason="update", steps=[])
        changed = read(first["version"])
        self.assertTrue(changed["delta"])
        self.assertEqual(changed["removed"], ["left"])
        self.assertEqual(set(changed["interfaces"]), {"problem", "fresh"})
        self.assertNotEqual(changed["version"], first["version"])
        self.worker("right")
        active = read(changed["version"])
        self.assertEqual(set(active["interfaces"]), {"right"})
        self.assertEqual(active["interfaces"]["right"]["activity"], "assigned")
        self.assertNotIn("interface_hashes", encode(self.owner.call("log.query")))
        self.assertNotIn("theorem Main", encode(self.db.events()))
        with self.assertRaises(RunError):
            self.owner.call("task.context", task="problem", since=changed["version"])

    def test_interface_cursor_cannot_cross_grant_or_task(self):
        first = self.owner.call("task.context", task="problem", view="interfaces")
        self.owner.call("role.grant", name="local", grant="observer", task="problem")
        observer = self.open(role="observer")
        changed = observer.call("task.context", task="problem", view="interfaces", since=first["version"])
        self.assertFalse(changed["delta"])
        self.assertEqual(list(changed["interfaces"]), ["problem"])
        self.assertEqual(changed["interfaces"]["problem"]["dependencies"], [])
        self.assertFalse(changed["removed"])
        with self.assertRaises(RunError):
            observer.call("task.context", task="left", view="interfaces")
        self.assertFalse(
            self.owner.call("task.context", task="left", view="interfaces", since=first["version"])["delta"]
        )
        with Session._internal(self.db, self.p, "manager:left") as manager:
            visible = manager.call("task.context", task="right", view="interfaces")
            self.assertEqual(list(visible["interfaces"]), ["right"])

    def test_unverified_definition_and_blocked_task_are_not_claim_premises(self):
        value = dict(target("value"), header="import Init\ndef Main.value : Nat := by")
        self.p.route(
            "left",
            "use definition",
            [dict(id="value", target=value, statement="value", kind="definition")],
            steps=[],
        )
        first = self.owner.call("task.context", task="left", view="interfaces")
        self.assertEqual(first["interfaces"]["value"]["reuse"], "await_definition")
        self.assertEqual(first["interfaces"]["left"]["reuse"], "premise")
        self.p.block("value", "missing input")
        update = self.owner.call("task.context", task="left", view="interfaces", since=first["version"])
        self.assertTrue(update["delta"])
        self.assertEqual(update["interfaces"]["value"]["reuse"], "unavailable")
        self.assertEqual(update["interfaces"]["left"]["reuse"], "unavailable")
