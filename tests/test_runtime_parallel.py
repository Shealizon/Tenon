"""Run-local queue and LeanBlock tests, without the user's home or any model calls."""

from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import Mock, patch

from cases.prepare import prepare
from tenon.kernel_gate import revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.plan import Plan
from tenon.store import Store
from tenon_runtime.declarations import block_file, extend_target, module_imports, module_name, module_nodes
from tenon_runtime.lean import LeanTools
from tenon_runtime.parallel import ToolQueue, conflicts, dispatch_conflicts, independent, proposal_interfaces
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor, assignments
from tenon_runtime.session import DispatchWait, Session
from tenon_runtime.state import Journal, RunError, task_scope


def claim(key):
    return dict(
        workspace="main",
        file=f"Main/{key}.lean",
        decl=f"Main.{key}",
        header=f"import Init\ntheorem Main.{key} : True := by",
    )


def helper(kind="def", name="shared", file="Shared"):
    end = "Nat :=" if kind == "def" else "True := by"
    return dict(
        file=f"Main/{file}.lean", decl="Main." + name, header=f"import Init\n{kind} Main.{name} : {end}"
    )


class LeanQueueTests(unittest.TestCase):
    def setUp(self):
        sample = patch("tenon_runtime.proof._memory_pressure", return_value=(1, None))
        self.pressure = sample.start()
        self.addCleanup(sample.stop)

    def test_protect_failed_document_until_session_ends_and_measure_admission(self):
        queue = ToolQueue()
        a, b = Mock(keep_failed=True), Mock(keep_failed=False)
        for editor in (a, b):
            with queue.read(), queue.checking(editor, "draft"):
                pass
        timing = {}
        with queue.read(), queue.checking(timing=timing) as wait:
            self.assertEqual(wait, timing["lean_wait_ms"])
            a.close.assert_not_called()
            b.close.assert_called_once()
        self.assertEqual(timing["lean_busy"], 0)
        self.assertEqual(timing["lean_ahead"], 0)
        self.assertFalse(timing["lean_verifying"])
        for field in ("lean_hold_ms", "lean_close_ms", "lean_queue_ms", "lean_relock_ms"):
            self.assertGreaterEqual(timing[field], 0)
        queue.forget(a)
        self.assertEqual(queue._idle, [None, None])

    def test_evicted_editor_cannot_reopen_before_old_server_closes(self):
        queue = ToolQueue()
        closing, finish, reopened = (threading.Event() for _ in range(3))
        a, b = Mock(), Mock()
        a.close.side_effect = lambda: (closing.set(), finish.wait(5))

        def use(editor):
            with queue.read(), queue.checking(editor, "draft"):
                if editor is a and closing.is_set():
                    reopened.set()

        use(a)
        use(b)
        with ThreadPoolExecutor(max_workers=2) as pool:
            evict = pool.submit(use, Mock())
            self.assertTrue(closing.wait(3))
            retry = pool.submit(use, a)
            try:
                with queue.condition:
                    self.assertTrue(queue.condition.wait_for(lambda: queue._pending or reopened.is_set(), 2))
                    self.assertFalse(reopened.is_set())
            finally:
                finish.set()
            evict.result(5)
            retry.result(5)
        self.assertTrue(reopened.is_set())
        self.assertEqual(queue.active, 0)

    def test_private_build_keeps_one_editor_and_releases_capacity_on_failure(self):
        queue = ToolQueue()
        entered = threading.Event()

        def check():
            with queue.read(), queue.checking():
                entered.set()

        with ThreadPoolExecutor(max_workers=1) as pool, queue.read(), queue.checking():
            with queue.commit(), self.assertRaises(ValueError), queue.detached():
                blocked = pool.submit(check)
                with queue.condition:
                    self.assertTrue(queue.condition.wait_for(lambda: queue._pending, 3))
                self.assertFalse(entered.is_set())
                raise ValueError()
            blocked.result(5)
            self.assertTrue(entered.is_set())
        self.assertEqual(queue.active, 0)

    def test_hot_limits_and_fifo_include_private_build_and_downstream(self):
        queue = ToolQueue(lean_slots=1)
        entered, leave = threading.Event(), threading.Event()

        def verify():
            with task_scope("prove:root"), queue.commit(), queue.detached():
                with queue.lean(verifier=True, workers=3) as count:
                    entered.set()
                    leave.wait(5)
                    return count

        with ThreadPoolExecutor(max_workers=1) as pool, queue.read(), queue.checking():
            future = pool.submit(verify)
            with queue.condition:
                self.assertTrue(queue.condition.wait_for(lambda: queue._pending, 3))
            self.assertEqual(queue.lean_snapshot()["waiting"], ["prove:root"])
            # A queued publication cannot hold the writer lock while the
            # running editor tries to re-read its revision.
            with queue.read():
                self.assertIsNone(queue.writer)
            queue.configure_lean(3)
            self.assertTrue(entered.wait(3))
            self.assertEqual(queue.lean_snapshot()["active"], 3)
            self.assertTrue(queue.lean_snapshot()["verifying"])
            queue.configure_lean(1)
            self.assertEqual(queue.lean_snapshot()["limit"], 1)
            self.assertEqual(queue.lean_snapshot()["active"], 3)
            leave.set()
            self.assertEqual(future.result(5), 2)
            self.assertFalse(queue._idle)
        self.assertEqual(queue.lean_snapshot()["active"], 0)
        self.assertEqual(queue._idle, [None])
        with queue.commit(), queue.detached(), queue.lean(verifier=True, workers=3) as count:
            self.assertEqual(count, 1)
        for value in (-1, 9, 2.5, True):
            with self.assertRaises(ValueError):
                queue.configure_lean(value)

    def test_pressure_retires_idle_editors_without_preempting_active_checks(self):
        queue = ToolQueue(3)
        editor = Mock()
        with queue.read(), queue.checking(editor, "draft"):
            pass
        with queue.read(), queue.checking():
            self.pressure.return_value = (4, None)
            queue.pressure.last = None
            queue.sample_lean()
            editor.close.assert_called_once()
            state = queue.lean_snapshot()
            self.assertEqual((state["limit"], state["active"]), (1, 1))
            self.assertTrue(state["pressure"])
            runner = Mock(queue=queue)
            sampled = Supervisor._resources(runner)["lean"]["pressure_checked_at"]
            queue.sample_lean()
            self.assertGreater(sampled, 0)
            self.assertEqual(Supervisor._resources(runner)["lean"]["pressure_checked_at"], sampled)
            queue.configure_lean(8)
            self.assertEqual(queue.lean_snapshot()["limit"], 1)
        self.assertEqual(queue._idle, [None])

    def test_eviction_causes_without_changing_slot_limit(self):
        for reason in ("verification", "capacity", "limit", "pressure"):
            with self.subTest(reason=reason):
                self.pressure.return_value = (1, None)
                editor = LeanTools()
                queue = ToolQueue(2 if reason in ("limit", "pressure") else 1)
                with queue.read(), queue.checking(editor, "draft"):
                    pass
                with patch.object(editor, "close") as close:
                    if reason == "verification":
                        with queue.lean(verifier=True):
                            pass
                    elif reason == "capacity":
                        with queue.lean(editor=Mock()):
                            pass
                    else:
                        with queue.lean():
                            if reason == "limit":
                                queue.configure_lean(1)
                            else:
                                self.pressure.return_value = (4, None)
                                queue.pressure.last = None
                                queue.sample_lean()
                    close.assert_called_once_with(reason=reason)
                self.assertEqual(len(queue._idle), 1)
                self.assertEqual(queue.lean_snapshot()["limit"], 1)

    def test_extra_callers_do_not_evict_a_reusable_failed_draft(self):
        q = ToolQueue(2)
        editor = Mock(keep_failed=True)
        with q.read(), q.checking(editor, "draft"):
            pass
        with q.commit(), q.detached(task="prove:a"), q.lean(verifier=True, workers=2) as count:
            self.assertEqual(count, 1)
            self.assertEqual(q.lean_snapshot()["running"], ["prove:a"])
        with q.read(), q.checking(editor, "draft"):
            editor.close.assert_not_called()

    def test_warm_build_skips_queue_and_cold_build_waits_without_the_writer(self):
        q = ToolQueue(1)
        with tempfile.TemporaryDirectory() as root:
            p = ProofProject(root, "plan.json", "a")
            p.workspaces = ["main"]
            p.targets = {"a": claim("a")}
            manifest = Path(root) / "main" / "lake-manifest.json"
            manifest.parent.mkdir()
            manifest.write_text("{}")
            jobs = [{"goal": "a"}]

            def cold():
                with p.preparing(q, jobs):
                    return q.lean_snapshot()["running"]

            with ThreadPoolExecutor(max_workers=1) as pool:
                with q.lean(task="prove:b"):
                    with p.preparing(q, jobs):
                        self.assertEqual(q.lean_snapshot()["running"], ["prove:b"])
                    manifest.unlink()
                    f = pool.submit(cold)
                    with q.condition:
                        self.assertTrue(q.condition.wait_for(lambda: q._pending, 3))
                        self.assertIsNone(q.writer)
                self.assertEqual(f.result(3), ["prove:a"])

    def test_final_verification_accumulates_each_workspace_in_one_receipt(self):
        with tempfile.TemporaryDirectory() as root, patch("tenon_runtime.parallel.monotonic") as clock:
            clock.return_value = 0
            p = ProofProject(root, "plan.json", "a")
            p.lean_queue = ToolQueue(1)

            def audit(workspace, checks, incremental, workers):
                self.assertEqual(workers, 0)
                self.assertEqual(p.lean_queue.lean_snapshot()["active"], 1)
                clock.return_value += 1
                if workspace == "b":
                    raise ProofError("failure")

            with (
                p.operation(
                    run_id="test",
                    call_id="1",
                    actor="system:verifier",
                    actor_type="system",
                    role="verifier",
                    task=None,
                    tool="verify.run",
                    channel="runtime",
                ) as receipt,
                patch.object(p, "_audit", side_effect=audit),
            ):
                p._verify("a", {"t": "caller"})
                with self.assertRaises(ProofError):
                    p._verify("b", {"t": "caller"})
            self.assertEqual(receipt["timing"]["lean_hold_ms"], 2000)
            self.assertEqual(receipt["timing"]["lean_queue_ms"], 0)
            self.assertEqual(p.lean_queue.lean_snapshot()["active"], 0)

    def test_auto_grows_only_on_queue_demand_with_recent_healthy_samples(self):
        with (
            patch("tenon_runtime.parallel.os.cpu_count", return_value=10),
            patch("tenon_runtime.parallel.monotonic") as clock,
            patch("tenon_runtime.proof.time.monotonic", clock),
        ):
            clock.return_value = 0
            q = ToolQueue()
            q.sample_lean()
            clock.return_value = 10
            q.sample_lean()
            self.assertEqual(q.lean_snapshot()["limit"], 2)
            with ThreadPoolExecutor(max_workers=1) as pool, q.lean(workers=2):

                def extra():
                    with q.lean():
                        return q.lean_snapshot()["active"]

                f = pool.submit(extra)
                with q.condition:
                    self.assertTrue(q.condition.wait_for(lambda: q._pending, 3))
                clock.return_value = 15
                q.sample_lean()
                self.assertEqual(f.result(3), 3)
            clock.return_value = 76
            q.sample_lean()
            self.assertEqual(q.lean_snapshot()["limit"], 2)

    def test_check_admission_preserves_arrival_order(self):
        queue = ToolQueue()
        admitted = []

        def check(number):
            with queue.read(), queue.checking(Mock() if number % 2 else None):
                admitted.append(number)

        with ThreadPoolExecutor(max_workers=5) as pool, queue.read(), queue.checking():
            with queue.read(), queue.checking():
                futures = []
                for i in range(5):
                    futures.append(pool.submit(check, i))
                    with queue.condition:
                        self.assertTrue(queue.condition.wait_for(lambda: len(queue._pending) == i + 1, 3))
            for f in futures:
                f.result(5)
        self.assertEqual(admitted, list(range(5)))
        self.assertEqual(queue.active, 0)

    def test_waiting_editor_does_not_hold_project_reader(self):
        queue = ToolQueue()
        active = threading.Barrier(3)
        release, waiting, third = threading.Event(), threading.Event(), threading.Event()

        def hold():
            with queue.read(), queue.checking(Mock(), "draft"):
                active.wait(5)
                release.wait(5)

        def conditional():
            with queue.read():
                waiting.set()
                with queue.checking():
                    third.set()

        with ThreadPoolExecutor(max_workers=3) as pool:
            a, b = pool.submit(hold), pool.submit(hold)
            active.wait(5)
            c = pool.submit(conditional)
            self.assertTrue(waiting.wait(5))
            try:
                with queue.commit():
                    self.assertFalse(third.is_set())
                    self.assertEqual(queue.active, 0)
                    release.set()
                    self.assertTrue(third.wait(3))
            finally:
                release.set()
            for f in (a, b, c):
                f.result()
        self.assertEqual(queue.active, 0)

    def test_reuse_evict_and_release_after_error(self):
        queue = ToolQueue()
        a, b, c = Mock(), Mock(), Mock()
        for editor in (a, b, a):
            with queue.read(), queue.checking(editor, "draft"):
                pass
        a.close.assert_not_called()
        b.close.assert_not_called()
        with self.assertRaises(ValueError), queue.read(), queue.checking(c, "draft"):
            b.close.assert_called_once()
            raise ValueError()
        with queue.read(), queue.checking(a, "type"):
            a.close.assert_called_once()
        self.assertEqual(len(queue._idle), 2)
        self.assertEqual(queue.active, 0)


class ParallelTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = db = Journal.new(Path(temp.name).resolve())
        source = new_input(db.path / "input", "two tasks", None, None, "leanprover/lean4:v4.35.0")
        data = json.loads(source.read_text())
        data["goals"]["problem"].update(kind="group", children=["lhs", "rhs"], via="both")
        data["goals"].update({k: dict(statement=k, kind="leaf") for k in ("lhs", "rhs")})
        source.write_text(json.dumps(data))
        self.project = p = ProofProject.prepare(source, db.project)
        db.init(
            p,
            source,
            dict(
                plan="plan.json",
                max_agents=3,
                max_turns=20,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
            ),
        )
        self.supervisor = Supervisor(db)
        self.supervisor.project = p
        self.director = Session._internal(db, p, "director")
        self.addCleanup(self.director.close)
        self.ws = db.project / "main"
        self.jobs = [
            dict(agent=f"worker-{i}", goal=k, workspace="main", instruction="trial")
            for i, k in enumerate(("lhs", "rhs"), 1)
        ]

    def dispatch(self):
        for job in self.jobs:
            self.project.declare(job["goal"], claim(job["goal"]))
        contexts = {j["goal"]: self.project.context(j["goal"]) for j in self.jobs}
        self.supervisor._act(dict(kind="dispatch", jobs=self.jobs), "", contexts, self.director)
        return self.db.pending()

    def deliver(self, job, module=None):
        result = dict(
            proof="placeholder_body", message="candidate", parts=[], base=self.project.base(job["goal"])
        )
        if module:
            result.update(modules=[module], parts=[dict(decl=module["decl"], body="aux_body")])
        self.db.job(job, "delivered", result=result)

    def _foreign_bundle_job(self):
        self.project.declare("lhs", claim("lhs"))
        (first,) = self.db.assign([self.jobs[0]])
        with self.supervisor._session(first["agent"], first) as author:
            author.call("claim.create", decl="Main.unit", signature=": True", body="exact True.intro")
            author.call("claim.create", decl="Main.useUnit", signature=": True", body="exact Main.unit")
            author.call("proof.edit", proof="exact Main.useUnit\n")
        self.db.job(first, "rejected", "handoff")
        (second,) = self.db.assign([dict(self.jobs[0], agent="worker-2")])
        worker = self.supervisor._session(second["agent"], second)
        worker._queue = self.supervisor.queue
        self.addCleanup(worker.close)
        return worker, second

    @staticmethod
    def _confirm(worker):
        view, read = worker._read_bundle()
        return dict(keep="bundle", receipt=read["receipt"], revision=view["revision"], base=view["base"])

    def test_bundle_handoff_requires_read_exact_confirmation_and_fresh_check(self):
        worker, job = self._foreign_bundle_job()
        original = worker._saved("lhs")
        with self.assertRaises(RunError):
            worker._keep_bundle({})
        with patch.object(worker._lean, "check") as check:
            for change in (
                dict(receipt=""),
                dict(revision=1),
                dict(revision=True),
                dict(base=""),
                dict(keep="body"),
                dict(proof="x"),
                dict(parts=[]),
                dict(check=False),
            ):
                args = self._confirm(worker)
                with self.assertRaises(RunError):
                    worker._keep_bundle(dict(args, **change))
                with self.assertRaises(RunError):
                    worker._keep_bundle(args)
            with self.supervisor._session(job["agent"], job) as other:
                with self.assertRaises(RunError):
                    other._keep_bundle(self._confirm(worker))
            check.assert_not_called()
            check.return_value = dict(ok=False, diagnostics=[])
            with self.assertRaises(RunError):
                worker._keep_bundle(self._confirm(worker))
            self.assertEqual(worker._saved("lhs"), original)
            check.return_value = dict(ok=True, diagnostics=[])
            args = self._confirm(worker)
            view = worker._keep_bundle(args)
            self.assertEqual(check.call_count, 2)
            self.assertEqual(view["revision"], original["revision"] + 1)
            self.assertEqual(view["author"], job["agent"])
            self.assertIsNone(worker._saved("lhs")["diagnostics"])
            self.assertEqual(self.db.pending()[0]["state"], "assigned")
            for key in ("base", "proof", "modules", "parts", "reuse"):
                self.assertEqual(view[key], original[key])
            with self.assertRaises(RunError):
                worker._keep_bundle(args)
            with self.assertRaises(RunError):
                worker._read_bundle()
            self.assertEqual(len(self.db.rows("SELECT * FROM draft_handoff_history")), 1)

    def _replace_bundle_body(self, worker, proof):
        from tenon_runtime.draft_intent import ReplacementRequired

        with self.assertRaises(ReplacementRequired) as request:
            worker.call("proof.edit", proof=proof)
        worker.call("proof.edit", proof=proof, **request.exception.review)

    def test_bundle_handoff_rejects_superseded_worker_and_read(self):
        worker, job = self._foreign_bundle_job()
        stale = self._confirm(worker)
        self._replace_bundle_body(worker, "exact True.intro")
        fresh = worker._saved("lhs")
        with patch.object(worker._lean, "check") as check, self.assertRaises(RunError):
            worker._keep_bundle(stale)
        check.assert_not_called()
        self.assertEqual(worker._saved("lhs"), fresh)

    def test_bundle_handoff_rechecks_authority_and_base_after_lean(self):
        worker, job = self._foreign_bundle_job()
        original = worker._saved("lhs")
        path = self.ws / "lean-toolchain"
        data = path.read_bytes()

        def change(*args, **kwargs):
            path.write_bytes(data + b"\n")
            return dict(ok=True, diagnostics=[])

        with patch.object(worker._lean, "check", side_effect=change), self.assertRaises(RunError):
            worker._keep_bundle(self._confirm(worker))
        path.write_bytes(data)
        self.assertEqual(worker._saved("lhs"), original)

        def release(*args, **kwargs):
            self.db.job(job, "rejected", "retired")
            return dict(ok=True, diagnostics=[])

        with patch.object(worker._lean, "check", side_effect=release), self.assertRaises(RunError):
            worker._keep_bundle(self._confirm(worker))
        self.assertEqual(worker._saved("lhs"), original)

    def test_bundle_handoff_rechecks_commission_inside_save(self):
        worker, _ = self._foreign_bundle_job()
        before = self.db.rows("SELECT * FROM drafts")
        config = self.db.info()["config"]

        def replace_commission(*args, **kwargs):
            with self.db.connect(write=True) as db:
                db.execute("UPDATE run SET config=?", (json.dumps(dict(config, revision=2)),))
            return dict(ok=True, diagnostics=[])

        with patch.object(worker._lean, "check", side_effect=replace_commission):
            with self.assertRaisesRegex(RunError, "委托"):
                worker._keep_bundle(self._confirm(worker))
        self.assertEqual(self.db.rows("SELECT * FROM drafts"), before)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='draft_handoff'"))
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_handoff_history'"))

    def test_bundle_handoff_refuses_different_parts_during_check(self):
        worker, job = self._foreign_bundle_job()
        old = worker._saved("lhs")

        def change(*args, **kwargs):
            with self.supervisor._session(job["agent"], job) as other:
                other.call("claim.create", decl="Main.unit", signature=": True", body="trivial")
            return dict(ok=True, diagnostics=[])

        with patch.object(worker._lean, "check", side_effect=change), self.assertRaises(RunError):
            worker._keep_bundle(self._confirm(worker))
        updated = worker._saved("lhs")
        self.assertEqual(updated["revision"], old["revision"] + 1)
        self.assertNotEqual(updated["parts"], old["parts"])
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='draft_handoff'"))

    def test_bundle_handoff_fails_closed_if_the_read_is_truncated(self):
        worker, job = self._foreign_bundle_job()
        self._replace_bundle_body(worker, "--" + "x" * 25000 + "\nexact Main.useUnit")
        self.db.job(job, "rejected", "next")
        (third,) = self.db.assign([self.jobs[0]])
        with self.supervisor._session(third["agent"], third) as next_worker:
            with self.assertRaisesRegex(RunError, "超出回读上限"):
                next_worker._read_bundle()
            with self.assertRaises(RunError):
                next_worker._keep_bundle({})
            self.assertEqual(next_worker._saved("lhs")["author"], worker.actor.name)

    def test_bundle_handoff_atomic_archive_and_interruption(self):
        from tenon_runtime.lean import LeanInputsChanged

        worker, job = self._foreign_bundle_job()
        original = worker._saved("lhs")
        with patch.object(worker._lean, "check", side_effect=LeanInputsChanged("retry")) as check:
            with self.assertRaises(RunError):
                worker._keep_bundle(self._confirm(worker))
            check.assert_called_once()
        with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
            with patch("tenon_runtime.session.record", side_effect=RunError("archive error")):
                with self.assertRaisesRegex(RunError, "archive error"):
                    worker._keep_bundle(self._confirm(worker))
        self.assertEqual(worker._saved("lhs"), original)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='draft_handoff'"))
        self.assertFalse(self.db.rows("SELECT 1 FROM sqlite_master WHERE name='draft_handoff_history'"))

    def test_bundle_handoff_guards_after_check_before_save(self):
        worker, job = self._foreign_bundle_job()
        offer = self._confirm(worker)
        original = worker._saved("lhs")
        call = worker._model_call

        def replace(name, **args):
            with self.supervisor._session(job["agent"], job) as concurrent:
                self._replace_bundle_body(concurrent, "exact True.intro")
            return call(name, **args)

        with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
            with patch.object(worker, "_model_call", side_effect=replace), self.assertRaises(RunError):
                worker._keep_bundle(offer)
        updated = worker._saved("lhs")
        self.assertEqual(updated["revision"], original["revision"] + 1)
        self.assertEqual(updated["proof"], "exact True.intro")
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='draft_handoff'"))

    def test_bundle_handoff_publication_requires_unchanged_delivery(self):
        from tenon_runtime.declarations import StaleCandidate

        worker, job = self._foreign_bundle_job()
        with patch.object(worker._lean, "check", return_value=dict(ok=True, diagnostics=[])):
            view = worker._keep_bundle(self._confirm(worker))
        result = {k: view[k] for k in ("proof", "base", "revision", "modules", "reuse", "parts")}
        self.db.job(job, "delivered", result=result)
        (delivery,) = self.db.pending()
        worker._submission = delivery["result"]
        candidate = dict(result, author=job["agent"])
        with self.assertRaises(RunError):
            worker._bundle_publication_guard(candidate)
        self.db.job(job, "applying")
        for changes in (
            dict(author="worker-1"),
            dict(proof="trivial"),
            dict(parts=[]),
            dict(modules=[]),
            dict(reuse=["Other"]),
            dict(base=""),
            dict(revision=1),
        ):
            with self.assertRaises(StaleCandidate):
                worker._bundle_publication_guard(dict(candidate, **changes))
        check = worker._bundle_publication_guard(candidate)
        check()
        self.db.job(job, "applying", result=dict(result, proof="trivial"))
        with self.assertRaises(StaleCandidate):
            check()
        self.db.job(job, "rejected")
        with self.assertRaises(RunError):
            check()

    def test_bundle_handoff_original_submit_still_rejects_wrong_author(self):
        from tenon_runtime.declarations import StaleCandidate

        worker, job = self._foreign_bundle_job()
        view = worker.call("proof.read")
        worker._submission = {k: view[k] for k in ("proof", "base", "revision", "modules", "reuse", "parts")}
        with patch.object(self.project, "submit") as submit, self.assertRaises(StaleCandidate):
            worker.call("proof.submit", revision=view["revision"], base=view["base"])
        submit.assert_not_called()
        self.assertNotEqual(worker._saved("lhs")["author"], job["agent"])

    def test_bundle_handoff_protocol_is_explicit_scoped_and_complete(self):
        from tenon_runtime.codex import _matches
        from tenon_runtime.protocol import bounded_result, proof_request
        from tenon_runtime.tools import TOOLS

        worker, job = self._foreign_bundle_job()
        draft, reply = worker._read_bundle()
        observed = bounded_result("proof.read", reply)
        names = {"proof.read", "proof.edit", "proof.submit", "lean.check"}
        read = dict(kind="proof.read", view="bundle")
        confirm = dict(
            kind="proof.edit",
            keep="bundle",
            receipt=reply["receipt"],
            revision=draft["revision"],
            base=draft["base"],
        )

        def allows(action, grants=names, result=observed, data=draft, native=True, premises=()):
            request = proof_request(
                dict(task=dict(id="lhs", premises=premises), target={}, draft=data),
                job,
                "",
                "",
                tools=[TOOLS[n].public() for n in grants],
                continuation=True,
                native=native,
                draft=data,
                result=result,
            )
            return _matches(action, request[1]["properties"]["proof"])

        self.assertTrue(allows(read, result=None))
        self.assertTrue(allows(confirm))
        self.assertFalse(allows(confirm, result=None))
        self.assertFalse(allows(confirm, result=dict(observed, truncated=True)))
        self.assertFalse(allows(dict(confirm, receipt="older")))
        self.assertFalse(allows(dict(confirm, proof="trivial")))
        for name in names:
            self.assertFalse(allows(confirm, grants=names - {name}))
        for field in (
            dict(stale=True),
            dict(task="rhs"),
            dict(author=job["agent"]),
            dict(deferred=True),
            dict(unavailable_reuse=["Missing"]),
            dict(parts=[]),
        ):
            self.assertFalse(allows(confirm, data=dict(draft, **field)))
        self.assertFalse(allows(confirm, native=False))
        self.assertFalse(allows(confirm, premises=["rhs"]))

    def test_bundle_handoff_stale_read_and_denied_permission_prevent_save(self):
        worker, job = self._foreign_bundle_job()
        original = worker._saved("lhs")
        args = self._confirm(worker)
        with (
            patch.object(worker.roles, "authorize", side_effect=RunError("denied")),
            patch.object(worker._lean, "check") as check,
        ):
            with self.assertRaises(RunError):
                worker._keep_bundle(args)
            check.assert_not_called()
        args = self._confirm(worker)
        path = self.ws / "lean-toolchain"
        path.write_bytes(path.read_bytes() + b"\n")
        with patch.object(worker._lean, "check") as check:
            with self.assertRaises(RunError):
                worker._keep_bundle(args)
            check.assert_not_called()
        self.assertEqual(worker._saved("lhs"), original)

    def test_atomic_dispatch_and_per_job_permissions(self):
        p = self.project
        for j in self.jobs:
            p.declare(j["goal"], claim(j["goal"]))
        contexts = {j["goal"]: p.context(j["goal"]) for j in self.jobs}
        with self.assertRaises(RunError):
            assignments([self.jobs[0], dict(self.jobs[1], goal="lhs")], contexts, ["worker-1", "worker-2"])
        with self.assertRaises(RunError):
            self.director._assign_batch([self.jobs[0], dict(self.jobs[1], agent="worker-9")])
        self.assertEqual(self.db.pending(), [])
        self.director._assign_batch(self.jobs)
        a, b = self.db.pending()
        self.assertEqual(a["batch"], b["batch"])
        self.assertTrue(a["batch"])
        with self.supervisor._session(b["agent"], b) as worker:
            worker.call("proof.edit", proof="sentinel", revision=0)
            with self.assertRaises(RunError):
                worker.call("proof.edit", task="lhs", proof="wrong", revision=0)
        with self.supervisor._session(a["agent"], a) as worker:
            self.assertEqual(worker.call("proof.read")["revision"], 0)

    def test_guarded_tools_share_one_plan_only_within_each_call(self):
        job, _ = self.dispatch()
        with self.supervisor._session(job["agent"], job) as worker:
            for name in ("task.context", "proof.read", "role.tools", "proof.read"):
                with self.subTest(tool=name), patch.object(Plan, "load", wraps=Plan.load) as loads:
                    worker.call(name)
                    self.assertEqual(loads.call_count, 1)

    @patch("tenon_runtime.lean.Server")
    def test_lookup_eviction_recorded_once_on_actual_reopen(self, factory):
        server = factory.return_value
        server.proc.poll.return_value = None
        server.version = 1
        server.check.return_value = []
        server.at.return_value = []
        job, _ = self.dispatch()
        with self.supervisor._session(job["agent"], job) as worker:
            worker._queue = ToolQueue(2)
            worker.call("proof.edit", proof="skip", check=True)
            worker.call("lean.types", names=["Nat"])
            worker.call("proof.edit", proof="exact True.intro", check=True)
            worker.call("lean.check")
            worker.call("lean.definition", name="Nat", library="project")
        edits = [
            e["data"]
            for e in self.db.events()
            if e["kind"] == "tool_call"
            and e["data"]["tool"] in ("proof.edit", "lean.check", "lean.types", "lean.definition")
        ]
        self.assertEqual(
            [e.get("cold_reason") for e in edits], ["first_open", "first_open", "released", None, "released"]
        )
        self.assertEqual(
            [e.get("release_reason") for e in edits], [None, None, "lookup_switch", None, "document_switch"]
        )
        self.assertTrue(all(e["lean_limit"] in (1, 2) for e in edits))

    def _later_peer(self):
        for key in ("lhs", "rhs"):
            self.project.declare(key, claim(key))
        (left,) = self.director._assign_batch(self.jobs[:1])
        module = helper("theorem")
        module["file"] = block_file("Main", module["decl"])
        target = self.project.extended("lhs", [module])
        self.assertTrue(target["packed"])
        self.db.job(
            left,
            "delivered",
            result=dict(
                proof="exact Main.shared",
                message="candidate",
                modules=[module],
                parts=[dict(decl=module["decl"], body="exact True.intro")],
                base=self.project.base("lhs", target),
            ),
        )
        self.director._assign_batch(self.jobs[1:])
        return self.db.pending()

    def test_packed_interface_reserves_both_paths_and_imports_until_publication(self):
        a, b = self._later_peer()
        p, cache = self.project, {}
        raw = a["result"]["modules"][0]
        with patch.object(p, "extended", wraps=p.extended) as extend:
            projected = proposal_interfaces(p, [a], cache)
            self.assertEqual(proposal_interfaces(p, [a], cache), projected)
            self.assertEqual(extend.call_count, 1)
            self.assertNotIn("modules", p.targets["lhs"])
            with self.assertRaises(ProofError):
                p.extended("rhs", [], [raw["decl"]])
            for delta, kind in (
                (dict(file=raw["file"].upper()), "file"),
                (dict(decl=raw["decl"]), "decl"),
                (dict(header="import " + module_name(raw["file"]) + "\n"), "import"),
            ):
                targets = dict(p.targets, rhs=dict(p.targets["rhs"], **delta))
                self.assertEqual(
                    next(dispatch_conflicts(targets, [], ["rhs"], [a], proposed=projected))[2], kind
                )
            a["result"]["modules"][0] = dict(helper(), header="import Main.rhs\n" + helper()["header"])
            projected = proposal_interfaces(p, [a], cache)
            self.assertEqual(
                next(dispatch_conflicts(p.targets, [], ["rhs"], [a], proposed=projected))[2:],
                ("import", "Main.rhs"),
            )
            proposal_interfaces(p, [b], cache)
            self.assertFalse(cache)

    def test_proposal_cohort_does_not_expand_when_later_prover_creates_helper(self):
        a, b = self._later_peer()
        self.deliver(b, helper("theorem"))
        jobs = self.db.pending()
        # Younger proposal has more peers, including an unfinished third task.
        jobs[1]["result"]["peers"] = 3
        jobs.append(dict(b, id=3, goal="later"))
        self.assertEqual(self.supervisor._candidate(jobs)["id"], a["id"])
        with (
            patch.object(self.supervisor, "_submit") as submit,
            patch.object(self.supervisor, "_arbitrate", return_value=False) as vote,
        ):
            self.assertTrue(self.supervisor._integrate_ready(jobs))
            self.assertEqual([j["id"] for j in vote.call_args.args[0]], [a["id"]])
            self.assertEqual(submit.call_args.args[0]["id"], a["id"])
        jobs[1]["result"] = dict(proof="plain")
        self.assertEqual(self.supervisor._candidate(jobs)["id"], a["id"])
        jobs[1]["state"] = "applying"
        self.assertEqual(self.supervisor._candidate(jobs)["id"], b["id"])

    def test_late_proof_admission_limits_and_wait_transitions(self):
        left, right = self._later_peer()
        runner = self.supervisor
        plan, report = self.project.frontier()
        jobs = [left, right]
        for i in (3, 4):
            key = "later" + str(i)
            self.project.targets[key] = claim(key)
            jobs.append(dict(right, id=i, goal=key))
            report["ready"].append(dict(id=key, action="prove"))
        lean = dict(active=1, limit=2, verifying=True, waiting=[])
        projected = proposal_interfaces(self.project, jobs)

        def admit(running=(), reserved=0, **changes):
            return runner._proof_admission(
                jobs, projected, plan, report["ready"], running, {}, dict(lean, **changes), reserved=reserved
            )

        self.assertEqual(admit()[1], {"rhs", "later3"})
        self.assertEqual(admit({"later4"})[1], {"rhs", "later4"})
        self.assertFalse(admit(reserved=runner.agents.limit)[1])
        self.assertFalse(admit(pressure=True)[1])
        self.assertFalse(admit(waiting=["old"])[1])
        self.assertFalse(admit(active=2)[1])
        self.assertFalse(admit(verifying=False)[1])
        with patch.object(runner.agents, "snapshot", return_value=dict(limit=2, running=1, waiting=1)):
            self.assertFalse(admit()[1])
        right["wait_for_job"] = None
        self.assertEqual(admit()[0][2][3], "legacy")
        right["wait_for_job"] = left["id"]
        waits, early = admit()
        self.assertEqual(early, {"later3", "later4"})
        self.assertEqual(waits[2][3], "decision")
        active = {}
        runner._dispatch_intervals(active, waits)
        runner._dispatch_intervals(active, waits)
        runner._dispatch_intervals(active, {})
        wait, release = [e["data"] for e in self.db.events() if e["kind"] == "dispatch_wait"]
        self.assertEqual((wait["job"], wait["owner"], wait["status"]), (2, "lhs", "waiting"))
        self.assertEqual(release["status"], "released")
        self.assertGreaterEqual(release["duration_ms"], 0)

    def test_manager_starts_when_pressure_lifts_before_provers_finish(self):
        runner = self.supervisor
        plan = json.loads(self.project.plan.read_text())
        plan["goals"]["problem"]["children"].append("third")
        plan["goals"]["third"] = dict(kind="leaf", statement="third")
        self.project.plan.write_text(json.dumps(plan))
        self.dispatch()
        started = threading.Event()
        lean = dict(runner.queue.lean_snapshot(), pressure=True, limit=1)

        def prove(job):
            lean.update(pressure=False, limit=2)
            self.assertTrue(started.wait(3), "Manager waited for a Prover to finish")
            self.db.job(job, "released")
            runner.failures[job["goal"]] = 2

        def plan_next(report, ready, *args):
            self.assertEqual([t["id"] for t in ready], ["third"])
            runner.failures["third"] = 2
            started.set()

        with (
            patch.object(runner.queue, "lean_snapshot", side_effect=lean.copy),
            patch.object(runner, "_prove_job", prove),
            patch.object(runner, "_direct", plan_next),
        ):
            runner._advance()
        self.assertTrue(started.is_set())

    def test_admission_rechecks_frozen_inputs_and_stale_reuse(self):
        a, b = self._later_peer()
        plan, _ = self.project.frontier()
        ready = [dict(id="rhs", action="compose", inputs=[self.project.targets["lhs"]])]
        self.project.targets["rhs"]["header"] = "import Main.lhs\n" + claim("rhs")["header"]

        def admit():
            projected = proposal_interfaces(self.project, [a, b])
            return self.supervisor._proof_admission(
                [a, b], projected, plan, ready, {}, {}, dict(active=0, limit=2, waiting=[], verifying=False)
            )

        self.assertEqual(admit()[0][2][3], "import")
        ready[0]["premises"] = ["lhs"]
        self.assertEqual(admit()[1], {"rhs"})
        with patch.object(self.project, "_definition_inputs", return_value={"unfinished": "Main.dep"}):
            self.assertEqual(admit()[0][2][3], "legacy")
        a["result"]["reuse"] = ["Main.disappeared"]
        self.assertEqual(admit()[0][2][3], "legacy")
        self.assertIsNone(conflicts(self.project, [a, dict(b, result=dict(proof="p"))]))

    def test_winner_releases_only_its_retry_after_commit(self):
        left, right = self.dispatch()
        self.deliver(left, helper())
        self.deliver(right, helper())
        runner = self.supervisor
        with patch.object(runner.agents, "turn", return_value=dict(keep="lhs", message="reuse")):
            self.assertTrue(runner._integrate_ready(self.db.pending()))
        winner, retry = self.db.pending()
        self.assertEqual(retry["wait_for_job"], winner["id"])
        # Even a later helper which captured this retry cannot wait on it
        # on behalf of the winner.
        later = dict(winner, id=4, goal="later", result=dict(winner["result"], peers=4))
        self.assertEqual(runner._candidate([later, retry])["id"], 4)
        committed = threading.Event()

        def submit(job, report):
            self.db.job(job, "accepted")
            runner.failures[job["goal"]] = 2
            committed.set()

        def retry_proof(job):
            self.assertTrue(committed.is_set())
            self.assertEqual(job["id"], retry["id"])
            self.deliver(job)

        with patch.object(runner, "_submit", submit), patch.object(runner, "_prove_job", retry_proof):
            runner._advance()
        phases = [
            (e["kind"], e["data"].get("status"))
            for e in self.db.events()
            if e["data"].get("job") == retry["id"]
        ]
        self.assertEqual(
            phases[:4],
            [
                ("assigned", None),
                ("dispatch_wait", "waiting"),
                ("dispatch_wait", "released"),
                ("task_preparing", None),
            ],
        )
        self.assertFalse(self.db.pending())

    @patch("tenon_runtime.proof._memory_pressure", return_value=(1, None))
    def test_real_helper_and_late_draft_overlap_but_publish_once_in_order(self, _pressure):
        self._later_peer()
        runner = self.supervisor
        started, delivered = threading.Event(), threading.Event()
        verify = ProofProject._verify

        def observe(copy, *args, **kwargs):
            if not (self.ws / "Main/lhs.lean").exists():
                started.set()
                self.assertTrue(delivered.wait(10), "unrelated same-workspace job was held back")
            return verify(copy, *args, **kwargs)

        def propose(job):
            self.assertEqual(job["goal"], "rhs")
            self.assertTrue(started.wait(10))
            self.assertFalse((self.ws / "Main/lhs.lean").exists())
            with runner._session(job["agent"], job) as worker:
                worker._queue = runner.queue
                with self.assertRaises(ProofError):
                    worker.call("leanblock.use", decl="Main.shared")
                worker.call("proof.edit", proof="exact True.intro", revision=0)
                self.assertTrue(worker.call("lean.check")["ok"])
            self.db.job(
                job,
                "delivered",
                result=dict(proof="exact True.intro", message="ok", parts=[], base=self.project.base("rhs")),
            )
            delivered.set()

        with patch.object(ProofProject, "_verify", observe), patch.object(runner, "_propose", propose):
            runner._advance()
        accepted = [e["data"]["goal"] for e in self.db.events() if e["kind"] == "accepted"]
        self.assertEqual(accepted, ["lhs", "rhs"])
        self.assertFalse(self.db.pending())
        self.assertIn("Main.shared", self.project.checked_modules("main"))

    def test_old_import_no_longer_on_frontier_does_not_block_a_third_job(self):
        p = self.project
        plan = json.loads(p.plan.read_text())
        plan["goals"]["problem"]["children"].append("third")
        plan["goals"]["third"] = dict(kind="leaf", statement="third")
        p.plan.write_text(json.dumps(plan))
        p.declare("third", claim("third"))
        self.dispatch()
        # Simulate a delivered conditional pair whose premise authorization
        # is no longer listed. A new grant cannot revalidate that old pair.
        p.targets["rhs"]["header"] = "import Main.lhs\n" + p.targets["rhs"]["header"]
        self.assertFalse(independent([p.targets["lhs"], p.targets["rhs"]]))
        self.director._assign_batch(
            [dict(goal="third", agent="prover:third", workspace="main", instruction="unrelated")]
        )
        self.assertEqual([j["goal"] for j in self.db.pending()], ["lhs", "rhs", "third"])
        self.assertFalse(independent(list(p.targets.values())))

    def test_dispatch_conflicts_check_both_import_directions_names_and_files(self):
        a, b = claim("lhs"), claim("rhs")
        b["header"] = "import Main.lhs\n" + b["header"]
        targets = dict(lhs=a, rhs=b)
        allowed = [dict(id="rhs", premises=["lhs"], inputs=[a])]
        for old, new in (("lhs", "rhs"), ("rhs", "lhs")):
            pending = [dict(goal=old)]
            self.assertEqual(
                list(dispatch_conflicts(targets, [], [new], pending)), [(new, old, "import", "Main.lhs")]
            )
            self.assertFalse(list(dispatch_conflicts(targets, allowed, [new], pending)))
        for kind, value in (("decl", a["decl"]), ("file", a["file"].lower())):
            targets["rhs"] = dict(b, **{kind: value})
            self.assertEqual(
                list(dispatch_conflicts(targets, allowed, ["lhs", "rhs"], [])), [("rhs", "lhs", kind, value)]
            )
            self.assertFalse(independent(list(targets.values())))

    def test_only_conflicting_job_waits_and_returns_without_manager_or_doctor(self):
        for goal in ("lhs", "rhs"):
            self.project.declare(goal, claim(goal))
        self.director._assign_batch(self.jobs[:1])
        target = self.project.targets["rhs"]
        target["header"] = "import Main.lhs\n" + target["header"]
        with self.assertRaisesRegex(DispatchWait, "rhs.*lhs.*Main.lhs"):
            self.director._assign_batch(self.jobs[1:])
        sup = self.supervisor
        sup.branch_context = True
        sup.fixed = {"lhs", "rhs"}
        submitted = []

        def submit(job, report):
            submitted.append(job["goal"])
            self.db.job(job, "accepted")
            sup.failures[job["goal"]] = 2  # Simulate removal from the frontier.

        with (
            patch.object(sup, "_prove_job", self.deliver),
            patch.object(sup, "_submit", submit),
            patch.object(sup, "_direct", side_effect=AssertionError("unexpected Manager")),
            patch.object(sup, "_diagnose", side_effect=AssertionError("unexpected Doctor")),
        ):
            sup._advance()
        self.assertEqual(submitted, ["lhs", "rhs"])
        (entry,) = [e["data"] for e in self.db.events() if e["kind"] == "dispatch_wait"]
        self.assertEqual(
            (entry["goal"], entry["owner"], entry["conflict"], entry["resource"]),
            ("rhs", "lhs", "import", "Main.lhs"),
        )

    def test_racing_assignment_does_not_consume_a_planning_retry(self):
        for goal in ("lhs", "rhs"):
            self.project.declare(goal, claim(goal))
        target = self.project.targets["rhs"]
        target["header"] = "import Main.lhs\n" + target["header"]
        sup = self.supervisor
        report = sup._next()
        ready = [task for task in report["ready"] if task["id"] == "rhs"]

        def turn(*args, **kwargs):
            with sup.queue.commit():
                self.director._assign_batch(self.jobs[:1])
            return dict(message="use rhs", action=dict(kind="dispatch", jobs=self.jobs[1:]))

        with (
            patch.object(sup.agents, "turn", side_effect=turn) as turns,
            patch.object(sup, "_diagnose", side_effect=AssertionError("unexpected Doctor")),
        ):
            sup._direct(report, ready, "rhs")
        self.assertEqual(turns.call_count, 1)
        self.assertEqual([j["goal"] for j in self.db.pending()], ["lhs"])
        self.assertFalse(any(e["kind"] == "invalid_action" for e in self.db.events()))

    def test_pre_batch_journal_keeps_old_jobs_on_resume(self):
        with self.db.connect(write=True) as connection:
            connection.execute("DROP TABLE jobs")
            connection.execute("""CREATE TABLE jobs (id INTEGER PRIMARY KEY, agent TEXT, goal TEXT,
                                workspace TEXT, instruction TEXT, state TEXT, result TEXT,
                                detail TEXT, updated TEXT)""")
            connection.execute("""INSERT INTO jobs VALUES
                                (12,'worker-1','lhs','main','old','assigned',NULL,NULL,'then')""")
        resumed = Journal.select(self.db.path.parent.parent, self.db.id)
        (job,) = resumed.pending()
        self.assertIsNone(job.get("batch"))
        resumed.job(job, "rejected", "previous attempt")
        resumed.assign(self.jobs)
        a, b = resumed.pending()
        self.assertEqual((a["batch"], b["batch"]), (13, 13))
        self.assertEqual(
            resumed.rows("SELECT state,batch FROM jobs WHERE id=12"), [dict(state="rejected", batch=None)]
        )

    def test_dispatch_larger_than_capacity_survives_reopen(self):
        db = Journal.new(self.db.path.parent.parent)
        template = db.path / "input"
        prepare("queue", template)
        project = ProofProject.prepare(template, db.project)
        db.init(project, template, self.db.info()["config"])
        tasks = {k: dict(target=v) for k, v in project.targets.items()}
        dispatcher = Supervisor(db)
        dispatcher.project = project
        action = dict(kind="dispatch", jobs=[dict(goal=k, instruction="try") for k in tasks])
        with dispatcher._session("director") as director:
            dispatcher._act(action, "dispatch", tasks, director)
            with self.assertRaises(RunError):
                dispatcher._act(action, "duplicate", tasks, director)
        jobs = Journal(db.path).pending()
        self.assertEqual(len(jobs), 6)
        self.assertEqual({j["agent"] for j in jobs}, {"prover:" + k for k in tasks})
        self.assertEqual(len({j["batch"] for j in jobs}), 1)
        self.assertFalse(db.agents())

    def test_branch_scope_allows_reuse_but_only_own_mutations(self):
        p = self.project
        with self.supervisor._session("director:lhs") as planner:
            planner.call("plan.show", task="rhs")
            with self.assertRaises(RunError):
                planner.call("task.block", task="rhs", reason="out of scope")
            with self.assertRaises(RunError):
                planner.call("proof.declare", task="rhs", **claim("rhs"))
            planner.call("proof.declare", task="lhs", **claim("lhs"))
            planner._assign_batch([self.jobs[0]])
            p.declare("rhs", claim("rhs"))
            with self.assertRaises(RunError):
                planner._assign_batch([self.jobs[1]])
        with self.supervisor._session("director:rhs") as planner:
            planner._assign_batch([self.jobs[1]])
        self.assertEqual([j["goal"] for j in self.db.pending()], ["lhs", "rhs"])

    def test_two_dispatches_share_one_verdict_and_commit_before_retry(self):
        for job in self.jobs:
            self.project.declare(job["goal"], claim(job["goal"]))
            self.director._assign_batch([job])
        a, b = self.db.pending()
        self.deliver(a, helper())
        self.assertFalse(self.supervisor._integrate_ready(self.db.pending()))
        self.deliver(b, helper())
        with patch.object(self.supervisor.agents, "turn", return_value=dict(keep="lhs", message="reuse")):
            self.assertTrue(self.supervisor._integrate_ready(self.db.pending()))
        with patch.object(self.supervisor, "_submit") as submit:
            self.assertTrue(self.supervisor._integrate_ready(self.db.pending()))
            self.assertEqual(submit.call_args.args[0]["goal"], "lhs")
        attempts = [
            e["data"] for e in self.db.events() if e["kind"] == "assigned" and e["data"]["goal"] == "rhs"
        ]
        self.assertEqual([a["task_id"] for a in attempts], ["prove:rhs", "prove:rhs"])
        self.assertTrue(attempts[-1]["parent_task_id"].startswith("conflict:"))

    def test_delivery_order_is_not_dispatch_order(self):
        self.dispatch()
        committed = threading.Event()
        seen = []

        def propose(job):
            if job["goal"] == "lhs":
                self.assertTrue(committed.wait(8), "independent candidate waited for a slow peer")
            self.deliver(job)

        def submit(job, report):
            seen.append(job["goal"])
            self.db.job(job, "accepted")
            self.supervisor.failures[job["goal"]] = 2  # Simulated commit removes the goal from the frontier.
            committed.set()

        with (
            patch.object(self.supervisor, "_propose", propose),
            patch.object(self.supervisor, "_submit", submit),
        ):
            self.supervisor._advance()
        self.assertEqual(seen, ["rhs", "lhs"])

    def test_commit_does_not_overlap_an_active_tool(self):
        queue = self.supervisor.queue
        arrived, release, writing = threading.Event(), threading.Event(), threading.Event()

        def read():
            with queue.read():
                arrived.set()
                self.assertTrue(release.wait(3))

        def write():
            with queue.commit():
                writing.set()

        with ThreadPoolExecutor(max_workers=2) as pool:
            first = pool.submit(read)
            self.assertTrue(arrived.wait(3))
            second = pool.submit(write)
            self.assertFalse(writing.wait(0.05))
            release.set()
            first.result()
            second.result()
        self.assertTrue(writing.is_set())

    def _ready_candidate(self):
        left, right = self.dispatch()
        self.db.job(right, "released")
        self.db.job(
            left,
            "delivered",
            result=dict(proof="exact True.intro", parts=[], message="ok", base=self.project.base("lhs")),
        )
        return self.db.pending()[0]

    def test_advance_runs_other_branch_during_private_verify_and_merges_only_binding(self):
        self._ready_candidate()
        runner, project = self.supervisor, self.project
        started, changed = threading.Event(), threading.Event()
        verify = ProofProject._verify

        def slow(copy, *args, **kwargs):
            self.assertNotEqual(copy.root, project.root)
            self.assertTrue(runner.queue.lean_snapshot()["verifying"])
            self.assertTrue((copy.root / "main/Main/lhs.lean").exists())
            started.set()
            self.assertTrue(changed.wait(10), "workspace still locked during Lean verification")
            return verify(copy, *args, **kwargs)

        def plan(report, ready, *args):
            self.assertEqual([t["id"] for t in ready], ["rhs"])
            self.assertTrue(started.wait(10))
            with runner.queue.commit():
                self.assertFalse((self.ws / "Main/lhs.lean").exists())
                project.block("rhs", "independent")
            changed.set()

        with patch.object(ProofProject, "_verify", slow), patch.object(runner, "_direct", plan):
            runner._advance()
        goals = project.show()["goals"]
        self.assertEqual(goals["rhs"]["blocked"], "independent")
        self.assertEqual(goals["lhs"]["state"], "done")
        self.assertTrue((self.ws / ".lake/build/lib/lean/Main/lhs.olean").is_file())
        (integrated,) = [e["data"] for e in self.db.events() if e["kind"] == "integrated"]
        (tool,) = [
            e["data"]
            for e in self.db.events()
            if e["kind"] == "tool_call" and e["data"]["call_id"] == integrated["call_id"]
        ]
        self.assertGreater(tool["lean_hold_ms"], 0)
        self.assertIn("lean_queue_ms", tool)
        self.assertNotIn("lean_hold_ms", integrated)
        self.assertIn("publish_ms", integrated)
        log = (self.ws / ".tenon/operations.jsonl").read_text().splitlines()
        self.assertTrue(all(json.loads(row)["call_id"] == integrated["call_id"] for row in log))
        self.assertFalse(self.db.pending())

    def test_private_verification_cannot_publish_after_environment_change(self):
        job = self._ready_candidate()
        verify = ProofProject._verify

        def drift(copy, *args, **kwargs):
            self.assertTrue(self.supervisor.queue.lean_snapshot()["verifying"])
            result = verify(copy, *args, **kwargs)
            with self.supervisor.queue.commit(), (self.ws / "lakefile.toml").open("a") as stream:
                stream.write("\n# concurrent change\n")
            return result

        with patch.object(ProofProject, "_verify", drift):
            self.supervisor._integrate_ready([job])
        (tool,) = [
            e["data"]
            for e in self.db.events()
            if e["kind"] == "tool_call" and e["data"]["tool"] == "proof.submit"
        ]
        self.assertEqual(tool["outcome"], "failed")
        self.assertGreater(tool["lean_hold_ms"], 0)
        self.assertIn("lean_queue_ms", tool)
        (retry,) = self.db.pending()
        self.assertEqual((retry["agent"], retry["state"]), (job["agent"], "assigned"))
        self.assertNotEqual(retry["id"], job["id"])
        self.assertFalse(self.supervisor.failures)
        self.assertFalse((self.ws / "Main/lhs.lean").exists())
        self.assertFalse((self.ws / ".tenon").exists())
        self.assertFalse(any(self.db.path.glob(".verify-*")))

    def test_publish_failure_rolls_back_source_artifacts_evidence_and_plan(self):
        job = self._ready_candidate()
        before = self.project.plan.read_bytes()
        with patch.object(self.project, "_check_modules", side_effect=ProofError("rollback")):
            self.supervisor._integrate_ready([job])
        self.assertEqual(before, self.project.plan.read_bytes())
        self.assertFalse((self.ws / "Main/lhs.lean").exists())
        self.assertFalse((self.ws / ".lake/build/lib/lean/Main/lhs.olean").exists())
        self.assertFalse((self.ws / ".tenon").exists())
        self.assertFalse(any(e["kind"] == "integrated" for e in self.db.events()))
        self.assertTrue(any(e["kind"] == "rejected" for e in self.db.events()))

    def test_editor_rechecks_version_after_releasing_read_guard(self):
        left, _ = self.dispatch()
        runner = self.supervisor

        def check(*args, **kwargs):
            self.assertEqual(runner.queue.active, 0)
            with runner.queue.commit(), (self.ws / "lakefile.toml").open("a") as stream:
                stream.write("\n# newer\n")
            return dict(ok=True, diagnostics=[])

        with runner._session(left["agent"], left) as worker:
            worker._queue = runner.queue
            with patch.object(worker._lean, "check", check), self.assertRaisesRegex(RunError, "依赖发生变化"):
                worker.call("proof.edit", proof="draft", check=True)
            self.assertTrue(worker.call("proof.read")["stale"])
            self.assertIsNone(worker.call("lean.diagnostics")["result"])
        self.assertEqual(runner.queue.active, 0)

    def test_only_imports_and_actual_inputs_change_revision(self):
        _, b = self.dispatch()
        p = self.project
        p.targets["rhs"]["header"] = "import Main.Lib\n" + p.targets["rhs"]["header"]
        p._save()
        (self.ws / "Main").mkdir(exist_ok=True)
        (self.ws / "Main/Lib.lean").write_text("module\npublic import Main.Base\n")
        dep = self.ws / "Main/Base.lean"
        dep.write_text("import Init\n")
        original = p.base("rhs")
        (self.ws / "Main/Other.lean").write_text("unrelated")
        self.assertEqual(p.base("rhs"), original)
        self.deliver(b)
        b = self.db.pending()[1]
        dep.write_text("import Init\n-- revision two")
        self.assertNotEqual(p.base("rhs"), original)
        self.supervisor._submit(b, {"ready": [{"id": "rhs", "action": "prove"}]})
        retry = self.db.pending()[1]
        self.assertEqual(retry["agent"], b["agent"])
        self.assertNotEqual(retry["id"], b["id"])
        self.assertFalse(self.supervisor.failures)
        dep.write_text("import Init\n")
        (self.ws / "lean-toolchain").write_text("different version")
        self.assertNotEqual(p.base("rhs"), original)

    def test_early_reservations_and_atomic_release_on_rejection(self):
        jobs = self.dispatch()
        for job, kind in zip(jobs, ("definition.create", "claim.create")):
            with self.supervisor._session(job["agent"], job) as worker:
                self.assertIn(kind, {t["name"] for t in worker.tools()})
                draft = worker.call(kind, decl="Main.shared", signature=": True", body="placeholder")
                self.assertTrue(draft["modules"][0]["file"].startswith("Main/Block"))
                self.assertEqual("notice" in draft, job == jobs[1])
                self.assertFalse((self.ws / draft["modules"][0]["file"]).exists())
                self.deliver(job, draft["modules"][0])
        with patch.object(self.supervisor.agents, "turn", return_value=dict(keep="", message="rename")):
            self.assertTrue(self.supervisor._arbitrate(self.db.pending()))
        for retry in self.db.pending():
            with self.supervisor._session(retry["agent"], retry) as worker:
                result = worker.call("proof.read")
                self.assertEqual(result["revision"], 2)
                self.assertFalse(result["parts"])
                self.assertFalse(result.get("modules"))
                with self.assertRaises(RunError):
                    worker.call("claim.create", revision=1, decl="Main.bad", signature=": True", body="x")
        self.assertEqual(
            len(self.db.rows("SELECT id FROM jobs WHERE state='superseded' AND result IS NOT NULL")), 2
        )

    def test_imports_ignore_comments_strings_and_handle_public_imports(self):
        header = (
            "module\n/-\n import Main.Ignored\n-/\npublic import Main.One /- text -/\n"
            "meta import all Main.Meta\nimport\n «Main».Two\n-- import Main.Comment\n"
        )
        self.assertEqual(module_imports(header), {"Main.One", "Main.Meta", "Main.Two"})

    def test_reset_and_declared_dependency_imports_in_new_lean_blocks(self):
        a, b = self.dispatch()
        with self.supervisor._session(a["agent"], a) as s:
            s.call("definition.create", decl="Main.temp", signature=": Nat", body="0")
            cleared = s.call("leanblock.reset")
            self.assertFalse(cleared["parts"] or cleared["modules"])
            self.assertNotIn("Main.temp", cleared["text"])
            s.call("claim.create", decl="Main.unit", signature=": True", body="exact True.intro")
            d = s.call("proof.edit", proof="exact Main.unit")
            self.assertTrue(s.call("lean.check")["ok"])
        self.db.job(a, "delivered", result=dict(d, message="test"))
        self.supervisor._submit(self.db.pending()[0], self.project.next())
        self.assertEqual(
            self.db.rows("SELECT state,detail FROM jobs WHERE id=?", (a["id"],)),
            [dict(state="accepted", detail="test")],
        )
        with self.supervisor._session(b["agent"], b) as s:
            s.call("claim.create", decl="Main.unit2", signature=": True", body="exact Main.unit")
            s.call("leanblock.use", decl="Main.unit")
            d = s.call("proof.edit", proof="exact Main.unit2")
            self.assertTrue(s.call("lean.check")["ok"])
        self.db.job(b, "delivered", result=dict(d, message="test"))
        self.supervisor._submit(self.db.pending()[0], self.project.next())
        self.assertEqual(
            self.db.rows("SELECT state,detail FROM jobs WHERE id=?", (b["id"],)),
            [dict(state="accepted", detail="test")],
        )
        self.assertEqual(self.project.check()["state"], "done")
        self.assertEqual(len(list(self.ws.glob("Main/*.lean"))), 2)
        checked = self.project.checked_modules("main")
        self.assertEqual(checked["Main.unit"]["file"], "Main/lhs.lean")
        self.assertEqual(checked["Main.unit2"]["file"], "Main/rhs.lean")
        self.assertIn("import Main.lhs", (self.ws / "Main/rhs.lean").read_text())
        reopened = ProofProject.open(self.project.root)
        self.assertEqual(reopened.accept()["state"], "done")
        source = self.ws / "Main/lhs.lean"
        source.write_text(source.read_text().replace("Main.unit : True", "Main.unit : id True"))
        with self.assertRaisesRegex(ProofError, "missing or changed target"):
            reopened.accept()

    def test_keep_second_never_commits_first_and_retries_original_prover(self):
        a, b = self.dispatch()
        self.deliver(a, helper())
        self.deliver(b, helper(file="DifferentPath"))
        self.assertFalse((self.ws / "Main/Shared.lean").exists())
        with patch.object(
            self.supervisor.agents, "turn", return_value=dict(keep="rhs", message="use rhs")
        ) as judge:
            self.assertTrue(self.supervisor._arbitrate(self.db.pending()))
            self.assertEqual(judge.call_args.args[:2], ("director", "conflict"))
        resumed = Journal.select(self.db.path.parent.parent, self.db.id)
        winner, retry = resumed.pending()
        self.assertEqual((winner["id"], winner["state"]), (b["id"], "delivered"))
        self.assertEqual((retry["agent"], retry["state"]), (a["agent"], "assigned"))
        self.assertFalse(self.supervisor._arbitrate([winner]))
        with patch.object(
            self.supervisor.agents, "turn", return_value=dict(proof="retry", message="ok")
        ) as turn:
            self.supervisor._propose(retry)
            self.assertIn("use rhs", turn.call_args.args[2][0])
        self.assertFalse(self.supervisor.failures)

    def test_reuse_requires_an_integrated_helper(self):
        _, job = self.dispatch()
        p = self.project
        p.targets["lhs"] = extend_target(p.targets["lhs"], [helper()], [])
        p._save()
        with self.supervisor._session(job["agent"], job) as worker:
            with self.assertRaisesRegex(ProofError, "只能复用"):
                worker.call("leanblock.use", decl="Main.shared")
            store = Store(self.ws)
            target = p.targets["lhs"]
            (support,) = module_nodes("lhs", target)
            nodes = [
                Node(
                    "lhs",
                    "theorem",
                    "Left",
                    None,
                    [],
                    "lhs",
                    "Main/lhs.lean",
                    "Main.lhs",
                    status="fully_verified",
                ),
                Node(**support, status="fully_verified"),
            ]
            (self.ws / "Main").mkdir(exist_ok=True)
            (self.ws / target["file"]).write_text(
                target["header"] + "\n  exact (fun _ : Nat => True.intro) Main.shared\n"
            )
            (self.ws / helper()["file"]).write_text(helper()["header"] + " 0\n")
            store.init(Workspace("main", "Main", ".", "lhs"), nodes)
            plan = p.load_plan().change("lhs", "bind", "main#lhs")
            plan.save()
            for node in nodes:
                with self.assertRaisesRegex(ProofError, "只能复用"):
                    worker.call("leanblock.use", decl="Main.shared")
                store.append(
                    "verifications",
                    VerificationRecord(
                        node.id,
                        "lean_kernel",
                        revision(store),
                        "body",
                        True,
                        False,
                        [],
                        f"'{node.lean_decl_name}' checked",
                        direct_refs=[support["id"]] if node.id == "lhs" else [],
                    ),
                )
            draft = worker.call("leanblock.use", decl="Main.shared")
            self.assertEqual(draft["reuse"], ["Main.shared"])
            self.assertIn("import Main.Shared\n", draft["text"])

    def test_reject_all_repeat_then_unique_and_invalid_vote(self):
        self.dispatch()
        for i in range(2):
            a, b = self.db.pending()
            self.deliver(a, helper("lemma"))
            self.deliver(b, helper("theorem", file="Other"))
            group = self.db.pending()
            with patch.object(self.supervisor.agents, "turn", return_value=dict(keep="bogus", message="x")):
                with self.assertRaises(RunError):
                    self.supervisor._arbitrate(group)
            self.assertEqual(self.db.pending(), group)
            with patch.object(self.supervisor.agents, "turn", return_value=dict(keep="", message="rename")):
                self.assertTrue(self.supervisor._arbitrate(group))
            self.assertTrue(all(j["state"] == "assigned" for j in self.db.pending()))
        a, b = self.db.pending()
        self.deliver(a, helper())
        self.deliver(b, helper("lemma", name="other", file="Other"))
        self.assertFalse(self.supervisor._arbitrate(self.db.pending()))
        self.assertFalse(self.db.rows("SELECT * FROM events WHERE kind='integration_started'"))

    def test_handoff_with_unpublished_helpers_does_not_claim_namespace(self):
        a, b = self.dispatch()
        self.deliver(a, helper())
        self.assertIsNone(self.supervisor._candidate(self.db.pending()))
        # A retained draft is still available for diagnosis and replanning.
        result = dict(self.db.pending()[0]["result"], proof=" ", outcome="handoff")
        old = dict(result)
        result.pop("peers")
        self.db.job(a, "delivered", result=result)
        pending = self.db.pending()
        self.assertEqual(self.supervisor._candidate(pending)["id"], a["id"])
        self.assertEqual(pending[0]["result"], result)
        # Include persisted jobs from an earlier runtime with a peers boundary.
        pending[0]["result"] = old
        self.assertEqual(self.supervisor._candidate(pending)["id"], a["id"])
        self.deliver(b, helper())
        self.assertIsNone(conflicts(self.project, self.db.pending()))
        self.deliver(a, helper())
        self.assertEqual(len(conflicts(self.project, self.db.pending())[1]), 2)

    def test_path_alias_and_frozen_declarations(self):
        a, b = self.dispatch()
        self.deliver(a, helper())
        self.deliver(b, helper(name="other", file="SHARED"))
        name, _, reserved = conflicts(self.project, self.db.pending())
        self.assertEqual(name[0], "file")
        self.assertFalse(reserved)
        self.deliver(a, helper(name="lhs"))
        self.assertTrue(conflicts(self.project, self.db.pending())[2])
        with patch.object(self.supervisor.agents, "turn", return_value=dict(keep="lhs", message="bad")):
            with self.assertRaises(RunError):
                self.supervisor._arbitrate(self.db.pending())

    def test_conflicting_dynamic_primary_claim_keeps_both_goals(self):
        self.project.declare("lhs", claim("lhs"))
        with patch.object(
            self.supervisor.agents, "turn", return_value=dict(keep="rhs", message="rename lhs")
        ):
            self.assertTrue(self.supervisor._declaration_conflict("rhs", claim("lhs")))
        self.project.declare("rhs", claim("lhs"))
        self.assertEqual(set(self.project.targets), {"rhs"})
        self.assertEqual({t["id"] for t in self.project.next()["ready"]}, {"lhs", "rhs"})

    def test_extension_is_atomic_and_does_not_change_statement(self):
        job = self.dispatch()[0]
        p = self.project
        original = p.targets["lhs"]
        extended = extend_target(original, [helper()], [])
        self.assertTrue(extended["header"].endswith(original["header"]))
        self.assertEqual(original["check"], extended["check"])
        self.deliver(job, helper())
        action = self.db.pending()[0]
        meta = (p.root / ".proof-project.json").read_bytes()
        with patch.object(p, "_run", side_effect=ProofError("simulated")):
            with patch.object(p, "_new_claim"), self.assertRaisesRegex(ProofError, "simulated"):
                p.submit(
                    "lhs", "sentinel", parts=action["result"]["parts"], modules=action["result"]["modules"]
                )
        self.assertEqual((p.root / ".proof-project.json").read_bytes(), meta)
        self.assertEqual(p.targets["lhs"], original)
        self.assertFalse((self.ws / helper()["file"]).exists())
