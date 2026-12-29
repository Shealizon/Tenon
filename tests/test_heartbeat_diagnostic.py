"""Offline diagnostics cannot change the standard Lean verdict or proof inputs."""

from pathlib import Path
from time import monotonic
import json
import subprocess
import os
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

from tenon_runtime import heartbeat as hb, model_view
from tenon_runtime.codex import _matches
from tenon_runtime.protocol import bounded_result, proof_request
from tenon_runtime.tools import TOOLS
from tenon_runtime.lean import LeanInputsChanged
from tenon_runtime.session import DraftChanged
from tenon_runtime.state import RunError
from tests import test_runtime_parallel as parallel


TIMEOUT = "(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"


def error(msg, line=3):
    return dict(severity="error", line=line, column=1, message=msg)


def message(msg, line=3, **fields):
    row = dict(fileName="<stdin>", severity="error", pos=dict(line=line, column=2), data=msg)
    return json.dumps(dict(row, **fields))


class HeartbeatTests(unittest.TestCase):
    def setUp(self):
        pressure = patch.object(hb, "memory_pressure", return_value=(1, None))
        pressure.start()
        self.addCleanup(pressure.stop)
        self.text = "import Init\ntheorem demo : True := by\n  exact True.intro\n"

    def test_only_fully_masked_default_timeout(self):
        self.assertTrue(hb.masked(dict(ok=False, diagnostics=[error(TIMEOUT), error(TIMEOUT, 1)])))
        for entries in (
            [],
            [error(TIMEOUT.replace("200000", "1000000"))],
            [error("timed out")],
            [error(TIMEOUT), error("type mismatch")],
            [dict(error(TIMEOUT), severity="warning")],
        ):
            self.assertFalse(hb.masked(dict(ok=False, diagnostics=entries)))
        self.assertFalse(hb.masked(dict(ok=True, diagnostics=[error(TIMEOUT)])))
        self.assertFalse(hb.masked(dict(ok=False, error="cancelled", diagnostics=[error(TIMEOUT)])))

    def diagnose(self):
        return hb.diagnose(Path("."), self.text, monotonic() + 15, lambda: False)

    def test_nine_unmasked_and_residual_timeout(self):
        raw = "\n".join(
            [message(str(k)) for k in range(9)] + [message(TIMEOUT.replace("200000", "1000000"), 2)]
        )
        with patch.object(hb, "_run", return_value=(1, raw)) as run:
            r = self.diagnose()
        self.assertEqual(run.call_count, 1)
        self.assertEqual(r["status"], "errors")
        self.assertNotIn("ok", r)
        self.assertEqual(len(r["diagnostics"]), 10)
        self.assertEqual((r["other_errors"], r["timeouts"]), (9, 1))
        self.assertEqual(r["diagnostics"][0]["column"], 3)
        self.assertIn("1000000", r["diagnostics"][-1]["message"])

    def test_time_cap_and_original_remaining_budget(self):
        for seconds, remaining, status in [
            (169.818, 200, "errors"), (169.818, 169, "deadline"),
            (280, 600, "errors"), (300, 600, "deadline"),
        ]:
            with self.subTest(seconds=seconds, remaining=remaining):
                with patch.object(hb, "monotonic", return_value=10) as clock:
                    def delayed(root, text, poll):
                        clock.return_value += seconds
                        poll()
                        return 1, message("hidden")

                    with patch.object(hb, "_run", side_effect=delayed):
                        out = hb.diagnose(Path("."), self.text, 10 + remaining, lambda: False)
                    self.assertEqual(out["status"], status)
                    self.assertEqual(out["duration_ms"], round(1000 * seconds))

    def test_never_use_truncated_wrong_file_or_process_failure(self):
        for code, raw in [
            (1, "not json"),
            (1, message("missing import", 1)),
            (1, "{}"),
            (1, message("err", -1)),
            (1, message("err", fileName="Other.lean")),
            (137, message("err")),
            (1, ""),
            (0, message("err")),
        ]:
            with patch.object(hb, "_run", return_value=(code, raw)):
                r = self.diagnose()
            self.assertEqual(r["status"], "unavailable")
            self.assertNotIn("diagnostics", r)

    @patch.object(hb, "_run")
    def test_no_start_when_interrupted_over_budget_or_untrusted(self, run):
        for code in ["set_option maxHeartbeats 0", "#eval 7", "run_tac do pure ()", "sorry"]:
            out = hb.diagnose(Path("."), self.text + code, monotonic() + 1, lambda: False)
            self.assertEqual(out["status"], "unavailable")
        with patch.object(hb, "memory_pressure", return_value=(4, None)):
            self.assertEqual(self.diagnose()["status"], "resource")
        self.assertEqual(
            hb.diagnose(Path("."), self.text, monotonic() - 1, lambda: False)["status"], "deadline"
        )
        self.assertEqual(
            hb.diagnose(Path("."), self.text, monotonic() + 5, lambda: True)["status"], "interrupted"
        )
        run.assert_not_called()

    @patch.object(hb, "_command", side_effect=OSError("private-path"))
    def test_sandbox_unavailable_never_falls_back(self, cmd):
        with patch.object(hb.subprocess, "Popen") as run:
            report = self.diagnose()
            self.assertEqual(report["status"], "unavailable")
            self.assertNotIn("private-path", str(report))
            run.assert_not_called()

    def test_cancellation_during_command_discards_reply(self):
        cancel = threading.Event()

        def fake(root, text, poll):
            cancel.set()
            return 1, message("discard")

        with patch.object(hb, "_run", side_effect=fake):
            r = hb.diagnose(Path("."), self.text, monotonic() + 2, cancel.is_set)
        self.assertEqual(r["status"], "interrupted")
        self.assertNotIn("diagnostics", r)

    @unittest.skipUnless(sys.platform == "darwin", "macOS sandbox")
    def test_interrupt_and_output_bounds_reap_real_child(self):
        with tempfile.TemporaryDirectory() as stage:
            for body, reason in [
                ("import time; time.sleep(10)", "deadline"),
                ("print('x'*2500000)", "output_limit"),
            ]:
                started = []

                def spawn(*args, **kwargs):
                    p = subprocess.Popen(*args, **kwargs)
                    started.append(p)
                    return p

                cmd = ([sys.executable, "-IB", "-c", body], {})
                with patch.object(hb, "_command", return_value=cmd), patch.object(hb, "subprocess") as sub:
                    sub.Popen.side_effect = spawn
                    sub.PIPE = subprocess.PIPE
                    sub.TimeoutExpired = subprocess.TimeoutExpired
                    sub.SubprocessError = subprocess.SubprocessError
                    t = 0.45 if reason == "deadline" else 5
                    r = hb.diagnose(Path(stage), self.text, monotonic() + t, lambda: False)
                self.assertEqual(r["status"], reason)
                self.assertIsNotNone(started[0].poll())


class SessionTests(unittest.TestCase):
    def setUp(self):
        f = parallel.ParallelTests("test_lookup_eviction_recorded_once_on_actual_reopen")
        f.setUp()
        self.addCleanup(f.doCleanups)
        job, _ = f.dispatch()
        self.f, self.job = f, job
        self.worker = f.supervisor._session(job["agent"], job)
        self.addCleanup(self.worker.close)
        self.mock = patch.object(self.worker._lean, "check", side_effect=self.default)
        self.mock.start()
        self.addCleanup(self.mock.stop)
        self.default_result = [error(TIMEOUT), error(TIMEOUT, 2)]
        self.cancel = patch.object(f.db, "requested", return_value="run")
        self.cancel.start()
        self.addCleanup(self.cancel.stop)
        pressure = patch.object(hb, "memory_pressure", return_value=(1, None))
        pressure.start()
        self.addCleanup(pressure.stop)

    def default(self, *args, **kwargs):
        return dict(ok=False, diagnostics=list(self.default_result))

    def save(self):
        return self.worker.call("proof.edit", proof="exact True.intro", check=True)

    @patch.object(hb, "_run", return_value=(1, message("detail")))
    def test_only_exact_saved_check_and_no_ordinary_cold_edit(self, run):
        d = self.save()
        self.assertEqual(d["check"]["heartbeat_probe"]["tool"], "lean.check")
        self.worker.call("lean.check", proof="skip")
        self.worker.call("lean.check", proof=d["proof"])
        self.worker.call("lean.diagnostics")
        run.assert_not_called()
        v = self.worker.call("lean.check")
        self.assertFalse(v["ok"])
        self.assertEqual(v["diagnostics"], self.default_result)
        self.assertEqual(run.call_count, 1)
        self.assertEqual(run.call_args.args[:2], (self.f.ws, d["text"]))
        self.assertEqual(v["heartbeat_probe"]["diagnostics"][0]["message"], "detail")
        self.assertEqual(self.worker.call("lean.diagnostics")["result"], v)
        self.assertEqual(run.call_count, 1)
        self.default_result.append(error("real error"))
        self.assertNotIn("heartbeat_probe", self.worker.call("lean.check"))
        self.assertEqual(run.call_count, 1)
        self.assertEqual(self.worker.call("proof.read")["revision"], 1)

    @patch.object(hb, "_run", return_value=(0, ""))
    def test_success_is_not_candidate_acceptance(self, run):
        self.save()
        r = self.worker.call("lean.check")
        self.assertFalse(r["ok"])
        draft = self.worker.call("proof.read")
        self.assertFalse(
            self.f.supervisor._submit_checked(
                {"task": {"id": self.job["goal"]}, "submit_checked": True}, draft, r
            )
        )
        self.assertEqual(r["heartbeat_probe"]["status"], "no_errors")
        self.assertNotIn("ok", r["heartbeat_probe"])
        self.assertEqual(self.f.db.pending()[0]["state"], "assigned")
        self.assertFalse(any(x["kind"] in ("accepted", "integrated") for x in self.f.db.events()))

    def test_stale_while_checking_never_attaches(self):
        self.save()

        def mutate(*unused):
            with self.f.db.connect(write=True) as db:
                db.execute(
                    "UPDATE drafts SET revision=revision+1, diagnostics=NULL WHERE task=?",
                    (self.job["goal"],),
                )
            return 1, message("discard")

        with patch.object(hb, "_run", side_effect=mutate):
            with self.assertRaises(DraftChanged):
                self.worker.call("lean.check")
        self.assertIsNone(self.worker.call("lean.diagnostics")["result"])

    def test_prior_or_mid_check_base_change(self):
        d = self.save()
        manifest = self.f.ws / "lakefile.toml"
        before = manifest.read_bytes()

        def mutate(*unused):
            manifest.write_bytes(before + b"\n")
            return 1, message("discard")

        with patch.object(hb, "_run", side_effect=mutate) as run:
            with self.assertRaises(LeanInputsChanged):
                self.worker.call("lean.check")
            self.assertEqual(run.call_count, 1)
            self.assertTrue(self.worker.call("lean.diagnostics")["stale"])
            self.assertNotIn("heartbeat_probe", self.worker.call("lean.check"))
            self.assertEqual(run.call_count, 1)
        self.assertEqual(self.worker.call("proof.read")["revision"], d["revision"])

    @patch.object(hb, "_run")
    def test_pause_does_not_launch(self, run):
        self.save()
        with patch.object(self.f.db, "requested", return_value="pause"), self.assertRaises(RunError):
            self.worker.call("lean.check")
        run.assert_not_called()

    def test_indirect_equal_size_change_invalidates_saved_reply(self):
        leaf = self.f.ws / "Main/Leaf.lean"
        leaf.parent.mkdir(exist_ok=True)
        leaf.write_text("def neverUsed : Nat := 1\n")
        (leaf.parent / "Middle.lean").write_text("import Main.Leaf\n")
        t = self.f.project.targets[self.job["goal"]]
        t["header"] = "import Main.Middle\n" + t["header"]
        self.save()
        with patch.object(hb, "_run", return_value=(1, message("detail"))) as run:
            self.assertEqual(self.worker.call("lean.check")["heartbeat_probe"]["status"], "errors")
            old = leaf.stat()
            leaf.write_text("def neverUsed : Nat := 2\n")
            os.utime(leaf, ns=(old.st_atime_ns, old.st_mtime_ns))
            self.assertEqual(old.st_size, leaf.stat().st_size)
            self.assertTrue(self.worker.call("lean.diagnostics")["stale"])
            self.assertNotIn("heartbeat_probe", self.worker.call("lean.check"))
            self.assertEqual(run.call_count, 1)

    def test_check_time_already_spent_is_not_renewed(self):
        self.save()
        with (
            patch.object(self.worker, "_timeout", 300),
            patch("tenon_runtime.session.monotonic", return_value=30) as clock,
            patch.object(hb, "monotonic", new=clock),
            patch.object(hb, "_run") as cold,
        ):
            def slow(*args, **kwargs):
                clock.return_value += 301
                return self.default()

            with patch.object(self.worker._lean, "check", side_effect=slow):
                check = self.worker.call("lean.check")
            cold.assert_not_called()
            self.assertEqual(check["heartbeat_probe"]["status"], "deadline")

    def test_paged_diagnostics_reopen_without_recheck(self):
        d = self.save()
        timeout = TIMEOUT.replace("200000", "1000000")
        texts = [f"error {i} " + "a" * 5100 for i in range(9)] + [timeout]
        raw = "\n".join(message(text) for text in texts)
        self.assertGreater(len(raw.encode()), 46122)
        with patch.object(hb, "_run", return_value=(1, raw)) as cold:
            check = self.worker._model_call("lean.check")
            reply = bounded_result("lean.check", model_view.check_view(check))
            self.assertFalse(reply["truncated"])
            brief = reply["result"]["heartbeat_probe"]
            self.assertEqual((brief["count"], brief["other_errors"], brief["timeouts"]), (10, 9, 1))
            self.assertEqual(len(brief["preview"]), 10)
            self.assertFalse(reply["result"]["ok"])
            self.assertEqual(len(check["heartbeat_probe"]["diagnostics"]), 10)
            self.assertIn("lean.diagnostics", brief["read"])
            self.worker.close()
            restored = []
            with self.f.supervisor._session(self.job["agent"], self.job) as w:
                with patch.object(w._lean, "check", side_effect=AssertionError("unexpected check")):
                    saved = w._model_call("lean.diagnostics")
                    self.assertEqual(saved["result"], check)
                    saved["result"] = model_view.check_view(saved["result"], lazy=True)
                    envelope = bounded_result("lean.diagnostics", saved)
                    self.assertFalse(envelope["truncated"])
                    self.assertEqual(envelope["result"]["result"]["heartbeat_probe"], brief)
                    cursor, offset = brief["cursor"], 0
                    for _ in range(5):
                        request = proof_request(
                            dict(task=dict(id=self.job["goal"]), target={}, draft=d), self.job, "", "",
                            tools=[TOOLS["lean.diagnostics"].public()], result=reply,
                            native=True, continuation=True, draft=d,
                        )
                        action = dict(kind="lean.diagnostics", cursor=cursor, offset=offset)
                        self.assertTrue(_matches(action, request[1]["properties"]["proof"]))
                        self.assertIn(cursor, request[0])
                        data = w._model_call("lean.diagnostics", cursor=cursor, offset=offset)
                        reply = bounded_result("lean.diagnostics", data)
                        self.assertFalse(reply["truncated"])
                        page = reply["result"]["result"]
                        self.assertTrue(page["diagnostic_only"])
                        self.assertNotIn("ok", page)
                        self.assertEqual((page["cursor"], page["offset"]), (cursor, offset))
                        restored.append(page["body"])
                        offset = page["next_offset"]
                        if offset is None:
                            break
                    self.assertIsNone(offset)
                    self.assertEqual(len(restored), 3)
                    body = "".join(restored)
                    self.assertEqual(len(body), brief["length"])
                    for entry, text in zip(brief["preview"], texts, strict=True):
                        self.assertTrue(body[entry["offset"]:].startswith(entry["location"] + "\n" + text))
                    for bad in (dict(cursor="x", offset=0), dict(offset=1), dict(cursor=cursor),
                                dict(cursor=cursor, offset=-1), dict(cursor=cursor, offset=len(body))):
                        with self.assertRaises(RunError):
                            w._model_call("lean.diagnostics", **bad)
                    self.assertEqual(w.call("lean.diagnostics")["result"], check)
                    self.assertEqual(cold.call_count, 1)
                    w.call("proof.edit", proof="skip", check=False)
                    stale = w.call("lean.diagnostics", cursor=cursor, offset=0)
                    self.assertIsNone(stale["result"])

    def test_same_revision_new_errors_and_changed_inputs_reject_old_cursor(self):
        self.save()
        with patch.object(hb, "_run", return_value=(1, message("x" * 26000))) as cold:
            one = self.worker.call("lean.check")
            cursor = model_view.check_view(one)["heartbeat_probe"]["cursor"]
            cold.return_value = (1, message("y" * 26000))
            two = self.worker.call("lean.check")
            self.assertEqual(one["input_hash"], two["input_hash"])
            with self.assertRaises(RunError):
                self.worker.call("lean.diagnostics", cursor=cursor, offset=0)
            cursor = model_view.check_view(two)["heartbeat_probe"]["cursor"]
            manifest = self.f.ws / "lakefile.toml"
            manifest.write_bytes(manifest.read_bytes() + b"\n")
            result = self.worker.call("lean.diagnostics", cursor=cursor, offset=0)
            self.assertTrue(result["stale"])
            self.assertIsNone(result["result"])
            self.assertEqual(cold.call_count, 2)

class ProbeWireTests(unittest.TestCase):
    @staticmethod
    def check(texts):
        rows = [
            dict(error(text, i), column=i + 1, end_line=i, end_column=i + 2)
            for i, text in enumerate(texts, 1)
        ]
        return dict(
            ok=False, task="test", revision=3, input_hash="1" * 64, base="2" * 64,
            diagnostics=[error(TIMEOUT)],
            heartbeat_probe=dict(
                diagnostic_only=True, limit=1000000, status="errors", diagnostics=rows,
                other_errors=len(rows) - 1, timeouts=1,
            ),
        )

    def test_direct_capped_results_keep_all_ten_positions_and_exact_tail(self):
        messages = [f"error {i} " + "a" * 3400 for i in range(6)]
        messages += [f"detail {i} " + "b" * 8000 for i in range(3)]
        messages.append(TIMEOUT.replace("200000", "1000000"))
        check = self.check(messages)
        original = json.dumps(check)
        for name, wrapped in (("lean.check", False), ("lean.diagnostics", False), ("lean.diagnostics", True)):
            result = bounded_result(name, dict(task="test", revision=3, result=check) if wrapped else check)
            self.assertFalse(result["truncated"])
            view = result["result"]["result"] if wrapped else result["result"]
            self.assertFalse(view["ok"])
            summary = view["heartbeat_probe"]
            self.assertEqual(summary, model_view.check_view(check)["heartbeat_probe"])
            self.assertEqual(len(summary["preview"]), 10)
            for i, entry in enumerate(summary["preview"], 1):
                self.assertEqual(entry["location"], f"{i}. {i}:{i + 1}–{i}:{i + 2}")
                self.assertEqual(entry["preview"], messages[i - 1][:120])
                page = model_view.probe_page(check, summary["cursor"], entry["offset"])
                self.assertTrue(page["body"].startswith(entry["location"] + "\n" + messages[i - 1]))
        self.assertEqual(original, json.dumps(check))

    def test_fit_more_than_twelve_locations_before_cutting_excerpts(self):
        check = self.check(["error\t" * 180] * 85)
        result = bounded_result("lean.check", check)
        self.assertFalse(result["truncated"])
        summary = result["result"]["heartbeat_probe"]
        self.assertEqual(len(summary["preview"]), 85)
        self.assertTrue(all(0 < len(row["preview"]) < 120 for row in summary["preview"]))
        self.assertNotIn("first_omitted_offset", summary)
        self.assertNotIn("preview", check["heartbeat_probe"])

    def test_oversized_index_still_points_at_first_missing_entry(self):
        check = self.check(["data" * 60] * 600)
        result = bounded_result("lean.diagnostics", dict(task="test", revision=3, result=check))
        self.assertFalse(result["truncated"])
        summary = result["result"]["result"]["heartbeat_probe"]
        self.assertEqual(summary["count"], 600)
        i = len(summary["preview"]) + 1
        self.assertLess(i, 600)
        page = model_view.probe_page(check, summary["cursor"], summary["first_omitted_offset"])
        self.assertTrue(page["body"].startswith(f"{i}. {i}:{i + 1}–{i}:{i + 2}\n"))
