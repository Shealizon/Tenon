"""Cost, throughput and process-tree accounting without starting Lean or a model."""

import json
import os
from datetime import datetime
from pathlib import Path
import sqlite3
import tempfile
import unittest
from unittest.mock import patch

from scripts.profile_run import analyze
from tenon_runtime.assessment import subtree
from tenon_runtime.codex import Codex
from tenon_runtime.report import model_stats, token_metrics


class RunProfileTests(unittest.TestCase):
    def test_preparation_is_in_elapsed_but_never_model_slot_time(self):
        self.emit("setup", 0, task="files")
        self.emit("setup", 2, task="import")
        self.emit("prepared", 6)
        self.emit("state", 7, state="running")
        self.emit("model_request", 7, model="gpt-6.3-astra")
        self.emit("model_result", 14, duration_ms=7000, success=True)
        self.emit("state", 17, state="completed")
        stats = model_stats(self.conn, "completed", 1)["performance"]
        self.assertEqual((stats["setup_s"], stats["active_s"], stats["elapsed_s"]), (6, 10, 17))
        self.assertEqual(stats["occupancy_pct"], 70)

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.run = self.root / "work"
        self.run.mkdir()
        self.conn = sqlite3.connect(self.run / "runtime.sqlite3")
        self.addCleanup(self.conn.close)
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript("""
            CREATE TABLE events(id INTEGER PRIMARY KEY, time TEXT, agent TEXT, kind TEXT, data TEXT);
            CREATE TABLE run(id TEXT, state TEXT, config TEXT);
            INSERT INTO run VALUES ('sample', 'completed', '{"max_agents":4}');
        """)

    def emit(self, kind, time=0, agent="worker", **data):
        self.conn.execute(
            "INSERT INTO events(time,agent,kind,data) VALUES(?,?,?,?)",
            (f"2026-12-16T01:00:{time:02d}+00:00", agent, kind, json.dumps(data)),
        )

    def test_occupancy_weights_each_limit_and_excludes_pauses(self):
        self.emit("state", 0, state="running")
        self.emit("model_request", 0, model="gpt-6.3-astra")
        self.emit("concurrency_changed", 5, previous=1, max_agents=3)
        self.emit("model_result", 10, duration_ms=8000, success=True)
        self.emit("state", 10, state="paused")
        self.emit("concurrency_changed", 20, previous=3, max_agents=2)
        self.emit("state", 25, state="running")
        self.emit("state", 35, state="completed")
        stats = model_stats(self.conn, "completed", 2)
        self.assertEqual(stats["calls"], 1)
        # 8 busy seconds / (5*1 + 5*3 + 10*2) slot seconds.
        self.assertEqual(stats["performance"]["occupancy_pct"], 20)

    def test_current_interval_counts_once_even_during_drain_and_after_block(self):
        self.emit("state", 1, state="running")
        self.emit("state", 2, state="running")
        self.emit("state", 5, state="blocked")
        self.emit("start", 28)
        self.emit("state", 30, state="running")
        self.emit("control", 34, request="drain")
        with patch("tenon_runtime.report.datetime", wraps=datetime) as clock:
            clock.now.return_value = datetime.fromisoformat("2026-12-16T01:00:35+00:00")
            perf = model_stats(self.conn, "pausing", 4)["performance"]
        self.assertEqual((perf["active_s"], perf["elapsed_s"]), (9, 34))
        self.emit("state", 36, state="paused")
        self.emit("state", 48, state="paused")
        self.assertEqual(model_stats(self.conn, "paused", 4)["performance"]["active_s"], 10)

    def test_missing_stop_never_charges_time_until_the_next_restart(self):
        self.emit("state", 0, state="running")
        self.assertNotIn("active_s", model_stats(self.conn, "interrupted", 4)["performance"])
        self.emit("start", 20)
        self.emit("state", 21, state="running")
        self.emit("state", 33, state="completed")
        self.assertNotIn("active_s", model_stats(self.conn, "completed", 4)["performance"])

    def test_thread_totals_deduplicate_across_resumes_and_exclude_paused_time(self):
        for start, turn in [(0, "a"), (30, "b")]:
            self.emit("state", start, state="running")
            self.emit("model_request", model="gpt-6.3-astra")
            self.emit("turn_started", thread_id="shared", turn_id=turn)
            for inp in (100, 100, 110 + start):
                self.emit(
                    "token_usage",
                    thread_id="shared",
                    turn_id=turn,
                    total=inp + 10,
                    input_tokens=inp,
                    cached_input_tokens=70,
                    output_tokens=10,
                )
            self.emit("model_result", duration_ms=2000, success=True)
            self.emit("accepted")
            self.emit("state", start + 5, state="paused")
        stats = model_stats(self.conn, "paused", 4)["performance"]
        self.assertEqual((stats["active_s"], stats["elapsed_s"]), (10, 35))
        self.assertEqual((stats["threads"], stats["accepted"]), (1, 2))
        self.assertEqual(stats["occupancy_pct"], 10)
        self.assertEqual(
            stats["usage"],
            dict(
                tokens=150,
                uncached_input=70,
                cached_input=70,
                output=10,
                standard_credits=0.0247,
                cache_hit_pct=50,
                partial=False,
            ),
        )
        self.emit("context_compacted")
        self.assertTrue(model_stats(self.conn, "paused", 4)["performance"]["usage"]["partial"])
        self.assertIsNone(token_metrics(0, 0, 1, {"other"})["standard_credits"])

    def test_by_role_credits_only_thread_deltas_and_each_api_charge_once(self):
        api = "api:0123456789abcdef:demo"
        for i, name in enumerate(("manager:g", "worker-1", "prover:g")):
            self.emit("model_request", agent=name, model=api)
            turn = dict(thread_id="shared", turn_id=str(i), agent=name)
            self.emit("turn_started", **turn)
            for _ in range(2):
                self.emit(
                    "token_usage",
                    **turn,
                    input_tokens=10 * (i + 1),
                    cached_input_tokens=2 * (i + 1),
                    output_tokens=i + 1,
                    total=11 * (i + 1),
                    api_cents=i,
                )
            self.emit("model_result", agent=name, duration_ms=i, success=True)
        self.emit("chat_request", role="owner", model="gpt-6.3-astra")
        self.emit("turn_started", thread_id="astra", turn_id="first")
        self.emit(
            "token_usage",
            thread_id="astra",
            turn_id="first",
            total=120,
            input_tokens=100,
            cached_input_tokens=80,
            output_tokens=20,
        )
        self.emit("model_result", duration_ms=15, success=True)
        report = model_stats(self.conn, "paused", 4)
        roles = report["performance"]["by_role"]
        self.assertEqual(sum(r["requests"] for r in roles.values()), report["calls"])
        self.assertEqual(sum(r["model_ms"] for r in roles.values()), report["model_ms"])
        self.assertEqual(sum(r["tokens"] for r in roles.values()), 153)
        self.assertEqual(
            roles["prover"],
            dict(requests=2, model_ms=3, tokens=22, api_cents=3, standard_credits=None, partial=False),
        )
        self.assertEqual((roles["manager"]["api_cents"], roles["manager"]["model_ms"]), (0, 0))
        self.assertEqual(roles["owner"]["standard_credits"], 0.0248)
        self.assertIsNone(roles["owner"]["api_cents"])
        self.assertEqual(report["performance"]["by_model"][api]["api_cents"], 3)

    def test_by_role_missing_receipts_are_not_free_calls(self):
        api = "api:0123456789abcdef:demo"
        self.emit("model_request", agent="doctor", model=api)
        self.emit("request_rejected", agent="doctor", category="authentication", local=True)
        self.emit("model_result", agent="doctor", duration_ms=20, success=False)
        self.emit("model_request", agent="owner", model=api)
        self.emit("token_usage", agent="owner", thread_id="a", turn_id="b", total=9)
        self.emit("model_result", agent="owner", duration_ms=100, success=True)
        self.emit("model_request", agent="prover:x", model=api)
        self.emit("model_result", agent="prover:x", duration_ms=100, success=False)
        self.emit("model_request", agent="manager:y", model=api)
        roles = model_stats(self.conn, "running", 4)["performance"]["by_role"]
        self.assertEqual((roles["doctor"]["tokens"], roles["doctor"]["api_cents"]), (0, 0))
        self.assertFalse(roles["doctor"]["partial"])
        self.assertEqual(roles["owner"]["tokens"], 9)
        self.assertIsNone(roles["owner"]["api_cents"])
        self.assertIsNone(roles["manager"]["model_ms"])
        self.assertEqual(roles["prover"]["model_ms"], 100)
        for k in ("manager", "prover"):
            self.assertIsNone(roles[k]["tokens"])
            self.assertIsNone(roles[k]["api_cents"])
            self.assertTrue(roles[k]["partial"])

    def test_local_denials_and_missing_usage_are_disjoint(self):
        self.emit("model_request", model="gpt-6.3-astra")
        self.emit("request_rejected", category="thread_missing", local=True)
        self.emit("model_result", duration_ms=10, success=False)
        self.emit("model_request", model="gpt-6.3-astra")
        self.emit("turn_started", thread_id="t", turn_id="1")
        self.assertIsNone(model_stats(self.conn, "running", 4)["missing_usage_calls"])
        self.emit("model_result", duration_ms=12, success=False)
        stats = model_stats(self.conn, "paused", 4)
        self.assertEqual((stats["calls"], stats["blocked_calls"], stats["missing_usage_calls"]), (2, 1, 1))
        self.emit("model_request", model="gpt-6.3-astra")
        self.assertIsNone(model_stats(self.conn, "paused", 4)["missing_usage_calls"])

    def test_only_explicit_local_denial_accounts_for_zero_tokens(self):
        def attempt(local, thread=None):
            self.emit("model_request", model="api:0123456789abcdef:demo")
            if thread:
                self.emit("turn_started", thread_id=thread, turn_id="deny")
            self.emit("request_rejected", category="authentication", local=local)
            self.emit("model_result", duration_ms=20, success=False)
            return model_stats(self.conn, "paused", 4)

        first = attempt(True)
        self.assertEqual(first["performance"]["usage"]["tokens"], 0)
        self.assertFalse(first["performance"]["usage"]["partial"])
        self.assertFalse(attempt(True, "revoked")["performance"]["usage"]["partial"])
        self.emit("model_request", model="api:0123456789abcdef:demo")
        self.emit("turn_started", thread_id="ok", turn_id="valid")
        self.emit(
            "token_usage",
            thread_id="ok",
            turn_id="valid",
            input_tokens=100,
            cached_input_tokens=70,
            output_tokens=10,
            total=110,
        )
        self.emit("model_result", duration_ms=1, success=True)
        after = attempt(True, "ok")
        self.assertEqual((after["calls"], after["failed_calls"]), (4, 3))
        self.assertEqual(after["performance"]["usage"]["tokens"], 110)
        self.assertFalse(after["performance"]["usage"]["partial"])
        self.assertTrue(attempt(False)["performance"]["usage"]["partial"])

    def test_reused_thread_with_historical_total_only_events(self):
        for idx in range(2):
            self.emit("model_request", model="gpt-6.3-astra")
            self.emit("turn_started", thread_id="shared", turn_id=str(idx))
            self.emit("token_usage", thread_id="shared", turn_id=str(idx), total=50 + idx)
            self.emit("model_result", duration_ms=10, success=True)
        metrics = model_stats(self.conn, "completed", 4)["performance"]
        self.assertNotIn("usage", metrics)
        self.assertFalse(metrics["zero_cache_repeats"])

    def test_zero_cache_on_reused_thread_only_counts_final_turn_delta(self):
        for idx, cached in enumerate((0, 0, 70)):
            self.emit("model_request", model="gpt-6.3-astra")
            turn = dict(thread_id="shared", turn_id=str(idx))
            self.emit("turn_started", **turn)
            for n, count in ((10, 0), (100, cached)):
                inp = idx * 100 + n
                self.emit(
                    "token_usage",
                    **turn,
                    total=inp + idx,
                    input_tokens=inp,
                    cached_input_tokens=count,
                    output_tokens=idx,
                )
            self.emit("model_result", duration_ms=10, success=True)
        (missed,) = model_stats(self.conn, "completed", 4)["performance"]["zero_cache_repeats"]
        self.assertEqual(missed["event"], 6)
        self.assertEqual(missed["standard_credits"], 0.021)

    def test_continuation_diagnostics_ignore_abandoned_and_failed_turns(self):
        for idx in range(7):
            stamp = 5 * idx
            if idx in (3, 5):
                self.emit("start", stamp)
            self.emit("model_request", stamp, model="m", effort="low" if idx < 2 else "medium")
            if idx in (2, 3):
                self.emit("thread_resumed", stamp, thread_id="t")
            turn = dict(thread_id="t", turn_id=str(idx))
            self.emit("turn_started", stamp, template="a" if idx < 2 else "b", **turn)
            inputs = (idx + 1) * 8192
            self.emit(
                "token_usage",
                stamp,
                **turn,
                input_tokens=inputs,
                output_tokens=idx,
                cached_input_tokens=0 if not idx else 8192,
                total=inputs + idx,
            )
            if idx != 4:  # Worker exited before the final result.
                self.emit("model_result", stamp + 1, duration_ms=1000, success=idx != 6)
        metrics = model_stats(self.conn, "completed", 4)["performance"]
        self.assertEqual(
            {k: (v["calls"], v["zero"]) for k, v in metrics["large_continuations"].items()},
            {"continuous": (1, 0), "resumed": (1, 1), "restart": (1, 1)},
        )
        self.assertEqual(
            [(row["connection"], row["gap_s"], row["changed"]) for row in metrics["zero_cache_repeats"]],
            [("resumed", 4, ["effort", "template"]), ("restart", 4, [])],
        )

    def test_long_continuation_diagnostics(self):
        for n in (1, 2):
            self.emit("model_request", model="m")
            self.emit("turn_started", thread_id="t", turn_id=str(n))
            self.emit(
                "token_usage",
                thread_id="t",
                turn_id=str(n),
                input_tokens=8192 * n,
                output_tokens=0,
                cached_input_tokens=0,
                total=8192 * n,
            )
            self.emit("model_result", duration_ms=10, success=True)
        self.conn.execute("UPDATE events SET time='2026-12-16T01:30:00+00:00' WHERE id > 4")
        group = model_stats(self.conn, "completed", 4)["performance"]["large_continuations"]["continuous"]
        self.assertEqual((group["long"], group["long_zero"]), (1, 1))

    def test_counters_are_optional_validated_and_sanitized(self):
        events = []
        client = Codex(self.run, on_event=lambda _, data: events.append(data))
        client._thread, client._turn = "thread", "turn"
        for i, cached in enumerate((3, True, 200), 1):
            total = dict(
                totalTokens=20 * i,
                inputTokens=15 * i,
                cachedInputTokens=cached,
                outputTokens=5 * i,
                reasoningOutputTokens=2,
                private="TEST_SECRET",
            )
            client._usage(
                dict(
                    method="thread/tokenUsage/updated",
                    params=dict(threadId="thread", turnId="turn", tokenUsage=dict(total=total)),
                )
            )
        self.assertEqual(
            events[0],
            dict(
                thread_id="thread",
                turn_id="turn",
                total=20,
                input_tokens=15,
                cached_input_tokens=3,
                output_tokens=5,
            ),
        )
        self.assertEqual([item["total"] for item in events[1:]], [40, 60])
        self.assertFalse(any("input_tokens" in item for item in events[1:]))
        self.assertNotIn("TEST_SECRET", str(events))

    def test_legacy_journal_reconciles_compaction_and_ignores_foreign_turns(self):
        self.emit("model_request", model="gpt-6.3-astra")
        self.emit("turn_started", thread_id="t", turn_id="u")
        self.emit("context_compacted", thread_id="t", turn_id="u")
        self.emit("token_usage", thread_id="t", turn_id="u", total=5)
        self.emit("model_result", success=True, duration_ms=1000)
        self.conn.commit()
        key = "a" * 32
        (self.root / "connections.json").write_text(
            json.dumps(dict(version=1, defaults={}, connections=[], codex_profile=key))
        )
        home = self.root / "codex" / key
        path = home / "sessions/session.jsonl"
        path.parent.mkdir(parents=True)
        with patch.dict(os.environ, TENON_HOME=str(self.root), CODEX_HOME=str(self.root / "unused")):
            self.assertNotIn("usage", analyze(self.run))
            index = sqlite3.connect(home / "state_5.sqlite")
            index.execute("CREATE TABLE threads(id TEXT, rollout_path TEXT, cwd TEXT)")
            index.execute(
                "INSERT INTO threads VALUES(?,?,?)", ("t", str(path), str(self.run / "sessions/prover"))
            )
            index.commit()
            index.close()
            with path.open("w") as out:
                for response, turn in (("r1", "u"), ("r2", "u"), ("r2", "u"), ("r3", "foreign")):
                    usage = dict(input_tokens=4, cached_input_tokens=3, output_tokens=1, total_tokens=5)
                    data = dict(
                        thread_id="t",
                        turn_id=turn,
                        response_id=response,
                        model="gpt-6.3-astra",
                        usage=usage,
                        hidden="TEST_SECRET",
                    )
                    print(json.dumps(dict(type="token_usage_record", payload=data)), file=out)
            result = analyze(self.run)
        self.assertNotIn("TEST_SECRET", str(result))
        self.assertEqual(result["usage_source"], "rollout")
        self.assertEqual((result["usage"]["tokens"], result["usage"]["responses"]), (10, 2))
        self.assertEqual(result["usage"]["native_compactions"], 1)
        self.assertEqual([t["cached_input"] for t in result["usage"]["compaction_input_pairs"][0]], [3, 3])
        self.assertFalse(result["usage"]["partial"])

    def test_only_descendants_and_mixed_cpu_time_formats(self):
        rows = "10 1 300 4:23.25\n20 10 150 0:00.00\n32 20 350 1-03:02:01\n40 1 123 0:00.01"
        self.assertEqual(subtree(rows, 10), {10: (300, 263.25), 20: (150, 0), 32: (350, 97321)})
        self.assertEqual(subtree(rows, 90), {})
