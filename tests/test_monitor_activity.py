"""No projects. Replay clocks and feedback against disposable in-memory journals."""

from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
import json
import sqlite3
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import feedback, monitor_data
from tenon_runtime.activity import Activity, readings
from tenon_runtime.runtime import Supervisor
from tenon_runtime.report import RunClock


def origin(number):
    return "20000101-000000-" + f"{number:010x}"


def prefix(parent, event):
    return dict(id=parent, through=[1, event], turns=0, tokens=0, cents=0)


class ActivityTest(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.db.row_factory = sqlite3.Row
        self.db.execute("CREATE TABLE events(id INTEGER PRIMARY KEY,time TEXT,kind TEXT,data TEXT)")
        self.source = origin(1)
        self.config = dict(
            duplicated_from=self.source,
            usage_prefix=[prefix(self.source, 3)],
            progress_origin=dict(revision=1, event=3),
        )
        self.add(0, "state", state="running")
        self.add(1, "model_request")
        self.add(51, "state", state="paused")

    def add(self, n, kind, **data):
        when = datetime(2000, 1, 1, tzinfo=timezone.utc) + timedelta(milliseconds=n)
        self.db.execute(
            "INSERT INTO events(time,kind,data) VALUES(?,?,?)", (when.isoformat(), kind, json.dumps(data))
        )

    def read(self, config, limit=2000, status="completed"):
        db = self.db
        before = db.total_changes
        segment = Activity(db, origin(3), config)
        rows = db.execute("SELECT * FROM events ORDER BY id DESC LIMIT ?", (limit + 1,)).fetchall()
        n, calls, states = segment.read(db, rows, len(rows) > limit)
        total = RunClock()
        for row in states:
            if row["kind"] in ("start", "state"):
                segment.observe(row)
                total.observe(row)
        measured = segment.snapshot(status, n == rows[0]["id"])
        self.assertEqual(before, db.total_changes)
        return measured, total.snapshot(status), calls

    def test_two_pauses_at_page_boundaries_and_a_gap_before_copy(self):
        for n, size, wait in ((200, 21, 44), (265, 20, 55), (340, 13, 0)):
            self.add(n - 1, "start")
            self.add(n, "state", state="running")
            self.add(n + 1, "model_request")
            self.add(n + size, "state", state="paused" if wait else "completed")
        data, total, calls = self.read(self.config)
        self.assertEqual(
            data,
            dict(
                origin="copy",
                through_event=3,
                clock=dict(ms=54, since=None),
                model_calls=3,
                resumed_pause_ms=99,
            ),
        )
        self.assertEqual((total["ms"], calls), (105, 4))
        for size in (1, 3, 5, 9, 11, 14, 15):
            self.assertEqual(self.read(self.config, size), (data, total, calls))
        all_events = self.read({})[0]
        self.assertEqual((all_events["clock"], all_events["model_calls"]), (total, calls))

    def test_restore_on_copy_requires_new_parent_marker(self):
        other = origin(2)
        config = dict(
            self.config, restored_from=other, usage_prefix=[*self.config["usage_prefix"], prefix(other, 4)]
        )
        self.add(70, "model_request")
        self.add(85, "restored", source_run=other)
        self.add(89, "state", state="paused")
        self.add(90, "state", state="running")
        self.add(92, "model_request")
        live = self.read(config, 2, "running")[0]
        self.assertIsNotNone(live["clock"]["since"])
        self.add(95, "state", state="completed")
        segment = self.read(config, 1)[0]
        self.assertEqual(
            (segment["origin"], segment["model_calls"], segment["through_event"], segment["clock"]["ms"]),
            ("restored", 1, 4, 5),
        )
        self.db.execute("UPDATE events SET data='{}' WHERE id=5")
        self.assertEqual(self.read(config)[0], {"origin": "unknown"})

    def test_stale_incomplete_or_ambiguous_origin_not_estimated(self):
        for diff in (
            dict(progress_origin={}),
            dict(usage_prefix=[]),
            dict(duplicated_from=origin(4)),
            dict(usage_prefix=[prefix(self.source, 9)]),
            dict(progress_origin=dict(revision=True, event=3)),
            dict(usage_prefix=[dict(prefix(self.source, 3), uncertain=True)]),
        ):
            self.assertEqual(self.read(dict(self.config, **diff))[0], dict(origin="unknown"))
        fresh = self.read(dict(self.config, revision=2), status="paused")[0]
        self.assertEqual((fresh["origin"], fresh["model_calls"]), ("revision", 1))
        self.db.execute("DELETE FROM events WHERE id=2")
        self.assertEqual(self.read(self.config)[0], dict(origin="unknown"))

    def test_bad_clock_does_not_turn_into_zero(self):
        self.add(90, "state", state="running")
        self.add(89, "state", state="completed")
        segment = self.read(self.config)[0]
        self.assertIsNone(segment["clock"])
        self.assertIsNone(segment["resumed_pause_ms"])

    def test_bounded_resource_counters_survive_both_projections(self):
        bucket = dict(
            queue_samples=2,
            queue_p50_ms=21,
            queue_p95_ms=334,
            observed_peak_mib=987,
            cpu_capacity=5,
            auto_cap=2,
            headroom_mib=4321,
        )
        statistics = dict(bucket, raw="private", host="/outside")
        worker = Mock()
        worker.queue.lean_snapshot.return_value = dict(
            statistics, limit=2, active=0, waiting=[], running=[], pressure=False, reason="normal"
        )
        worker.agents.snapshot.return_value = dict(limit=8, running=0, waiting=0)
        projection = Supervisor._resources(worker)
        with patch.object(monitor_data, "_file", return_value=projection):
            msg = monitor_data._resources(None, dict(state="running", pid=projection["pid"]))
            self.assertIsNone(monitor_data._resources(None, dict(state="running", pid=projection["pid"] + 1)))
        self.assertEqual(readings(msg["lean"]), bucket)
        self.assertNotIn("host", msg["lean"])
        self.assertNotIn("raw", projection["lean"])

        def terminal(state):
            metrics = dict(statistics, inbox_windows=2, inbox_wait_ms=7825)
            return monitor_data._event(
                dict(
                    id=2,
                    time="",
                    agent=None,
                    kind="state",
                    data=json.dumps(dict(state=state, resource_sample=metrics)),
                )
            )["data"]

        self.assertEqual(
            terminal("completed")["resource_sample"], dict(bucket, inbox_windows=2, inbox_wait_ms=7825)
        )
        self.assertNotIn("resource_sample", terminal("starting"))
        self.assertNotIn("resource_sample", terminal(None))

    def test_incomplete_metrics_are_not_estimates(self):
        for n, p50, p95 in ((1, 1, -1), (0, 0, 0), (1, 1, 0), (1, None, 2), (129, 1, 2), (True, 2, 3)):
            self.assertFalse(readings(dict(queue_samples=n, queue_p50_ms=p50, queue_p95_ms=p95)))
        self.assertFalse(readings(dict(inbox_windows=1, inbox_wait_ms=True, cpu_capacity=2**53)))
        self.assertFalse(readings([]))

    def test_public_timing_projection(self):
        def project(**fields):
            return monitor_data._event(
                dict(id=1, agent="reader", time="", kind="tool_call", data=json.dumps(fields))
            )["data"]

        data = project(
            tool="lean.check",
            diagnostic_stage="imports_wait",
            lean_queue_ms=200,
            lean_hold_ms=603,
            writer_wait_ms=True,
            engine_ms=-100,
            editor_ms=dict(unknown="private"),
        )
        self.assertEqual(
            (data["diagnostic_stage"], data["lean_queue_ms"], data["lean_hold_ms"]),
            ("imports_wait", 200, 603),
        )
        for key in ("writer_wait_ms", "engine_ms", "editor_ms"):
            self.assertNotIn(key, data)
        self.assertNotIn("diagnostic_stage", project(diagnostic_stage="/unsafe"))
        self.assertNotIn("lean_hold_ms", project(tool="proof.edit", outcome="waiting", lean_hold_ms=10))

    def test_subtree_retirement_requires_explicit_membership_and_matching_handoff(self):
        def lookup():
            retired = self.db.execute("SELECT * FROM events WHERE kind='manager_state'").fetchone()
            return [
                item["event"]
                for item in feedback._replacement_events(
                    self.db, "leaf", 3, retired, {"accepted": "accepted"}
                )
            ]

        route = dict(
            goal="top",
            previous=["left"],
            removed=["left"],
            children=["right"],
            detached=["leaf", "left"],
            task_id="act",
        )
        self.add(60, "route", **route)
        self.add(61, "issue_handled", goal="top", action="route", task_id="other", source="left")
        self.add(62, "issue_handled", goal="top", action="route", task_id="act", source="unrelated")
        self.add(63, "issue_handled", goal="top", action="route", task_id="act", source="left")
        self.add(64, "manager_state", goal="leaf", parent="left", status="abandoned")
        self.add(65, "accepted", goal="top")
        self.assertEqual(lookup(), [4, 7, 9])
        for change in (
            dict(detached=[]),
            dict(detached=["left"]),
            dict(detached=["leaf"]),
            dict(detached=["left", "leaf", 1]),
            dict(previous=["other"]),
            dict(removed=["right"]),
            dict(children=["leaf"]),
        ):
            with self.subTest(change=change):
                self.db.execute("UPDATE events SET data=? WHERE id=4", (json.dumps(dict(route, **change)),))
                self.assertEqual(lookup(), [])
        self.db.execute("UPDATE events SET data=? WHERE id=4", (json.dumps(route),))
        self.db.execute("UPDATE events SET kind='split' WHERE id=7")
        self.assertEqual(lookup(), [])

    def test_parent_route_link_is_read_only_and_not_a_status(self):
        self.add(71, "doctor_applied", decision="stop", goal="child", fingerprint="abc")
        self.add(73, "route", goal="upper", previous=["child"], removed=["child"], children=["sibling"])
        self.add(74, "manager_state", status="abandoned", goal="child", parent="upper")
        self.add(80, "accepted", goal="upper")
        self.add(81, "split", goal="upper")
        self.add(82, "accepted", goal="upper")
        report = dict(
            source="doctor",
            status="unread",
            id=10,
            title="a",
            goal="child",
            run=self.source,
            fingerprint="stop:abc",
            detail="b",
            evidence="",
            suggestion="",
            priority="P3",
        )
        nested = []

        @contextmanager
        def store(home):
            nested.append(True)
            yield None
            nested.pop()

        @contextmanager
        def read(home, run):
            self.assertFalse(nested)
            self.assertEqual(run, self.source)
            yield None, self.db, {}

        before = self.db.total_changes
        with (
            patch.object(feedback, "_store", store),
            patch.object(feedback, "_get", return_value=report),
            patch.object(feedback, "_scope", return_value=""),
            patch.object(feedback, "_timeline", return_value={}),
            patch.object(monitor_data, "_read", read),
        ):
            view = feedback.inbox("/tmp", 10)
            self.assertEqual(view["status"], "unread")
            self.assertEqual(
                view["followup"],
                [
                    dict(event=5, kind="route", parent=True),
                    dict(event=6, kind="manager_state", parent=False),
                    dict(event=7, kind="accepted", parent=True),
                ],
            )
            report["workspace"] = "other"
            self.assertNotIn("followup", feedback.inbox("/tmp", 10))
            report.update(workspace="", fingerprint="stop:different")
            self.assertNotIn("followup", feedback.inbox("/tmp", 10))
        self.assertEqual(before, self.db.total_changes)
