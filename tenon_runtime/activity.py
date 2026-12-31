"""Read-only activity since the last copy, independent of the panel's page window."""

from datetime import datetime
import json

from .report import RunClock, usage_segments


def readings(values):
    """Only allow scalar samples. Never expand a monitor view into host paths or raw logs."""
    if not isinstance(values, dict):
        return {}

    def valid(name):
        return type(values.get(name)) is int and 0 <= values[name] < 2**53

    result = {
        k: values[k] for k in ("cpu_capacity", "observed_peak_mib", "headroom_mib", "auto_cap") if valid(k)
    }
    if (
        valid("queue_samples")
        and 0 < values["queue_samples"] <= 128
        and valid("queue_p50_ms")
        and valid("queue_p95_ms")
        and values["queue_p50_ms"] <= values["queue_p95_ms"]
    ):
        result.update({k: values[k] for k in ("queue_samples", "queue_p50_ms", "queue_p95_ms")})
    if valid("inbox_windows") and values["inbox_windows"] and valid("inbox_wait_ms"):
        result.update(inbox_windows=values["inbox_windows"], inbox_wait_ms=values["inbox_wait_ms"])
    return result


def _boundary(db, run_id, config):
    # Use the *last* meter segment. Restoring a copy retains its older copy marker
    # and copying a restoration retains its earlier restoration marker.
    if not any(
        key in config for key in ("usage_prefix", "progress_origin", "duplicated_from", "restored_from")
    ):
        return "original", 0
    revision = config.get("revision", 1)
    if type(revision) is not int or revision < 1 or not config.get("usage_prefix"):
        return "unknown", None
    parts = usage_segments(db, run_id, config)[1]
    if len(parts) < 2 or parts[-1].get("uncertain"):
        return "unknown", None
    last = parts[-2]
    parent = last["id"]
    version, cut = last["through"]
    if version < revision:
        # Event IDs start over. Never subtract earlier revisions from this journal.
        return "revision", 0
    if parent == config.get("restored_from"):
        event = db.execute("SELECT kind,data FROM events WHERE id=?", (cut + 1,)).fetchone()
        if event and event["kind"] == "restored":
            try:
                if json.loads(event["data"])["source_run"] == parent:
                    return "restored", cut
            except (TypeError, KeyError, ValueError):
                pass
    if parent == config.get("duplicated_from"):
        marker = config.get("progress_origin")
        if (
            isinstance(marker, dict)
            and type(marker.get("revision")) is int
            and type(marker.get("event")) is int
            and marker == {"revision": version, "event": cut}
        ):
            return "copy", cut
    return "unknown", None


class Activity:
    """Keep local model requests and explicitly closed pauses off the billing ledger."""

    def __init__(self, db, run_id, config):
        self.kind, self.cut = _boundary(db, run_id, config)
        self.clock = RunClock()
        self.previous = self.paused = None
        self.pause_seconds = 0
        self.calls = 0

    def read(self, db, recent, truncated):
        if truncated:
            count, calls, self.calls = db.execute(
                """SELECT COUNT(*), SUM(kind='model_request'),
                SUM(kind='model_request' AND id>?) FROM events""",
                (self.cut or 0,),
            ).fetchone()
            states = db.execute(
                """SELECT id,time,kind,data FROM events
                   WHERE kind IN ('setup','start','state','brief','brief_status') ORDER BY id"""
            ).fetchall()
            return count, calls, states
        calls = sum(e["kind"] == "model_request" for e in recent)
        self.calls = sum(e["kind"] == "model_request" and e["id"] > (self.cut or 0) for e in recent)
        return len(recent), calls, reversed(recent)

    def observe(self, event):
        if self.cut is None or event["id"] <= self.cut:
            return
        self.clock.observe(event)
        if event["kind"] != "state":
            return
        try:
            state = json.loads(event["data"])["state"]
            stamp = datetime.fromisoformat(event["time"].replace("Z", "+00:00"))
            if not stamp.tzinfo or (self.previous and stamp < self.previous):
                self.clock.valid = False
                return
            if state == "paused":
                self.paused = self.paused or stamp
            elif state == "running":
                if self.paused:
                    self.pause_seconds += (stamp - self.paused).total_seconds()
                self.paused = None
            elif state != "starting":
                self.paused = None
            self.previous = stamp
        except (TypeError, AttributeError, KeyError, ValueError):
            self.clock.valid = False

    def snapshot(self, state, complete):
        if not complete or self.cut is None:
            return dict(origin="unknown")
        clock = self.clock.snapshot(state)
        return dict(
            origin=self.kind,
            through_event=self.cut,
            model_calls=self.calls,
            clock=clock,
            resumed_pause_ms=round(self.pause_seconds * 1000) if clock else None,
        )
