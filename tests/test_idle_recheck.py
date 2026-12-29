"""No engine launches or runs. Exercise the scheduler on synthetic events and files only."""

from contextlib import contextmanager
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from tenon_runtime import partial_schedule as schedule, partial_sources as sources, proof
from .idle_inputs import IdleInputs


@contextmanager
def example():
    with TemporaryDirectory() as temp, IdleInputs(temp).sandbox() as d:
        try:
            yield d
        finally:
            d.connection.close()


class IdleRecheck(unittest.TestCase):
    def test_updated_hold_never_carries_acceptance(self):
        with example() as d:
            d.held.pop("blocked")
            d.refresh()
            self.assertTrue(d.step())
            (initial,) = d.events("partial_verified")
            marker = initial["schedule"]
            self.assertEqual((marker["callers"], marker["nodes"]), (16, 16))
            original = [(d.state / k).read_bytes() for k in proof.LOGS]
            for value in ("new", "changed", "changed"):
                d.event("state", state="blocked")
                d.event("start")
                d.event("state", state="running")
                d.held.update(blocked=value)
                d.refresh()
                self.assertFalse(d.step())
                self.assertEqual(d.progress[-1]["blocked"][0]["reason"], value)
                self.assertEqual(d.count, 1)
                self.assertEqual(d.events("partial_verified"), [initial])
                self.assertEqual(original, [(d.state / k).read_bytes() for k in proof.LOGS])
            self.assertEqual(
                [x["reason"] for x in d.events("partial_unchanged")],
                ["unbound_hold", "unbound_hold", "identical"],
            )
            self.assertTrue(d.s._skip_delivery)
            self.assertFalse(d.s._partial_reviewed)
            self.assertFalse(d.events("verified") or d.events("accepted"))

    def test_automatic_waits_with_completed_accounting_do_not_repeat_checks(self):
        with example() as d:
            d.config.update(meter=dict(active={}, tokens=1), charged_turns=1)
            self.assertTrue(d.step())
            for n, reason in enumerate(("waiting", "no_action", "prolonged")):
                stalled = reason == "prolonged"
                d.event(
                    "stall_assessed",
                    "system:scheduler",
                    reason=reason,
                    eligible=reason != "waiting",
                    prolonged=stalled,
                )
                if n == 0 or stalled:
                    d.event("delivery_boundary", "system:runtime", staged=False)
                d.event("state", state="blocked" if stalled else "paused")
                d.event("start")
                d.event("state", state="running")
                d.config["charged_turns"] += 1
                d.config["meter"].update(tokens=100 + n, responses=n + 1)
                d.held["blocked"] = "updated " + str(n)
                d.refresh()
                self.assertFalse(d.step())
                self.assertFalse(d.s._skip_delivery)
            self.assertEqual(d.count, 1)
            self.assertEqual(len(d.events("partial_unchanged")), 3)
            self.assertFalse(d.events("accepted") or d.events("verified"))

    def test_non_idle_pauses_and_incomplete_deliveries_recheck(self):
        cases = [
            ("unknown", None),
            ("other_agent", None),
            ("control", None),
            ("budget_exhausted", None),
            ("commission", None),
            ("interrupted", None),
            ("delivery_boundary", dict(staged=True)),
            ("delivery_boundary", dict(staged=False, deferred="Error")),
            ("delivery_export_deferred", None),
        ]
        for kind, values in cases:
            with self.subTest(kind=kind, values=values), example() as d:
                d.step()
                d.event(
                    "stall_assessed",
                    "other" if kind == "other_agent" else "system:scheduler",
                    reason="unknown" if kind == "unknown" else "waiting",
                    eligible=False,
                )
                if kind not in ("unknown", "other_agent", "interrupted"):
                    d.event(kind, "system:runtime", **(values or {}))
                d.event("state", state="interrupted" if kind == "interrupted" else "paused")
                d.event("start")
                d.event("state", state="running")
                self.assertTrue(d.step())

    def test_inputs_and_callbacks_force_new_pass(self):
        def touch(path):
            old = path.stat()
            path.write_bytes(b"Z" + path.read_bytes()[1:])
            os.utime(path, ns=(old.st_atime_ns, old.st_mtime_ns))

        mutations = {
            "source": lambda t: touch(t.w / "k1.lean"),
            "runtime": lambda t: touch(t.tools / "lean"),
            "external artifact": lambda t: touch(t.artifacts / "dep.olean.private"),
            "settings": lambda t: t.config.update(revision=2),
            "budget change": lambda t: t.config.update(budget_version=2),
            "pending usage": lambda t: t.config.update(meter=dict(active={"x": "requested"})),
            "pending api": lambda t: t.config.update(meter=dict(api_pending={"x": 1})),
            "scope": lambda t: t.s.scope.update(selected=1),
            "import map": lambda t: setattr(t.project, "imports", {"public": {"x": 1}}),
            "audit": lambda t: setattr(t.project, "audit_limit", 5),
            "caller": lambda t: t.targets["k1"].update(check="changed"),
            "extended": lambda t: t.project.extended_callers.update(k1="modified"),
            "direction": lambda t: t.goals["k1"].update(children=["k0"]),
            "ordering": lambda t: t.goals["root"]["children"].reverse(),
            "removed hold": lambda t: t.held.pop("blocked"),
            "bound hold": lambda t: t.goals["k0"].update(blocked="now"),
            "changed text": lambda t: t.held.update(statement="different"),
            "archived": lambda t: t.plan.retired.add("free"),
            "detached": lambda t: t.plan.detached.add("free"),
            "refutation": lambda t: t.targets.update(neg=dict(refutes="free")),
            "operation": lambda t: (t.state / "operations.jsonl").write_bytes(b""),
            "lost receipt": lambda t: (t.state / "verifications.jsonl").write_bytes(b""),
            "pending": lambda t: (t.root / proof.PENDING).touch(),
            "unavailable": lambda t: setattr(t.project, "cancel", lambda: True),
            "snapshot": lambda t: next((t.state / "snapshots").iterdir()).unlink(),
        }
        for name, modify in mutations.items():
            with self.subTest(name=name), example() as d:
                d.step()
                modify(d)
                d.refresh()
                self.assertTrue(d.step())
                self.assertEqual(d.count, 2)
                self.assertFalse(d.events("partial_unchanged"))

    def test_stop_restart_manual_and_failed_checks(self):
        cases = [
            ("control", dict(request="pause")),
            ("turn_interrupted", {}),
            ("state", dict(state="paused")),
            ("state", dict(state="interrupted")),
            ("start", {}),
            ("acceptance_started", {}),
            ("tool_started", dict(tool="verify.run")),
            ("partial_started", dict(manual=False)),
        ]
        for kind, kw in cases:
            with self.subTest(kind=kind), example() as d:
                d.step()
                d.event(kind, **kw)
                self.assertTrue(d.step())
        with example() as d:
            d.step()
            d.step(force=True)
            self.assertTrue(d.step())
            self.assertEqual(d.count, 3)
            d.invalid = "error"
            d.held["statement"] = "other"
            d.refresh()
            with self.assertRaises(proof.ProofError):
                d.step()
            d.invalid = None
            self.assertTrue(d.step())
            self.assertEqual(d.count, 5)

    def test_receipt_suffix_incomplete_mixed_or_reordered_never_issues_a_hint(self):
        mutations = {
            "receipt absent": lambda d, r, o, links: r.pop(),
            "order": lambda d, r, o, links: r.reverse(),
            "wrong call": lambda d, r, o, links: r[0].update(call_id="x"),
            "failed": lambda d, r, o, links: r[0].update(passed=False),
            "hole": lambda d, r, o, links: r[0].update(has_sorry=True),
            "stale": lambda d, r, o, links: r[0].update(git_commit="sha256:" + "0" * 64),
            "wrong header": lambda d, r, o, links: r[1].update(output="other"),
            "missing references": lambda d, r, o, links: r[0].update(direct_refs=None),
            "duplicate": lambda d, r, o, links: r[0].update(id=r[1]["id"]),
            "altered snapshot": lambda d, r, o, links: o[1].update(snapshot="0" * 64),
            "wrong kind": lambda d, r, o, links: o[1].update(action_kind="downstream_retry"),
            "missing caller": lambda d, r, o, links: o.pop(),
            "moved": lambda d, r, o, links: o.reverse(),
            "stdin": lambda d, r, o, links: o[1].update(stdin_hash="0" * 64),
            "exit code": lambda d, r, o, links: o[2].update(exit_code=1),
            "wrong receipt": lambda d, r, o, links: links[0].update(id="other"),
            "changed source": lambda d, r, o, links: (d.w / "k0.lean").write_text("-- altered"),
            "changed dependency": lambda d, r, o, links: (d.artifacts / "dep.olean.private").write_bytes(
                b"new"
            ),
            "changed execution": lambda d, r, o, links: d.event("control", request="stop"),
            "altered plan": lambda d, r, o, links: d.project.plan.write_text("other"),
        }
        for name, fn in mutations.items():
            with self.subTest(name=name), example() as d:
                d.invalid = fn
                self.assertTrue(d.step())
                self.assertNotIn("schedule", d.events("partial_verified")[0])

    def test_missing_caller_or_batch_source_blobs_force_fresh_verification(self):
        from tenon.store import Store

        for batch in (False, True):
            with self.subTest(batch=batch), example() as d:

                def coalesced(t, receipts, ops, links):
                    self.selected = ops[1]["stdin_hash"]
                    if batch:
                        self.selected = Store(t.w).blob(b"combined source")
                        for op in ops[1:]:
                            op.update(caller_key=None, caller_batch=self.selected)

                d.invalid = coalesced
                self.assertTrue(d.step())
                self.assertFalse(d.step())
                (d.state / "snapshots" / self.selected).unlink()
                self.assertTrue(d.step())
                self.assertEqual(d.count, 2)

    def test_old_or_tampered_records_and_same_size_edits_recheck(self):
        for target in ("marker", "original", "issued", "verified", "control"):
            with self.subTest(target=target), example() as d:
                self.assertTrue(d.step())
                key = {
                    "marker": "partial_verified",
                    "original": "tool_call",
                    "issued": "tool_started",
                    "verified": "partial_verified",
                    "control": "partial_started",
                }[target]
                row = d.events(key)[0]
                if target == "marker":
                    row.pop("schedule")
                elif target == "verified":
                    row["schedule"]["key"] = "0" * 64
                elif target == "control":
                    row.update(manual=True)
                else:
                    row["call_id"] = "1" * 24
                d.connection.execute("UPDATE events SET data=? WHERE kind=?", (json.dumps(row), key))
                self.assertTrue(d.step())
                self.assertEqual(d.count, 2)

    def test_untrusted_files_environment_and_paths_disable_shortcut(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            content = root / "dir"
            content.mkdir()
            f = content / "dep.olean"
            f.write_bytes(b"111")
            previous = sources.inventory([content], [], content=True)
            ts = f.stat().st_mtime_ns
            f.write_bytes(b"222")
            os.utime(f, ns=(ts, ts))
            changed = sources.inventory([content], [], content=True)
            self.assertNotEqual(previous[1], changed[1])
            with self.assertRaises(ValueError):
                sources.inventory([content], [], content=True, cancel=lambda: True)
            foreign = root / "escape"
            foreign.touch()
            (content / "external").symlink_to(foreign)
            with self.assertRaises(ValueError):
                sources.inventory([content], [], content=True)
        with example() as d:
            self.assertTrue(d.step())
            with patch.dict(os.environ, {"LC_ALL": "C"}):
                self.assertTrue(d.step())
            with patch.object(sources, "inventory", side_effect=OSError("missing")):
                self.assertTrue(d.step())
        with example() as d:
            d.project.workspaces.append("other")
            self.assertIsNone(schedule._boundary(d.s))

    def test_no_skip_with_ready_work_or_non_leaf(self):
        with example() as d:
            d.step()
            d.project.check = lambda: dict(ready=[dict(id="x")], blocked=[])
            self.assertTrue(d.step())
        with example() as d:
            d.held["children"] = ["k0"]
            d.refresh()
            d.step()
            d.held["blocked"] = "next"
            d.refresh()
            self.assertTrue(d.step())
        with example() as d:
            d.held.pop("blocked")
            d.held.update(proof="w#free")
            self.assertIsNone(schedule.prepare(d.s, None)[0])

    def test_small_or_fast_checks_do_not_hash_a_toolchain(self):
        with TemporaryDirectory() as tmp, IdleInputs(tmp, size=2).sandbox() as tiny:
            with patch.object(sources, "inventory", side_effect=AssertionError("expensive scan")):
                self.assertTrue(tiny.step())
                tiny.held["blocked"] = "different"
                tiny.refresh()
                self.assertTrue(tiny.step())
            tiny.connection.close()
        with example() as d:
            d.audit = lambda t: None
            self.assertTrue(d.step())
            self.assertNotIn("schedule", d.events("partial_verified")[0])
