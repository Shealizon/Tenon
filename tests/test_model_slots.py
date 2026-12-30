"""Model leases shared between proof workers and interactive requests."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Event
import time
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from tenon import host_resources

from tenon_runtime.runtime import Agents, Control, Halt
from tenon_runtime.slots import model_slot, SlotsChanged
from tenon_runtime.state import Journal, RunError


class ModelSlotsTests(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.home = Path(folder.name).resolve()
        # This suite deliberately holds all eight *workspace* tickets.
        # Give it a private host queue (including the crash-test child).
        if host_resources.ENABLED:
            self.enterContext(patch.dict(os.environ, HOME=str(self.home)))
            self.enterContext(
                patch.object(
                    host_resources,
                    "_sample",
                    return_value=dict(
                        memory=24 << 30,
                        files=90000,
                        total=120000,
                        nodes=100000,
                        node_total=150000,
                        pressure=1,
                    ),
                )
            )
            self.assertEqual(host_resources._root().parent.parent.parent, self.home)
            host_resources.status(dict(lean=0, model=8, revision="initial"))
        self.leases = self.home / ".model-slots"
        self.db = Journal.new(self.home)
        config = dict(owner="llm", max_agents=1, max_turns=60)
        self.db.init(SimpleNamespace(goal="test"), "source", config)
        self.agents = Agents(self.db, None, config)
        self.addCleanup(self.agents.close)

    def waiting(self, count):
        for _ in range(300):
            if len(list(self.leases.glob("*.wait"))) == count:
                return
            time.sleep(0.01)
        self.fail("queue was not updated")

    def test_pilot_gets_first_free_slot_without_preemption(self):
        order = []

        def proof():
            with self.agents._slot("manager", "root", 0, False):
                order.append("manager")

        def assistant(role):
            with model_slot(self.home, role, limit=1):
                order.append(role)

        with ThreadPoolExecutor(max_workers=4) as pool:
            with model_slot(self.home, "prover", limit=1):
                a = pool.submit(assistant, "curator")
                self.waiting(1)
                b = pool.submit(proof)
                self.waiting(2)
                c = pool.submit(assistant, "pilot")
                self.waiting(3)
                self.assertFalse(order)
                # A one-slot queue must not idle another project's spare slots.
                d = pool.submit(assistant_wide, self.home)
                d.result(2)
            for pending in (a, b, c):
                pending.result(3)
        self.assertEqual(order, ["pilot", "manager", "curator"])
        self.assertFalse(self.agents.active)
        self.waiting(0)

    def test_shared_limit_and_prompt_pause(self):
        self.agents.control = Control(self.db)

        def proof():
            with self.agents._slot("prover:q", "q", 1, False):
                self.fail("paused request admitted")

        with ThreadPoolExecutor(max_workers=2) as pool, ExitStack() as leases:
            for index, role in enumerate(("owner", "manager", "prover", "curator") * 2):
                self.assertEqual(leases.enter_context(model_slot(self.home, role, limit=8)), index)
            cancel = Event()
            waiter = pool.submit(assistant_wide, self.home, cancel.is_set)
            pending = pool.submit(proof)
            self.waiting(2)
            self.agents.control.signal.set()
            with self.assertRaises(Halt):
                pending.result(2)
            cancel.set()
            with self.assertRaises(RunError):
                waiter.result(2)
            self.assertFalse(self.agents.active)
            self.waiting(0)

    def test_drain_after_lease_before_debit(self):
        with model_slot(self.home, "manager"):
            self.db.control("drain")
            with self.assertRaises(Halt):
                self.db.begin_turn("manager", "plan")
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='model_request'"))
        self.assertEqual(self.db.info()["config"].get("charged_turns", 0), 0)

    def test_shrink_after_lease_before_debit(self):
        with model_slot(self.home, "manager", limit=8), model_slot(self.home, "prover", limit=8) as slot:
            with self.assertRaises(SlotsChanged) as caught:
                self.db.begin_turn("prover:q", "q", slot_index=slot)
            self.assertEqual(caught.exception.limit, 1)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='model_request'"))
        self.assertEqual(self.db.info()["config"].get("charged_turns", 0), 0)

    def test_queue_resize_preserves_ticket(self):
        limit = 1

        def waiting():
            with model_slot(self.home, "manager", limit=lambda: limit) as index:
                return index

        with ThreadPoolExecutor(max_workers=1) as pool, model_slot(self.home, "owner", limit=1):
            future = pool.submit(waiting)
            self.waiting(1)
            self.assertFalse(future.done())
            limit = 8
            self.assertEqual(future.result(2), 1)
            self.waiting(0)

    def test_low_slot_waits_for_high_slot_to_drain(self):
        self.db.begin_turn("manager", "plan")
        with self.assertRaises(SlotsChanged):
            self.db.begin_turn("prover:q", "q", slot_index=0)
        self.assertEqual(self.db.info()["config"]["charged_turns"], 1)
        self.db.end_turn("manager", 42, True)
        self.db.begin_turn("prover:q", "q", slot_index=0)
        self.assertEqual(self.db.info()["config"]["charged_turns"], 2)

    def test_other_process_crash_does_not_leave_a_lease_or_waiter(self):
        code = """
import sys
from pathlib import Path
from tenon_runtime.slots import model_slot
home = Path(sys.argv[1])
with model_slot(home, 'manager', limit=1):
    with model_slot(home, 'pilot', limit=1):
        raise AssertionError('overbooked')
"""
        with subprocess.Popen([sys.executable, "-B", "-c", code, str(self.home)]) as process:
            try:
                self.waiting(1)
                with self.assertRaises(RunError):
                    until = time.monotonic() + 0.3
                    with model_slot(
                        self.home, "prover", limit=1, cancelled=lambda: time.monotonic() >= until
                    ):
                        self.fail("reservation bypassed")
            finally:
                process.terminate()
        with model_slot(self.home, "prover", limit=1):
            self.waiting(0)


def assistant_wide(home, cancelled=None):
    with model_slot(home, "pilot", limit=8, cancelled=cancelled):
        pass
