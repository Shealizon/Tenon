"""Exercise the kernel evidence ledger with isolated, synthetic receipts."""

import json
import os
import shutil
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from tenon.kernel_gate import attest, evidence, revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.portable import local_file_stat
from tenon.store import Store
from tenon_runtime.monitor_library import _checked_file, _ledger, _stamp
from tenon_runtime.state import RunError


class EvidenceHistoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.store = Store(Path(tmp.name) / "main")
        self.store.root.mkdir()
        self.source = self.store.root / "Main.lean"
        self.source.write_text("theorem Main.t : True := True.intro\n")
        self.store.init(
            Workspace("w", "Main", ".", "t"),
            [Node("t", "theorem", "Main", None, [], "True", "Main.lean", "Main.t", status="fully_verified")],
        )
        self.log = self.store.state / "verifications.jsonl"
        self.audit()

    def audit(self, content="a", passed=True):
        self.store.append(
            "verifications",
            VerificationRecord(
                "t",
                "lean_kernel",
                revision(self.store),
                content,
                passed,
                False,
                [],
                "'Main.t' checked",
                direct_refs=[],
                external_refs={"Lib.t": "hash"},
            ),
        )

    def state(self, store=None):
        store = store or self.store
        return evidence(store, *store.load())["t"]

    def test_append_keeps_kernel_and_review_independent_and_rechecks_source(self):
        self.assertEqual(self.state().review, "待审")
        attest(self.store, {"t": "first"}, True)
        self.assertEqual(self.state().review, "已审")
        self.audit("b")
        self.assertEqual(self.state().review, "需复审")
        attest(self.store, {"t": "second"}, False)
        self.assertEqual(self.state().review, "审查未通过")
        self.source.write_text("theorem Main.t : True := by sorry\n")
        self.assertEqual(self.state().status, "需重新核验")
        with self.assertRaises(ValueError):
            attest(self.store, {"t": "stale"}, True)

    def test_rollback_then_same_length_rewrite_with_original_mtime(self):
        size = self.log.stat().st_size
        self.assertEqual(self.state().status, "fully_verified")
        self.audit(passed=False)
        self.assertEqual(self.state().status, "需重新核验")
        with self.log.open("rb+") as f:
            f.truncate(size)
        self.assertEqual(self.state().status, "fully_verified")
        stamp = self.log.stat()
        self.log.write_bytes(self.log.read_bytes().replace(b"Main.t", b"Main.u"))
        os.utime(self.log, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
        self.assertEqual(self.log.stat().st_size, size)
        self.assertEqual(self.state().status, "需重新核验")

    def test_kernel_and_library_agree_after_stable_appends(self):
        # Windows 3.12 can report different path and handle ctimes after a write.
        for i in range(50):
            passed = bool(i % 2)
            self.audit(str(i), passed)
            self.assertEqual(self.state().status == "fully_verified", passed)
            self.assertIs(_ledger(self.log)[0]["t"]["passed"], passed)

    def replace_open_log(self, other):
        # MoveFileEx cannot overwrite an open target on Windows. Rename the
        # old file first, keeping its handle live during the identity check.
        if os.name == "nt":
            self.log.rename(self.log.with_suffix(".old"))
        other.replace(self.log)

    def test_library_rejects_replaced_path_while_reader_is_open(self):
        other = self.log.with_suffix(".new")
        other.write_bytes(self.log.read_bytes())
        with self.assertRaises(RunError), _checked_file(self.log, _stamp(self.log)) as reader:
            self.replace_open_log(other)
            reader.read()

    def test_append_during_cached_read_rejects_snapshot(self):
        self.assertEqual(self.state().status, "fully_verified")

        def append(path):
            self.audit(passed=False)
            return local_file_stat(path)

        with patch("tenon.kernel_gate.local_file_stat", append), self.assertRaises(ValueError):
            self.state()
        self.assertEqual(self.state().status, "需重新核验")

    def test_corrupt_old_record_is_not_hidden_by_valid_tail(self):
        self.audit()
        self.assertEqual(self.state().status, "fully_verified")
        data = self.log.read_bytes()
        self.log.write_bytes(b"!" + data[1:])
        with self.assertRaises(ValueError):
            self.state()
        self.assertEqual(len(self.store.records("verifications", -1)), 1)

    def test_unterminated_last_line_cannot_be_reused_as_a_prefix(self):
        self.log.write_bytes(self.log.read_bytes().rstrip(b"\n"))
        self.assertEqual(self.state().status, "fully_verified")
        self.audit()
        with self.assertRaises(ValueError):
            self.state()

    def test_mutating_a_result_cannot_change_shared_evidence(self):
        state = self.state()
        state.direct.append("unknown")
        state.external.clear()
        self.assertEqual(self.state().direct, [])
        self.assertEqual(self.state().external, {"Lib.t": "hash"})

    def test_concurrent_readers_with_diverging_workspace_copies(self):
        self.assertEqual(self.state().review, "待审")
        other = Store(shutil.copytree(self.store.root, self.store.root.parent / "stage"))
        attest(other, {"t": "only in stage"}, True)
        self.audit(passed=False)
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(self.state, [self.store, other] * 8))
        self.assertEqual(
            [(s.status, s.review) for s in results], [("需重新核验", "待审"), ("fully_verified", "已审")] * 8
        )

    def test_replacement_during_suffix_decode_rejects_snapshot(self):
        self.state()
        self.audit()
        replacement = self.log.with_suffix(".new")
        replacement.write_bytes(self.log.read_bytes().replace(b"Main.t", b"Main.u"))
        decode = json.loads

        def replace(line):
            if isinstance(line, bytes):
                self.replace_open_log(replacement)
            return decode(line)

        with patch("tenon.kernel_gate.json.loads", side_effect=replace), self.assertRaises(ValueError):
            self.state()
        self.assertEqual(self.state().status, "需重新核验")

    def test_tail_slices_match_full_ledger(self):
        self.audit("b")
        self.audit("c")
        rows = self.store.records("verifications")
        for start, stop in [(-1, None), (-2, None), (-7, None), (-2, -1), (0, 2), (1, None)]:
            self.assertEqual(self.store.records("verifications", start, stop), rows[start:stop])


if __name__ == "__main__":
    unittest.main()
