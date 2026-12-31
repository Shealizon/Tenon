"""Read-only aggregation of synthetic evidence. No workspace or launch."""

import unittest
from pathlib import Path
from unittest.mock import patch
from tenon_runtime import delivery_tools as tools, preset_audit as sandbox


class Inventory(unittest.TestCase):
    def test_saved_records_report_independent_capabilities(self):
        goals, rows, records = {}, [], {}
        for g, axs in (("a", ["Classical.choice"]), ("b", ["extra"]), ("c", ["sorryAx"]), ("d", [])):
            ref = "w#" + g
            goals[g] = dict(proof=ref, statement=g)
            rows.append(dict(goal=g, statement=g, status="proved", evidence=dict(proof=ref, decl=g)))
            records[ref] = dict(
                decl=g,
                node=g,
                passed=True,
                axioms=axs,
                calls=[],
                git_commit="v",
                created_at="now",
            )
        data = dict(fingerprint="identity", items=rows)
        root = Path("dummy")
        with (
            patch.object(tools, "_project", return_value=(root, {}, data, goals, {"w": root})),
            patch.object(tools, "_file", return_value=data),
            patch.object(tools, "proof_calls", return_value=records),
            patch.object(sandbox, "_isolated", side_effect=AssertionError),
            patch.object(sandbox, "path_backend", return_value=None),
        ):
            result = tools.axiom_audit(root, "example")
            self.assertEqual(result["inventory_source"], "saved")
            self.assertEqual(result["path_capabilities"], dict(saved="validate_on_read", live=None))
            self.assertEqual((result["total"], result["flagged"]), (4, 2))
            a, b, c, d = result["items"]
            self.assertEqual(a["standard"], ["Classical.choice"])
            self.assertEqual(b["custom"], ["extra"])
            self.assertTrue(c["sorry"])
            self.assertFalse(d["paths"])
            rows[0]["evidence"]["decl"] = "stale"
            with self.assertRaises(tools.RunError):
                tools.axiom_audit(root, "example")
