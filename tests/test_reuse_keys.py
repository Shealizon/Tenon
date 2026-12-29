"""Read-only matching using synthetic declarations and evidence stubs."""
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
import unittest

from tenon_runtime import preset_hints as hints
from tenon_runtime.scope import matching_statements


def header(name, args, result):
    return f"theorem S.{name} {args} : {result} := by\n  exact SECRET\n"


class SearchKeys(unittest.TestCase):
    def test_compare_lexical_keys(self):
        def key(params, end):
            return hints.local_signature(header("k", params, end), "S.k")

        wanted = key("(a b : Nat)", "a ≤ b")
        self.assertEqual(hints.local_rank(wanted, wanted), 0)
        self.assertEqual(hints.local_rank(wanted, key("(x : Nat) (y : Nat)", "x ≤ y")), 1)
        self.assertEqual(hints.local_rank(wanted, key("(α β : Nat)", "α <= β")), 2)
        for params, result in [
            ("(x x : Nat)", "x ≤ x"), ("(a b : Int)", "a ≤ b"),
            ("(a b : Nat) (h : True)", "a ≤ b"), ("(a b : Nat)", "b ≤ a"),
            ("(a b : Nat)", "a < b"), ("{a b : Nat}", "a ≤ b"),
        ]:
            self.assertIsNone(hints.local_rank(wanted, key(params, result)))
        self.assertIsNone(key("(n : Nat)", "let m := n; m = n"))
        self.assertIsNone(hints.local_signature(header("z", "", "True"), "Other.z"))
        self.assertNotIn("SECRET", str(wanted))

    def test_preset_rank_keeps_weak_leads_distinct(self):
        def keys(args, result):
            return hints._keys(hints._shape("theorem S.k " + args + " : " + result))

        wanted = keys("(x y : Nat)", "x ≤ y")
        self.assertEqual(hints._rank(wanted, keys("(i : Nat) (j : Nat)", "i ≤ j")), 1)
        self.assertEqual(hints._rank(wanted, keys("(i : Nat) (j : Nat)", "i <= j")), 3)
        self.assertIsNone(hints._rank(wanted, keys("(i : Nat) (j : Nat)", "i < j")))
        self.assertIsNone(hints._rank(wanted, keys("(x y : Int)", "x ≤ y")))
        self.assertIsNone(hints._rank(wanted, keys("(y x : Nat)", "x ≤ y")))
        self.assertEqual(hints._rank(wanted, keys("(i j : Nat) (h : True)", "i ≤ j")), 2)
        self.assertEqual(hints._rank(wanted, keys("(h : x > 0) (x y : Nat)", "x ≤ y")), 3)

    def test_scoped_ranking_rechecks_dependencies_and_source(self):
        with TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            target = dict(workspace="s", decl="S.t", header=header("t", "(x y : Nat)", "x ≤ y"))
            trace = ["weak", "rename", "alias", "exact", "fail"]
            cfg = dict(prior_proofs={"s#" + k: "S." + k for k in trace})
            nodes = {k: NS(lean_decl_name="S." + k, kind="theorem", lean_file=k + ".lean",
                           header_hash=k) for k in trace}
            for k in trace:
                args, result = "(i : Nat) (j : Nat)", "i ≤ j"
                if k == "weak":
                    result = "i <= j"
                if k in ("exact", "fail"):
                    args, result = "(x y : Nat)", "x ≤ y"
                (root / nodes[k].lean_file).write_text(header(k, args, result))
            readiness = {k: "done" for k in trace}
            readiness["fail"] = "unverified"
            workspace = NS(nodes=nodes, states={k: NS(status="fully_verified") for k in trace},
                           readiness=lambda k, **_: [readiness[k]], closure=lambda k: [k, "excluded"])
            plan = NS(projects={"s": workspace}, states={"t": "prove"}, validation="lean", retired=set())
            source = NS(targets={"t": target}, statement_shapes={}, checked_modules=lambda *a, **k: {},
                        _workspace=lambda _: root)

            def find():
                return matching_statements(source, "t", cfg, plan)
            self.assertEqual(list(find()), ["s#exact", "s#rename", "s#alias"])
            views = []
            self.assertEqual(matching_statements(source, "t", cfg, plan, interfaces=views), find())
            self.assertEqual([v["header"].split()[1] for v in views], ["S.exact", "S.rename", "S.alias"])
            self.assertEqual([v["match"] for v in views], ["签名文本相同", "参数改名候选", "参数改名候选"])
            self.assertNotIn("SECRET", str(views))
            self.assertNotIn("S.fail", str(views))
            readiness["exact"] = "stale"
            self.assertEqual(list(find()), ["s#rename", "s#alias", "s#weak"])
            (root / "alias.lean").write_text(header("alias", "(x : Nat)", "False"))
            self.assertNotIn("s#alias", find())
            cfg.update(revision_contract=dict(sources=[dict(mode="exclude", proof="s#excluded")]))
            self.assertEqual(find(), {})
            self.assertNotIn("SECRET", str(source.statement_shapes))

    def test_long_heads_keep_hidden_middle(self):
        expr = "n + " * 1600 + "n = n"
        def key(result):
            return hints.local_signature(header("k", "(n : Nat)", result), "S.k")
        self.assertEqual(hints.local_rank(key(expr), key(expr)), 0)
        self.assertIsNone(hints.local_rank(key(expr), key(expr[:3100] + "0 + " + expr[3100:])))
        self.assertLess(len(str(key(expr))), 300)
        for _ in range(2):
            view = {}
            hints.local_signature(header("k", "(n : Nat)", expr), "S.k", preview=view)
            self.assertTrue(view["truncated"])
            self.assertEqual(len(view["header"]), 600)
            self.assertNotIn("SECRET", str(view))

    def test_sequential_catalogue_and_validation(self):
        import os
        from unittest.mock import patch
        from tenon.store import digest
        from tenon_runtime.monitor_library import _stamp

        with TemporaryDirectory() as folder, patch.object(hints, "_parse", wraps=hints._parse) as parse:
            rows = []
            for i in range(105):
                path = Path(folder).resolve() / f"A{i}.lean"
                path.write_text(header(f"a{i}", "(x y : Nat)", "x = y"))
                rows.append((path, digest(path.read_bytes())))
            for _ in range(3):
                for path, expected in rows:
                    self.assertNotIn("SECRET", str(hints._interfaces(path, _stamp(path), expected)))
            self.assertEqual(parse.call_count, len(rows))
            path, expected = rows[-1]
            stat = path.stat()
            path.write_text(path.read_text().replace("x = y", "x = x"))
            os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
            with self.assertRaises(ValueError):
                hints._interfaces(path, _stamp(path), expected)
            with patch.object(hints.sys, "platform", "win32"):
                with self.assertRaises(ValueError):
                    hints._interfaces(path, _stamp(path), expected)

    def test_oversized_scan_does_not_evict_hot_prefix(self):
        from unittest.mock import patch
        from tenon.store import digest
        from tenon_runtime.monitor_library import _stamp

        with TemporaryDirectory() as folder, patch.object(hints, "_parse", wraps=hints._parse) as parse:
            paths = [Path(folder).resolve() / f"B{i}.lean" for i in range(4)]
            for i, path in enumerate(paths):
                path.write_text(header(f"b{i}", "(x : Nat)", "x = x"))
            for _ in range(2):
                budget = 4
                for path in paths:
                    data = hints._interfaces(path, _stamp(path), digest(path.read_bytes()), allowance=budget)
                    budget -= len(data) + 1
            self.assertEqual(parse.call_count, 6)
            self.assertLessEqual(hints._index_size, hints._INDEX_LIMIT)
            self.assertEqual(hints._index_size, sum(1 + len(x) for x in hints._index.values()))
