"""Read-only search and declaration previews on disposable source files."""

from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event
import unittest
from unittest.mock import patch

from tenon_runtime.lean import LeanError, LeanTools, _files


class SearchPresets(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.write("lakefile.toml", 'name = "Test"\n')
        self.lean = LeanTools()
        self.addCleanup(self.lean.close)

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(text.encode())
        return path

    def test_batch_limits_order_literal_search_and_crlf(self):
        self.write("A.lean", "-- [0]+\r\n-- [0]+\r\n-- [0]+\r\ndef α := 0\r\ndef β := α\n")
        self.write("B.lean", "def z := 3\n")
        terms = ["[0]+", "z", "α", "(none)", "α"]
        with patch("tenon_runtime.lean._files", wraps=_files) as walk:
            result = self.lean.search(self.root, queries=terms, limit=2)
        self.assertEqual(walk.call_count, 1)
        self.assertTrue(result["truncated"])
        self.assertEqual([r["query"] for r in result["results"]], terms)
        for row in result["results"]:
            old = self.lean.search(self.root, row["query"], limit=2)
            self.assertEqual(row["matches"], old["matches"])
            self.assertEqual(row["truncated"], old["truncated"])
        self.assertEqual([r["truncated"] for r in result["results"]], [True, False, False, False, False])
        self.assertEqual([m["line"] for m in result["results"][2]["matches"]], [4, 5])

    def test_declaration_ranking_namespace_and_fallback(self):
        self.write(
            "A.lean",
            """-- def N.square (n : Nat) := n
def N.squareMap := 1
def N.squareOther := 2
def NN.square := 3
-- missing_name occurs here
""",
        )
        self.write(
            "Z.lean",
            """namespace N
@[simp]
def square
  (n : Nat := 2) : Nat :=
  n * n
end N""",
        )
        result = self.lean.search(
            self.root, queries=["N.square", "missing_name", "nothing"], view="declarations", limit=1
        )
        name, fallback, unknown = result["results"]
        self.assertEqual(name["view"], "declarations")
        self.assertTrue(name["truncated"])
        (hit,) = name["matches"]
        self.assertEqual(hit["name"], "N.square")
        self.assertEqual((hit["module"], hit["line"], hit["end"]), ("Z", 2, 5))
        self.assertEqual(hit["signature"], "@[simp]\ndef square\n  (n : Nat := 2) : Nat")
        self.assertEqual(fallback["view"], "text")
        self.assertEqual(fallback["matches"][0]["line"], 5)
        self.assertEqual(unknown["matches"], [])
        self.assertFalse(unknown["truncated"])

    def test_module_is_a_component_prefix_and_never_a_path(self):
        for f in ("N.lean", "N/A.lean", "N/A/B.lean", "N/AB.lean", "NB.lean"):
            self.write(f, "-- needle")
        self.write("N/A/nested/lakefile.toml", "")
        self.write("N/A/nested/Skip.lean", "-- needle")
        (self.root / "N/A/Link.lean").symlink_to(self.root / "NB.lean")
        for prefix, count in [("", 5), ("N", 4), ("N.A", 2), ("N.A.B", 1), ("M", 0)]:
            hits = self.lean.search(self.root, "needle", module=prefix)
            self.assertEqual(len(hits["matches"]), count)
        for bad in ("../N", "N..A", "N/A", ".lake", "N\n#eval", False):
            with self.subTest(module=bad), self.assertRaises(LeanError):
                self.lean.search(self.root, "needle", module=bad)

    def test_source_follows_only_visible_definitions_to_given_depth(self):
        self.write("Base.lean", "namespace P\ndef x := 7\nprivate def secret := 1\nend P")
        self.write("Step.lean", "import Base\nnamespace P\ndef z := x + x\nend P")
        self.write("Unrelated.lean", "def P.unknown := 0")
        self.write("Bridge.lean", "public import Step")
        self.write("Main.lean", "import Bridge\nopen P\ndef result := z + z + unknown + secret")
        with patch.object(self.lean, "_document", side_effect=AssertionError("unexpected LSP call")):
            for depth in range(4):
                res = self.lean.definition(self.root, "result", mode="source", depth=depth)
                self.assertNotIn("ok", res)
                self.assertFalse(res["truncated"])
                self.assertIn("z + z", res["matches"][0]["code"])
                self.assertEqual(
                    [(d["name"], d["depth"]) for d in res["definitions"]], [("P.z", 1), ("P.x", 2)][:depth]
                )

    def test_source_changed_and_missing_are_not_checked_types(self):
        for n in [1, 2]:
            self.write("Core.lean", f"def X.answer := {n}\n-- def hidden := 1")
            info = self.lean.definition(self.root, "X.answer", mode="source", library="project")
            self.assertEqual(info["matches"][0]["code"], f"def X.answer := {n}")
        self.assertFalse(
            self.lean.definition(self.root, "hidden", mode="source", library="project")["matches"]
        )
        self.assertFalse(
            self.lean.definition(self.root, "Y.answer", mode="source", library="project")["matches"]
        )

    def test_unimported_type_lookup_keeps_separate_source_candidate(self):
        self.write("N.lean", "namespace N\ndef value := 4\nend N")
        failed = dict(ok=False, diagnostics=[dict(line=1, severity="error")])
        with patch.object(self.lean, "_document", return_value=(failed, [])):
            result = self.lean.definition(self.root, "N.value", library="project")
        self.assertFalse(result["ok"])
        self.assertIsNone(result["type"])
        self.assertEqual(
            result["matches"], [dict(file="N.lean", library="project", line=2, text="def value := 4")]
        )

    def test_recursive_source_limits_and_shared_dependencies(self):
        self.write(
            "Bundle.lean",
            "".join(f"def item{i} := {i}\n" for i in range(15))
            + "def full := "
            + " + ".join(f"item{i}" for i in range(15)),
        )
        result = self.lean.definition(self.root, "full", mode="source", library="project", depth=3)
        self.assertTrue(result["truncated"])
        self.assertEqual(len(result["definitions"]), 12)

    def test_source_does_not_follow_import_symlinks(self):
        self.write("Main.lean", "import Other\ndef answer := other")
        secret = self.write(".private/Private.lean", "def other := 4")
        (self.root / "Other.lean").symlink_to(secret)
        info = self.lean.definition(self.root, "answer", mode="source", depth=2, library="project")
        self.assertFalse(info["definitions"])

    def test_large_literal_file_streamed_and_unindexed_module_reported(self):
        with patch("tenon_runtime.lean._PARSE_LIMIT", 48):
            self.write("Big.lean", "-- x\n" * 100 + "def late := 1")
            info = self.lean.search(self.root, "late")
            self.assertEqual(info["matches"][0]["line"], 101)
            self.assertFalse(info["truncated"])
            source = self.lean.definition(self.root, "late", mode="source", library="project")
            self.assertTrue(source["truncated"])
            self.assertFalse(source["matches"])

    def test_input_and_cancel(self):
        for bad in (
            dict(),
            dict(query="a", queries=["b"]),
            dict(queries=[]),
            dict(queries=["a"] * 13),
            dict(queries=[None]),
            dict(queries=["a", ""]),
            dict(query="x", view="all"),
            dict(query="a\nb"),
            dict(query="x", limit=True),
            dict(query="a", limit=101),
        ):
            with self.subTest(args=bad), self.assertRaises(LeanError):
                self.lean.search(self.root, **bad)
        for mode, depth in [("type", 1), ("body", 0), ("source", 4), ("source", True)]:
            with self.subTest(mode=mode, depth=depth), self.assertRaises(LeanError):
                self.lean.definition(self.root, "X", mode=mode, depth=depth)
        stop = Event()
        self.lean.cancel = stop
        stop.set()
        with self.assertRaisesRegex(LeanError, "cancelled"):
            self.lean.search(self.root, queries=["a", "b"])
