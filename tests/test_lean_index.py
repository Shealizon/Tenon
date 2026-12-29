"""Source-only LeanBlock tests. All fixtures are in memory; no Lake or Lean."""

from copy import deepcopy
import json
import unittest

from tenon_runtime.lean_index import parse_module, resolve_refs


def module(name, text, index=None, ws="main"):
    return [
        dict(
            b,
            module=name,
            workspace=ws,
            file=name.replace(".", "/") + ".lean",
            id=ws + "/" + name + "#" + b["name"],
        )
        for b in parse_module(name, text, index or {})
    ]


def links(block):
    return [(r["token"], r["id"]) for r in block["refs"]]


class LeanIndexTests(unittest.TestCase):
    def test_declarations_scopes_and_multiline_bodies(self):
        blocks = module(
            "M",
            """namespace A.B
local notation "X" => Nat
section
local notation "X" => Bool
/-- A doc comment with /- nesting -/
theorem ghost : False := by sorry
-/
@[simp]
private lemma localFact (x : X) : x = x := by
  -- def hidden := True
  rfl

end
abbrev Outer := X
structure Pair where
  n : Outer
  m : Outer
end A.B
inductive Color
  | red | blue
local instance something : Inhabited Color := ⟨.red⟩
example : True := by trivial
theorem
  last : True := by
  trivial
""",
        )
        self.assertEqual(
            [b["name"] for b in blocks],
            ["A.B.localFact", "A.B.Outer", "A.B.Pair", "Color", "something", "last"],
        )
        self.assertEqual(
            [b["keyword"] for b in blocks],
            ["lemma", "abbrev", "structure", "inductive", "instance", "theorem"],
        )
        self.assertEqual([b["kind"] for b in blocks], ["theorem"] + ["definition"] * 4 + ["theorem"])
        first, second, pair = blocks[:3]
        self.assertEqual((first["line"], first["end"]), (8, 11))
        self.assertTrue(first["code"].startswith("@[simp]\nprivate lemma"))
        self.assertTrue(first["code"].endswith("\n  rfl"))
        self.assertEqual(first["notation"], ['local notation "X" => Bool'])
        self.assertEqual(second["notation"], ['local notation "X" => Nat'])
        self.assertNotIn("end A.B", pair["code"])
        self.assertEqual(blocks[-1]["code"], "theorem\n  last : True := by\n  trivial")
        resolve_refs(blocks)
        self.assertEqual(links(pair), [("Outer", second["id"])])
        self.assertEqual(links(blocks[-2]), [("Color", blocks[-3]["id"])])

    def test_compiled_private_names_aliases_and_utf16_columns(self):
        source = """namespace A
private def α := 2
theorem main : α = A.α := by
  set_option pp.universes true in
  trace "🎯"; exact proofOf
end A
"""
        lines = source.splitlines()
        private = "_private.Lib.Core.0.A.α"

        def units(s):
            return len(s.encode("utf-16-le")) // 2

        def span(row, word, end):
            left = units(lines[row][: lines[row].index(word)])
            return [row, 0, end, units(lines[end]), row, left, row, left + units(word)]

        def key(mod, name):
            return json.dumps({"c": {"m": mod, "n": name}})

        def usage(row, token):
            return span(row, token, row)[4:] + ["A.main"]

        idx = dict(
            module="Lib.Core",
            version=5,
            decls={private: span(1, "α", 1), "A.main": span(2, "main", 4)},
            references={
                key("Lib.Core", private): dict(usages=[usage(2, "α"), usage(2, "A.α")]),
                key("Lib.Facts", "A.proofOf"): dict(usages=[usage(4, "proofOf")]),
                key("Other", "A.wrongName"): dict(usages=[usage(4, "proofOf")]),
            },
        )
        blocks = module("Lib.Core", "\n".join(lines), idx)
        (proof,) = module("Lib.Facts", "theorem A.proofOf : True := by trivial", ws="lib")
        (wrong,) = module("Other", "theorem A.wrongName : True := by trivial")
        resolve_refs([*blocks, proof, wrong])
        self.assertEqual([b["name"] for b in blocks], ["A.α", "A.main"])
        self.assertEqual(links(blocks[1]), [("α", blocks[0]["id"]), ("proofOf", proof["id"])])
        self.assertEqual(blocks[1]["refs"][0]["aliases"], ["A.α"])
        self.assertIn("set_option", blocks[1]["code"])
        self.assertTrue(blocks[1]["code"].endswith("exact proofOf"))

    def test_absolute_calls_in_generated_wrappers_with_and_without_ilean(self):
        source = """import Base
namespace Test
theorem wrapped (A : Nat) : True := by
  exact @_root_.A.core @_root_.A.lemma1
end Test"""
        lines = source.splitlines()

        def loc(word):
            start = lines[3].index(word)
            return [3, start, 3, start + len(word), "Test.wrapped"]

        index = dict(
            decls={"Test.wrapped": [2, 0, 3, len(lines[3]), 2, 8, 2, 15]},
            references={
                json.dumps({"c": {"m": "Base", "n": "A.core"}}): dict(usages=[loc("_root_.A.core")]),
                json.dumps({"c": {"m": "Base", "n": "A.lemma1"}}): dict(usages=[loc("A.lemma1")]),
            },
        )
        for compiled in (None, index):
            base = module("Base", "theorem A.core : True := trivial\ntheorem A.lemma1 : True := trivial")
            (wrapped,) = module("Test", source, compiled)
            resolve_refs([*base, wrapped])
            self.assertEqual(links(wrapped), [("_root_." + b["name"], b["id"]) for b in base])

    def test_absolute_calls_ignore_opened_and_ambiguous_names(self):
        base = module("Base", "def A.only := 1\ndef A.both := 2\ndef A.unused := 3")
        other = module("Other", "def A.both := 4")
        (use,) = module(
            "Test",
            """import Base
import Other
open A
def use := (_root_.only, _root_.A.both, "x _root_.A.unused") -- _root_.A.unused""",
        )
        resolve_refs([*base, *other, use])
        self.assertFalse(links(use))

    def test_uncompiled_uses_imports_not_guesses(self):
        core = module(
            "Base",
            """namespace A
def value := 42
def both := 1
private def hidden := 1
theorem witness : True := by trivial
end A""",
            ws="lib",
        )
        other = module("Extra", "def B.both := 3\n")
        unrelated = module("Unrelated", "def A.extra := 100\n")
        bridge = module("Bridge", "public import Base\nabbrev D := A.value\n")
        draft = module(
            "Draft",
            """import Bridge
import Extra
namespace Test
open A B
def answer := D + value.field + both + hidden + extra
theorem goal : True := by
  exact witness
end Test
def outside := value
""",
        )
        source = [*core, *other, *unrelated, *bridge, *draft]
        saved = deepcopy(source)
        copied = [dict(b) for b in source]
        resolve_refs(copied)
        self.assertEqual(source, saved)
        self.assertEqual(links(copied[-3]), [("D", bridge[0]["id"]), ("value", core[0]["id"])])
        self.assertEqual(links(copied[-2]), [("witness", core[-1]["id"])])
        self.assertEqual(links(copied[-1]), [])
        self.assertFalse(any(k.startswith("_") for b in copied for k in b))

    def test_uncompiled_hides_comments_strings_binders_and_forward_names(self):
        blocks = module(
            "M",
            """def shadow := 1
def item := 2
def laterUse := later
def word := "not /- a comment -/ shadow item"
theorem t (shadow : Nat) : True := by
  /- item /- item -/ shadow -/
  obtain ⟨item, h⟩ := foo
  exact h -- shadow
def later := shadow
""",
        )
        resolve_refs(blocks)
        self.assertEqual([links(b) for b in blocks[:-1]], [[]] * 5)
        self.assertEqual(links(blocks[-1]), [("shadow", blocks[0]["id"])])

    def test_duplicate_modules_and_stale_metadata(self):
        a = module("Base", "def value := 1", ws="a")
        b = module("Base", "def value := 2", ws="b")
        text = "import Base\ndef use := value"
        local = module("Local", text, ws="a")
        ambiguous = module("Other", text)
        resolve_refs([*a, *b, *local, *ambiguous])
        self.assertEqual(links(local[0]), [("value", a[0]["id"])])
        self.assertEqual(links(ambiguous[0]), [])
        for bad in (
            {"module": "Old"},
            {"decls": []},
            {"decls": {"value": [0, 1]}},
            {"decls": {"value": [0, 0, 0, 9, 0, 4, 0, 9]}},
        ):
            first, second = module("M", "def value := 10\ntheorem good : value = 10 := rfl", bad)
            self.assertEqual(first["code"], "def value := 10")
            resolve_refs([first, second])
            self.assertEqual(links(second), [("value", first["id"])])

    def test_compiled_and_draft_declarations_can_share_a_file(self):
        text = """def X := Nat
section
local notation "X" => Bool
def flag : X := true
end
theorem draft (n : X) : n = n := by
  rfl"""
        partial = {"module": "M", "decls": {"X": [0, 0, 0, 12, 0, 4, 0, 5]}, "references": {}}
        x, flag, draft = module("M", text, partial)
        resolve_refs([x, flag, draft])
        self.assertEqual(links(flag), [])
        self.assertEqual(flag["notation"], ['local notation "X" => Bool'])
        self.assertEqual(links(draft), [("X", x["id"])])
        self.assertEqual(draft["notation"], [])
