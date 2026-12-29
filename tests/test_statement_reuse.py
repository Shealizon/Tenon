"""Offline dispatch and draft checks with local synthetic kernel receipts."""

from pathlib import Path
import os
from tempfile import TemporaryDirectory
import json
import sqlite3
import unittest
from unittest.mock import patch

from tenon.kernel_gate import revision
from tenon.models import Node, VerificationRecord, Workspace
from tenon.store import Store
from tenon_runtime.declarations import extend_target, module_nodes, new_block, render
from tenon_runtime.proof import ProofError, ProofProject
from tenon_runtime.protocol import new_input
from tenon_runtime.runtime import Supervisor
from tenon_runtime.scope import layered_frontier, manager_context, matching_statements
from tenon_runtime.session import DispatchWait, DraftChanged
from tenon_runtime.state import Journal, RunError, encode


def claim(key, imports="Init"):
    return dict(
        workspace="main",
        file=f"Main/{key}.lean",
        decl=f"Main.{key}",
        header=f"import {imports}\ntheorem Main.{key} (n : Nat) : n = n := by",
    )


class StatementReuseTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = db = Journal.new(Path(tmp.name).resolve())
        source = new_input(db.path / "input", "root", None, None, "leanprover/lean4:v4.35.0")
        self.p = p = ProofProject.prepare(source, db.project)
        self.store = Store(p.root / "main")
        db.init(
            p,
            source,
            dict(
                management="layered",
                max_agents=2,
                max_turns=12,
                attempts=2,
                codex="disabled",
                timeout=5,
                lean_timeout=60,
                plan="plan.json",
            ),
        )
        self.sup = Supervisor(db)
        self.sup.project = p
        self.job = dict(goal="problem", agent="prover:problem", instruction="try", workspace="main")

    def audit(self, node, refs=()):
        self.store.append(
            "verifications",
            VerificationRecord(
                node.id,
                "lean_kernel",
                revision(self.store),
                "body",
                True,
                False,
                [],
                f"'{node.lean_decl_name}' checked",
                direct_refs=list(refs),
            ),
        )

    def seed(self, *, bind=False):
        store = self.store
        target = claim("seed")
        path = store.root / target["file"]
        path.parent.mkdir(exist_ok=True)
        path.write_text(target["header"] + "\n  rfl\n", encoding="utf-8")
        node = Node(
            "seed",
            "theorem",
            "seed",
            None,
            [],
            "seed",
            target["file"],
            target["decl"],
            header_hash="h",
            status="fully_verified",
        )
        store.init(Workspace("main", "Main", ".", "seed"), [node])
        self.audit(node)
        if bind:
            self.p.load_plan().change("seed", "bind", "main#seed").save()
        return path

    def preset(self, text=None, names="abc"):
        from tenon.kernel_gate import fingerprint
        from tenon.store import digest

        p = self.p
        p.environment = "main"
        path = p.root / "main/Main/Library.lean"
        path.parent.mkdir(exist_ok=True)
        if text is None:
            text = (
                "theorem Main.a (n : Nat) : n = n := by rfl\n"
                "theorem Main.b (m : Nat) : m = m := by rfl\n"
                "theorem Main.c (n : Nat) (h : n > 0) : n = n := by rfl\n"
                "theorem Main.hidden (n : Nat) : n = n := by rfl\n"
            )
        path.write_text(text)
        pin = dict(id="a"*24, version=2, name="suggestions")
        p.imports = dict(
            public={
                "Main." + i: dict(file="Main/Library.lean", header=fingerprint(i), kind="lemma",
                                  statement="root", calls=["Main.b"] if i == "a" and "b" in names else [])
                for i in names
            },
            files={"main/Main/Library.lean": digest(path.read_bytes())},
        )
        p._save()
        cfg = dict(self.db.info()["config"], preset=pin, preset_digest=fingerprint([pin, p.imports]))
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(cfg),))
        return cfg, path

    def test_preset_matches_before_declaration_dispatch_and_after_changed_file(self):
        cfg, path = self.preset()
        p = self.p
        early = manager_context(self.db, p, "problem", reusable=True)["preset_candidates"]
        self.assertTrue(all(r["match"] == "仅相似" and not r["imported"] for r in early))
        p.declare("problem", claim("other", "Main.Library"))
        ctx = manager_context(self.db, p, "problem", reusable=True)
        self.assertNotIn("matching_statements", ctx)
        rows = ctx["preset_candidates"]
        self.assertEqual([r["match"] for r in rows], ["签名文本相同", "参数改名候选", "另需参数或前提"])
        self.assertTrue(all(r["imported"] for r in rows))
        self.assertNotIn("rfl", encode(rows))
        self.assertNotIn("Main.hidden", encode(rows))
        with self.sup._session("manager:problem") as manager:
            job, = manager._assign_batch([self.job], automatic=True)
        event = next(e for e in self.db.events() if e["kind"] == "assigned")
        self.assertEqual(event["data"]["preset_candidates"], ["Main.a", "Main.b", "Main.c"])
        with self.sup._session(job["agent"], job) as worker:
            self.assertEqual(worker.call("task.context")["preset_candidates"], rows)
            stamp, raw = path.stat(), path.read_bytes()
            path.write_bytes(raw.replace(b"rfl", b"bad"))
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            self.assertNotIn("preset_candidates", worker.call("task.context"))
            path.write_bytes(raw)
            self.assertEqual(worker.call("task.context")["preset_candidates"], rows)
        self.assertNotIn("proof", p.load_plan().goals["problem"])

    def test_preset_wrong_pin_missing_file_and_excluded_dependency(self):
        from tenon_runtime.preset_hints import candidates

        cfg, path = self.preset()
        p = self.p
        p.declare("problem", claim("other"))
        plan = p.load_plan()
        def hints(**fields):
            return candidates(p, "problem", dict(cfg, **fields), plan).get("preset_candidates", [])
        self.assertFalse(any(r["imported"] for r in hints()))
        self.assertFalse(hints(preset=dict(cfg["preset"], version=3)))
        self.assertFalse(hints(preset_digest=""))
        self.assertFalse(hints(fixed=["problem"]))
        contract = dict(sources=[dict(mode="exclude", decl="Main.b")])
        self.assertEqual([v["decl"] for v in hints(revision_contract=contract)], ["Main.c"])
        with patch.dict(p.imports["public"]["Main.a"], header="wrong"):
            self.assertFalse(hints())
        path.unlink()
        self.assertFalse(hints())

    def test_preset_header_boundaries_and_hidden_middle(self):
        from tenon_runtime.preset_hints import candidates

        # Only whitespace differs. The name and the assignment are not part of the type.
        def head(size):
            first = "theorem Main.a (n : Nat) : "
            return first + "n".ljust(size - len(first) - 4) + " = n"
        self.p.declare("problem", claim("other", "Main.Library"))
        for size in (599, 600, 601, 641, 4096):
            with self.subTest(size=size):
                header = head(size)
                cfg, _ = self.preset(header + " := by exact BODY_SECRET\n", "a")
                hints = candidates(self.p, "problem", cfg, self.p.load_plan())
                row, = hints["preset_candidates"]
                self.assertEqual(row["match"], "签名文本相同")
                self.assertEqual(len(row["header"]), min(size, 600))
                self.assertNotIn("BODY_SECRET", encode(hints))
                if size > 600:
                    self.assertTrue(row["truncated"])
                    self.assertIn("已截短", row["header"])
                    self.assertTrue(row["header"].endswith(" = n"))
                else:
                    self.assertNotIn("truncated", row)
                    self.assertEqual(row["header"], header)
        for wrong in (head(4096)[:-1] + "0", head(4096).replace(" " * 800, " " * 798 + "+1", 1)):
            cfg, _ = self.preset(wrong + " := by exact BODY_SECRET\n", "a")
            self.assertFalse(candidates(self.p, "problem", cfg, self.p.load_plan()))

    def test_preset_long_signatures_use_real_context_and_response_limits(self):
        from tenon_runtime.protocol import bounded_result, proof_request

        tail = " (n : Nat) : n" + " + 0" * 1100 + " = n"
        text = "".join(f"theorem Main.{i}{tail} := by exact BODY_SECRET\n" for i in "dcba")
        _, path = self.preset(text, "dcba")
        target = claim("other", "Main.Library")
        target["header"] = "import Main.Library\ntheorem Main.other" + tail + " := by"
        self.p.declare("problem", target)
        self.assertNotIn("preset_candidates", manager_context(self.db, self.p, "problem", reusable=False))
        rows = manager_context(self.db, self.p, "problem", reusable=True)["preset_candidates"]
        self.assertEqual([r["decl"] for r in rows], ["Main.a", "Main.b", "Main.c"])
        self.assertTrue(all(r["truncated"] and r["match"] == "签名文本相同" and r["imported"] for r in rows))
        with self.sup._session("manager:problem") as manager:
            job, = manager._assign_batch([self.job], automatic=True)
        event = next(e for e in self.db.events() if e["kind"] == "assigned")
        self.assertEqual(event["data"]["preset_candidates"], [r["decl"] for r in rows])
        with self.sup._session(job["agent"], job) as worker:
            ctx = worker.call("task.context")
            self.assertEqual(ctx["preset_candidates"], rows)
            for native in (False, True):
                prompt, _ = proof_request(ctx, job, "", "", native=native)
                self.assertIn(encode(rows), prompt)
                self.assertNotIn("BODY_SECRET", prompt)
            for extra in ("", "x" * 25000):
                response = bounded_result("task.context", dict(ctx, extra=extra))
                self.assertEqual(response["truncated"], bool(extra))
                self.assertLessEqual(len(encode(response["result"])), 24000)
                self.assertEqual(response["result"]["preset_candidates"], rows)
            stamp, raw = path.stat(), path.read_bytes()
            path.write_bytes(raw.replace(b" = n", b" = 0"))
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            self.assertNotIn("preset_candidates", worker.call("task.context"))
            path.write_bytes(raw)
            self.assertEqual(worker.call("task.context")["preset_candidates"], rows)

    def test_preset_duplicate_private_and_unparseable_names_are_not_fallbacks(self):
        from tenon_runtime.preset_hints import candidates

        sig = " (n : Nat) : n = n"
        clean = "theorem Main.a" + sig + " := by exact BODY_SECRET\n"
        for text in (
            clean * 2, clean + "theorem Main.a" + " " * 700 + ": True := trivial\n",
            "private " + clean, "def Main.a : Nat := 1\n", clean.replace("Main.a", "Other.a"),
            "theorem Main.a : True := by\n  /-\n" + clean + "-/\n  trivial\n",
            "theorem Main.a : ((by exact BODY_SECRET) : Nat) = 0 := rfl\n",
            "theorem Main.a : True\n  | _ => have BODY_SECRET := 0\n",
        ):
            cfg, _ = self.preset(text, "a")
            result = candidates(self.p, "problem", cfg, self.p.load_plan())
            self.assertNotIn("BODY_SECRET", encode(result))
            if text.startswith("theorem Main.a : True := by"):
                self.assertEqual(result["preset_candidates"][0]["header"], "theorem Main.a : True")
            else:
                self.assertFalse(result)

    def test_preset_input_limit_and_cache_are_independent_of_preview(self):
        from tenon.store import digest
        from tenon_runtime.declarations import source_header
        from tenon_runtime.monitor_library import _stamp
        from tenon_runtime.preset_hints import _interfaces, candidates
        from tenon_runtime.tools import validate

        start, end = "theorem Main.a : ", "True := by"
        copies, spaces = divmod(200000 - len(start + end), len("True ∧ "))
        header = start + "True ∧ " * copies + " " * spaces + end
        args = dict(file="Main/A.lean", decl="Main.a", header=header)
        validate("proof.declare", args)
        with self.assertRaises(RunError):
            validate("proof.declare", dict(args, header=header + " "))
        self.assertIsNone(source_header(header, "Main.a"))  # unrelated readers keep their own bound
        cfg, path = self.preset(header + " exact BODY_SECRET\n", "a")
        cached = _interfaces(path, _stamp(path), digest(path.read_bytes()))
        self.assertLess(len(encode(cached)), 1500)
        self.assertNotIn("BODY_SECRET", encode(cached))
        target = dict(workspace="main", file="Main/Z.lean", decl="Main.z", header=header.replace("Main.a", "Main.z"))
        self.p.declare("problem", target)
        row, = candidates(self.p, "problem", cfg, self.p.load_plan())["preset_candidates"]
        self.assertEqual(row["match"], "签名文本相同")
        self.assertTrue(row["truncated"])

    def test_preset_same_qualified_name_in_another_file_is_ambiguous(self):
        from tenon.kernel_gate import fingerprint
        from tenon.store import digest
        from tenon_runtime.preset_hints import candidates

        cfg, path = self.preset()
        self.p.declare("problem", claim("other"))
        extra = path.with_name("Extra.lean")
        for namespace, names in (("Other", ["Main.a", "Main.b", "Main.c"]), ("Main", ["Main.c"])):
            extra.write_text(f"namespace {namespace}\ntheorem b : True := trivial\nend {namespace}\n")
            self.p.imports["files"]["main/Main/Extra.lean"] = digest(extra.read_bytes())
            cfg["preset_digest"] = fingerprint([cfg["preset"], self.p.imports])
            self.p._save()
            rows = candidates(self.p, "problem", cfg, self.p.load_plan())["preset_candidates"]
            self.assertEqual([r["decl"] for r in rows], names)  # a also calls b

        self.preset(path.read_text() + "theorem Main.b : True := trivial\n")
        rows = manager_context(self.db, self.p, "problem", reusable=True)["preset_candidates"]
        self.assertEqual([r["decl"] for r in rows], ["Main.c"])

    def test_preset_glyphs_are_only_leads(self):
        source = "theorem Main.a (n : Nat) : n <= n := by exact BODY_SECRET\n"
        self.preset(source, "a")
        target = claim("other")
        target["header"] = target["header"].replace("n = n", "n ≤ n")
        self.p.declare("problem", target)
        row, = manager_context(self.db, self.p, "problem", reusable=True)["preset_candidates"]
        self.assertEqual(row["match"], "仅相似")
        self.assertNotIn("proof", self.p.load_plan().goals["problem"])

    def test_preset_lambda_headers_are_lexical_candidates_only(self):
        from tenon_runtime.preset_hints import candidates

        tail = " (P : (A.B → A.B → A.B) → Prop) : P (fun (x : A.B) => fun y => x)"
        self.preset("theorem Main.a" + tail + " := by exact BODY_SECRET\n", "a")
        target = claim("other", "Main.Library")
        target["header"] = "import Main.Library\ntheorem Main.other" + tail + " := by"
        self.p.declare("problem", target)
        for found, label in (
            (tail, "签名文本相同"),
            (tail.replace("fun y", "fun\n    y"), "签名文本相同"),
            (tail.replace(" → ", " -> "), "仅相似"),
            (" (h : True)" + tail, "仅相似"),
            (tail.replace("=> x)", "=> y)"), None),
        ):
            with self.subTest(label=label):
                cfg, _ = self.preset("theorem Main.a" + found + " := by exact BODY_SECRET\n", "a")
                hints = candidates(self.p, "problem", cfg, self.p.load_plan())
                self.assertNotIn("BODY_SECRET", encode(hints))
                if label:
                    row, = hints["preset_candidates"]
                    self.assertEqual(row["match"], label)
                    self.assertIn("不保证类型相同", hints["preset_hint"])
                else:
                    self.assertFalse(hints)
        self.assertNotIn("proof", self.p.load_plan().goals["problem"])

    def test_preset_lambda_binders_and_complete_heads(self):
        from tenon_runtime.preset_hints import candidates

        for expression in (
            "fun n => n", "fun _ => 0", "fun x' y => x'", "fun x : My.Space.T => x",
            "fun (x y : Fin n) => x", "fun (f : A.B → C.D) (x : A.B) => f x",
            "fun (x : V ℝ (Fin n)) => (fun t : ℝ => t) 0",
            "fun x => |f x|", "fun α => (fun x => x) α",
        ):
            with self.subTest(expression=expression):
                head = f"theorem Main.a : P ({expression})"
                cfg, _ = self.preset(head + " := by exact BODY_SECRET\n", "a")
                hints = candidates(self.p, "problem", cfg, self.p.load_plan())
                row, = hints["preset_candidates"]
                self.assertEqual(row["match"], "仅相似")  # before the type is fixed
                self.assertEqual(row["header"], head)

    def test_preset_long_lambda_uses_hidden_middle_and_final_result(self):
        from tenon_runtime.preset_hints import candidates

        side = " + 0" * 500
        tail = f" : (fun n : Nat => n{side} + 1{side}) 0 = 1"
        target = claim("out", "Main.Library")
        target["header"] = "import Main.Library\ntheorem Main.out" + tail + " := by"
        self.p.declare("problem", target)
        for found in (tail, tail.replace("+ 1", "+ 2"), tail[:-1] + "0"):
            cfg, _ = self.preset("theorem Main.a" + found + " := by exact BODY_SECRET\n", "a")
            hints = candidates(self.p, "problem", cfg, self.p.load_plan())
            if found != tail:
                self.assertFalse(hints)
                continue
            row, = hints["preset_candidates"]
            self.assertTrue(row["truncated"])
            self.assertLessEqual(len(row["header"]), 600)
            self.assertIn("已截短", row["header"])
            self.assertTrue(row["header"].endswith("0 = 1"))
            self.assertNotIn("BODY_SECRET", encode(row))

    def test_preset_lambda_rejects_ambiguous_arrows_and_incomplete_signatures(self):
        from tenon_runtime.preset_hints import candidates

        valid = "P (fun x => x)"
        for text in (
            "True\n | 0 => BODY_SECRET", "fun | 0 => BODY_SECRET", "fun x => match x with | _ => BODY_SECRET",
            valid + "\n | _ => BODY_SECRET", valid + " => BODY_SECRET", valid + "\n | fun x => BODY_SECRET",
            "P (fun (x : Nat) => by exact BODY_SECRET)", "P (fun x => have h",
            valid + " | fun z => BODY_SECRET", valid + "\n  | _", "fun x => sorryAx True True",
            "P (fun x => let h", "fun x => theorem Fake.a : True", "P (fun x => x) /- BODY_SECRET -/",
            "P (fun x => x) -- BODY_SECRET\n", "P (fun x => \"BODY_SECRET\")", "P (fun x => x",
            "P (fun => x)", "P (fun (x :) => x)", "P (fun x => )", "P (fun x => fun)",
            "P (notfun x => BODY_SECRET)", "P (A.fun x => BODY_SECRET)", "P (fun x, y => x)",
            "P (fun x => x) (a := BODY_SECRET)", "P (fun ⟨x,y⟩ => BODY_SECRET)",
        ):
            with self.subTest(text=text):
                cfg, _ = self.preset("theorem Main.a : " + text + " := hiddenBody\n", "a")
                self.assertFalse(candidates(self.p, "problem", cfg, self.p.load_plan()))
        decl = "theorem Main.a : " + valid + " := by exact BODY_SECRET\n"
        for text in (decl * 2, "private " + decl, decl + "theorem Main.a : fun x =>"):
            cfg, _ = self.preset(text, "a")
            self.assertFalse(candidates(self.p, "problem", cfg, self.p.load_plan()))

    def test_preset_nested_lambda_input_limits(self):
        from tenon_runtime.preset_hints import _BINDER_TOKENS, _TYPE_DEPTH, _shape

        def shape(binders):
            return _shape(f"theorem Main.a : P (fun {binders} => z)")

        for depth in (_TYPE_DEPTH - 1, _TYPE_DEPTH, _TYPE_DEPTH + 1):
            ty = "A " + "(" * depth + "B" + ")" * depth
            for params in (f"z : {ty}", f"(z : {ty})"):
                self.assertEqual(bool(shape(params)), depth <= _TYPE_DEPTH)
        for count in (_BINDER_TOKENS - 1, _BINDER_TOKENS, _BINDER_TOKENS + 1):
            params = "z : A" + " B" * (count - 3)
            self.assertEqual(bool(shape(params)), count <= _BINDER_TOKENS)
        self.assertIsNone(shape("z : A " + "(" * 1000 + "B" + ")" * 1000))

    def test_preset_nested_lambda_binders_and_index_operators(self):
        from tenon_runtime.preset_hints import candidates

        for expr in (
            "fun z : Array (Fin (k + 1)) => z",
            "fun z : A B (C (i + 1)) => z",
            "fun (x y : Foo.Bar (Fin (n+1))) => x",
            "fun (f : (A × B) → C.D) (p : A × B) => f p",
            "fun f : (A -> B) -> (C × D) => f",
            "fun x : M.At (i, (k + 1)) => x",
            "fun x : M.At (i, k, j) => x",
            "fun i : Fin (2 * (k + 1) - 1) => fun x : Fin (k^2) => x",
            "fun (z : A.B\n (C (Nat.succ k))) => z",
        ):
            with self.subTest(expr=expr):
                head = f"theorem Main.a : P ({expr})"
                cfg, _ = self.preset(head + " := by exact BODY_SECRET\n", "a")
                hints = candidates(self.p, "problem", cfg, self.p.load_plan())
                row, = hints["preset_candidates"]
                self.assertEqual(row["header"], head)
                self.assertEqual(row["match"], "仅相似")
                self.assertNotIn("BODY_SECRET", encode(hints))

    def test_preset_nested_lambda_index_inside_clipped_region(self):
        from tenon_runtime.preset_hints import candidates

        pad = "True → " * 65
        tail = f" (k : Nat) : {pad}P (fun z : Array (Fin (k + 1)) => z) → {pad}True"
        target = claim("out", "Main.Library")
        target["header"] = "import Main.Library\ntheorem Main.out" + tail + " := by"
        self.p.declare("problem", target)
        for found, label in (
            (tail, "签名文本相同"),
            (tail.replace("k + 1", "k + 2"), None),
            (tail.replace("k + 1", "1 + k"), None),
            (tail.replace("→", "->"), "仅相似"),
        ):
            cfg, _ = self.preset("theorem Main.a" + found + " := by exact BODY_SECRET\n", "a")
            hints = candidates(self.p, "problem", cfg, self.p.load_plan())
            if label is None:
                self.assertFalse(hints)
                continue
            row, = hints["preset_candidates"]
            self.assertEqual(row["match"], label)
            self.assertTrue(row["truncated"])
            self.assertIn("已截短", row["header"])
            self.assertNotIn("Array", row["header"])
            self.assertLessEqual(len(row["header"]), 600)

    def test_preset_nested_lambda_rejects_unfinished_types_and_other_commands(self):
        from tenon_runtime.preset_hints import candidates

        ty = "Array (Fin (k + 1))"
        binder = f"fun z : {ty} => z"
        bad = (
            "Fin (k + )", "Fin (+ k)", "Fin (k * + 1)", "Fin ()", "A (B (i+1)", "A (B (i+1)))",
            "A (k + 1]", "A ((k,))", "A (,i)", "A (k,,i)", "A (i, ())", "A, B", "A ×", "A → → B",
            "A ->", "A..B (k+1)", "A (B : C)", "A (k + 1)foo", "A «Hidden»", "A [k]", "A _ | x",
            "A (if x then y else z)", "A (by exact BODY_SECRET)", "A (k /- BODY_SECRET -/ + 1)",
            "A (x := BODY_SECRET)", "A (k + 1) where", "A (k + 1) theorem Fake", "A (k + 1) import Fake",
        )
        for expr in (
            *(f"fun z : {part} => z" for part in bad),
            f"fun (z : {ty})other => z", f"fun ⟨x, y⟩ : {ty} => x", f"fun z : {ty} =>", f"fun z : {ty} => by exact BODY_SECRET",
            binder + " | _ => BODY_SECRET", binder + " => BODY_SECRET", binder + "\n | fun x => BODY_SECRET",
        ):
            with self.subTest(expr=expr):
                cfg, _ = self.preset(f"theorem Main.a : P ({expr}) := by exact BODY_SECRET\n", "a")
                self.assertFalse(candidates(self.p, "problem", cfg, self.p.load_plan()))

    def test_preset_nested_lambda_preview_and_tool_bounds(self):
        from tenon_runtime.preset_hints import candidates
        from tenon_runtime.tools import validate

        left = "theorem Main.a : P (fun"
        right = "z : Array (Fin (k + 1)) => z)"
        for length in (599, 600, 601, 641, 200000 - len(" := by")):
            with self.subTest(length=length):
                head = left.ljust(length - len(right)) + right
                args = dict(file="Main/A.lean", decl="Main.a", header=head + " := by")
                validate("proof.declare", args)
                cfg, _ = self.preset(args["header"] + " exact BODY_SECRET\n", "a")
                rows = candidates(self.p, "problem", cfg, self.p.load_plan())["preset_candidates"]
                row, = rows
                self.assertEqual(len(row["header"]), min(600, length))
                self.assertEqual(row.get("truncated", False), length > 600)
                self.assertTrue(row["header"].endswith(right))
                self.assertNotIn("BODY_SECRET", encode(row))
        with self.assertRaises(RunError):
            validate("proof.declare", dict(args, header=args["header"] + " "))

    def test_scoped_history_search_and_reference_exclusions(self):
        p, db = self.p, self.db
        p.declare("problem", claim("other", "Init.Prelude"))
        self.seed()
        cfg = dict(db.info()["config"], prior_proofs={"main#seed": "Main.seed"})
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(cfg),))
        action = dict(task="problem", view="history", query="seed", offset=0)
        with self.sup._session("manager:problem") as manager:
            result = manager._model_call("task.context", **action)
            self.assertEqual(result["candidates"][0]["ref"], "main#seed")
            self.assertNotIn("rfl", encode(result))
            cfg["revision_contract"] = dict(sources=[dict(proof="main#seed", decl="Main.seed", mode="exclude")])
            with db.connect(write=True) as conn:
                conn.execute("UPDATE run SET config=?", (encode(cfg),))
            self.assertFalse(manager._model_call("task.context", **action)["candidates"])
            with self.assertRaisesRegex(RunError, "排除"):
                manager._model_call("plan.bind", task="problem", ref="main#seed")
            with self.assertRaisesRegex(RunError, "排除"):
                manager._authorize(p, "plan.route", "problem", "main", dict(children=["main#seed"]))

    def test_previous_revision_suggested_before_dispatch_and_rechecked_on_use(self):
        p, db = self.p, self.db
        p.declare("problem", claim("other", "Init.Prelude"))
        path = self.seed()
        expected = {"main#seed": "Main.seed"}
        prior = {**expected, **{f"main#x{i}": f"Main.x{i}" for i in range(70)}}
        cfg = dict(db.info()["config"], prior_proofs=prior)
        with db.connect(write=True) as conn:
            conn.execute("UPDATE run SET config=?", (encode(cfg),))
        ctx = manager_context(db, p, "problem", reusable=True)
        self.assertEqual(ctx["matching_statements"], expected)
        self.assertEqual(ctx["prior_proofs"]["main#seed"], "Main.seed")
        self.assertIn("leanblock.use", ctx["reuse_hint"])
        self.assertNotIn("rfl", encode(ctx))
        with self.sup._session("manager:problem") as manager:
            (job,) = manager._assign_batch([self.job], automatic=True)
        event = next(e for e in db.events() if e["kind"] == "assigned")
        self.assertEqual(event["data"]["matching_statements"], expected)
        with self.sup._session(job["agent"], job) as worker:
            self.assertEqual(worker.call("task.context")["matching_statements"], expected)
            saved = worker.call("leanblock.use", decl="Main.seed")
            self.assertIn("import Main.seed\n", saved["text"])
            self.assertNotIn("proof", p.load_plan().goals["problem"])
            path.write_text(path.read_text() + "-- changed\n")
            self.assertNotIn("matching_statements", worker.call("task.context"))
            invalid = worker.call("proof.read")
            self.assertEqual(invalid["unavailable_reuse"], ["Main.seed"])
            self.assertTrue(invalid["stale"])
            self.assertFalse(invalid["text"])
            with self.assertRaises(ProofError):
                worker.call("proof.edit", proof="rfl")
            with self.assertRaises(ProofError):
                worker.call("lean.check")
            restored = worker.call("leanblock.reset", revision=saved["revision"])
            self.assertFalse(restored["reuse"])

    def test_changed_type_exclusion_and_unrelated_workspace_are_not_suggested(self):
        p = self.p
        p.declare("problem", claim("other"))
        self.seed()
        cfg = dict(prior_proofs={"main#seed": "Main.seed"})
        plan = p.load_plan()
        self.assertEqual(matching_statements(p, "problem", cfg, plan), cfg["prior_proofs"])
        src = dict(proof="main#seed", decl="Main.seed", mode="exclude")
        for override in (
            dict(revision_contract=dict(sources=[src])),
            dict(prior_proofs={"elsewhere#seed": "Main.seed"}),
            dict(prior_proofs={"main#seed": "Main.alias"}),
            dict(fixed=["problem"]),
        ):
            self.assertFalse(matching_statements(p, "problem", dict(cfg, **override), plan))
        p.targets["problem"]["header"] = claim("other")["header"].replace("n = n", "n = 1")
        self.assertFalse(matching_statements(p, "problem", cfg, plan))

    def test_binding_without_live_evidence_never_suffices(self):
        p = self.p
        p.split("problem", "both", [dict(id=k, kind="leaf", statement=k) for k in ("seed", "other")])
        for key in ("seed", "other"):
            p.declare(key, claim(key))
        path = self.seed(bind=True)
        self.assertEqual(matching_statements(p, "other", {}, p.load_plan()), {"seed": "Main.seed"})
        self.assertIn("import Main.seed", p.extended("other", reuse=["Main.seed"])["header"])
        (self.store.state / "verifications.jsonl").write_bytes(b"")
        self.assertTrue(path.is_file())
        self.assertFalse(matching_statements(p, "other", {}, p.load_plan()))
        with self.assertRaisesRegex(ProofError, "只能复用"):
            p.extended("other", reuse=["Main.seed"])

    def test_packed_helper_must_have_its_own_receipt_and_actual_edge(self):
        p = self.p
        p.split("problem", "both", [dict(id=k, kind="leaf", statement=k) for k in ("seed", "other")])
        p.declare("other", claim("other"))
        p.declare("seed", dict(claim("seed"), header="import Init\ntheorem Main.seed : (0 : Nat) = 0 := by"))
        helper = new_block(p.targets["seed"], "claim.create", "Main.help", "(n : Nat) : n = n")
        target = p.targets["seed"] = extend_target(p.targets["seed"], [helper], [])
        self.assertTrue(target["packed"])
        contents = render(target, "exact Main.help 0", [dict(decl="Main.help", body="rfl")])
        path = self.store.root / target["file"]
        path.parent.mkdir(exist_ok=True)
        path.write_text(contents[target["file"]], encoding="utf-8")
        (entry,) = module_nodes("seed", target)
        aux = Node(**entry, status="fully_verified")
        main = Node(
            "seed",
            "theorem",
            "seed",
            None,
            [],
            "seed",
            target["file"],
            target["decl"],
            status="fully_verified",
        )
        self.store.init(Workspace("main", "Main", ".", main.id), [main, aux])
        self.audit(main)
        self.audit(aux)
        p.load_plan().change("seed", "bind", "main#seed").save()
        self.assertFalse(matching_statements(p, "other", {}, p.load_plan()))
        with self.assertRaisesRegex(ProofError, "未实际使用"):
            p._check_modules("seed", target)
        self.audit(main, [aux.id])
        p._check_modules("seed", target)
        self.assertEqual(matching_statements(p, "other", {}, p.load_plan()), {"main#" + aux.id: "Main.help"})
        self.assertIn("import Main.seed", p.extended("other", reuse=["Main.help"])["header"])

    def batch(self, count=5, *, unaudited=(), edges=None):
        self.p.declare("problem", claim("goal"))
        nodes = []
        for i in range(count):
            key = f"x{i}"
            item = claim(key)
            path = self.store.root / item["file"]
            path.parent.mkdir(exist_ok=True)
            path.write_text(item["header"] + "\n  rfl\n", encoding="utf-8")
            nodes.append(Node(key, "theorem", key, None, [], key, item["file"], item["decl"],
                              header_hash="h", status="fully_verified"))
        self.store.init(Workspace("main", "Main", ".", "x0"), nodes)
        for node in nodes:
            if node.id not in unaudited:
                self.audit(node, (edges or {}).get(node.id, ()))
        with self.sup._session("manager:problem") as manager:
            (job,) = manager._assign_batch([self.job], automatic=True)
        worker = self.sup._session(job["agent"], job)
        self.addCleanup(worker.close)
        return worker, [n.lean_decl_name for n in nodes]

    def test_batch_one_version_same_file_and_no_old_check(self):
        worker, names = self.batch()
        old = worker.call("proof.edit", proof="rfl")
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE drafts SET diagnostics='{}'")
        target = self.p.extended("problem", reuse=names)
        with patch.object(worker, "_save_draft", wraps=worker._save_draft) as save:
            draft = worker.call("leanblock.use", decls=names, revision=old["revision"], base=old["base"])
        save.assert_called_once()
        self.assertEqual(draft["revision"], old["revision"] + 1)
        self.assertEqual(draft["reuse"], names)
        self.assertEqual(draft["proof"], old["proof"])
        self.assertEqual(draft["text"], render(target, "rfl", [])[target["file"]])
        self.assertEqual(draft["base"], self.p.base("problem", target))
        self.assertIsNone(worker._saved("problem")["diagnostics"])
        self.assertNotIn("proof", self.p.load_plan().goals["problem"])
        reset = worker.call("leanblock.reset", revision=draft["revision"])
        self.assertEqual(reset["text"], old["text"])
        for name in names:
            single = worker.call("leanblock.use", decl=name)
        self.assertEqual(single["text"], draft["text"])
        self.assertEqual(single["base"], draft["base"])

    def test_batch_invalid_members_routing_and_conflicts_never_write(self):
        w, names = self.batch(9, unaudited={"x4"})
        w.call("claim.create", decl="Main.x3", signature=": True", body="trivial")
        old = w._saved("problem")
        for bad in (
            {}, dict(decls=[]), dict(decls="Main.x0"), dict(decl=names[0], decls=names),
            dict(decls=names[:5]), dict(decls=names[:3] + [names[5], names[4]]),
            dict(decls=names[:1], workspace="other"), dict(decls=names[:1], task="other"),
            dict(decls=names[:1], commission="other"), dict(decls=names[:1], proof="rfl"),
            *(dict(decls=[names[0], x]) for x in (
                names[0], None, {}, 1, "", "Main.x1\n", "main#x1", "../Main/x1.lean",
                "_root_.Main.x1", "x1", "Main.unknown", "Main.goal", "Main.x3",
            )),
        ):
            with self.subTest(bad=bad), self.assertRaises((RunError, ProofError)):
                w.call("leanblock.use", **bad)
            self.assertEqual(w._saved("problem"), old)
        with self.sup._session("manager:problem") as manager, self.assertRaises(RunError):
            manager.call("leanblock.use", task="problem", decls=names[:2])
        self.assertEqual(w._saved("problem"), old)

    def test_batch_limit_is_cumulative_and_existing_items_do_not_repeat(self):
        w, names = self.batch(9)
        with self.assertRaises(RunError):
            w.call("leanblock.use", decls=names)
        self.assertEqual(w._saved("problem")["revision"], 0)
        first = w.call("leanblock.use", decls=names[:1])
        for more in (names[:2], names[1:]):
            with self.assertRaises((RunError, ProofError)):
                w.call("leanblock.use", decls=more)
            self.assertEqual(w.call("proof.read"), first)
        self.assertEqual(w.call("leanblock.use", decls=names[1:8])["reuse"], names[:8])
        w.call("leanblock.reset")
        self.assertEqual(w.call("leanblock.use", decls=names[:8])["reuse"], names[:8])

    def test_batch_rejects_excluded_chains_and_changed_contract(self):
        w, names = self.batch(edges={"x1": ["x0"], "x2": ["x1"]})
        cfg = self.db.info()["config"]
        src = dict(decl=names[0], proof="main#x0", mode="exclude", header_hash="h")
        for source in (
            src, dict(src, mode="required", header_hash="changed"), dict(src, mode="prefer", proof="other#x0")
        ):
            cfg["revision_contract"] = dict(sources=[source])
            with self.db.connect(write=True) as conn:
                conn.execute("UPDATE run SET config=?", (encode(cfg),))
            for dep in names[:3]:
                with self.assertRaises(RunError):
                    w.call("leanblock.use", decls=[names[3], dep])
            self.assertEqual(w._saved("problem")["revision"], 0)
        self.assertEqual(w.call("leanblock.use", decls=names[3:])["reuse"], names[3:])

    def test_batch_stale_inputs_revision_and_lost_evidence(self):
        w, names = self.batch()
        first = w.call("proof.edit", proof="rfl")
        with self.assertRaises(DraftChanged):
            w.call("leanblock.use", decls=names, revision=0)
        with self.assertRaises(DraftChanged):
            w.call("leanblock.use", decls=names, base="stale")
        path = self.store.root / "lean-toolchain"
        data = path.read_bytes()
        path.write_bytes(data + b"\n")
        with self.assertRaises(DraftChanged):
            w.call("leanblock.use", decls=names)
        path.write_bytes(data)
        self.assertEqual(w.call("proof.read"), first)
        w.call("leanblock.use", decls=names)
        saved = w._saved("problem")
        (self.store.state / "verifications.jsonl").write_bytes(b"")
        self.assertEqual(w.call("proof.read")["unavailable_reuse"], names)
        with self.assertRaises(ProofError):
            w.call("proof.submit", revision=saved["revision"])
        self.assertEqual(w._saved("problem"), saved)
        self.assertFalse(self.db.rows("SELECT 1 FROM events WHERE kind='integration_started'"))

    def test_batch_failed_replace_and_competing_save(self):
        w, names = self.batch()
        w.call("proof.edit", proof="rfl")
        with self.db.connect(write=True) as conn:
            conn.execute("UPDATE drafts SET diagnostics='{}'")
            conn.execute("""CREATE TRIGGER fail AFTER INSERT ON drafts
                            BEGIN SELECT RAISE(ABORT, 'simulate abort'); END""")
        old = w._saved("problem")
        with self.assertRaisesRegex(sqlite3.IntegrityError, "simulate abort"):
            w.call("leanblock.use", decls=names)
        self.assertEqual(w._saved("problem"), old)
        with self.db.connect(write=True) as conn:
            conn.execute("DROP TRIGGER fail")
        save = w._save_draft

        def race(*args, **kwargs):
            save("problem", "new body", old["revision"], base=old["base"])
            return save(*args, **kwargs)

        with patch.object(w, "_save_draft", side_effect=race), self.assertRaises(DraftChanged):
            w.call("leanblock.use", decls=names)
        self.assertEqual(w._saved("problem")["proof"], "new body")
        self.assertFalse(w._saved("problem").get("reuse"))

    def test_batch_rechecks_commission_at_save(self):
        w, names = self.batch()
        save = w._save_draft

        def change(*args, **kwargs):
            cfg = dict(self.db.info()["config"], revision=2)
            with self.db.connect(write=True) as conn:
                conn.execute("UPDATE run SET config=?", (encode(cfg),))
            return save(*args, **kwargs)

        with patch.object(w, "_save_draft", side_effect=change), self.assertRaisesRegex(RunError, "委托"):
            w.call("leanblock.use", decls=names)
        self.assertEqual(w._saved("problem")["revision"], 0)

    def test_batch_requires_all_actual_edges_even_if_all_files_imported(self):
        w, names = self.batch()
        draft = w.call("leanblock.use", decls=names)
        target = self.p.extended("problem", reuse=draft["reuse"])
        self.assertTrue(all(f"import {name}\n" in draft["text"] for name in names))
        plan = self.p.plan.read_bytes()
        refs = [name.partition(".")[2] for name in names[:-1]]

        def command(verb, *args, data=None, **kwargs):
            self.assertIn(verb, ("tree", "note"))
            if verb == "tree":
                (entry,) = json.loads(data)
                goal = Node(**entry, parent_id=None, status="fully_verified")
                self.store.save_nodes([*self.store.load()[1], goal], "test", "fixture")

        def receipts(*args, **kwargs):
            for n in self.store.load()[1]:
                self.audit(n, refs if n.id == "problem" else ())

        with (
            patch.object(self.p, "_build"),
            patch.object(self.p, "_run", side_effect=command),
            patch.object(self.p, "_verify", side_effect=receipts),
        ):
            with self.assertRaisesRegex(ProofError, "未实际使用复用声明 Main.x4"):
                self.p.submit("problem", "rfl", reuse=names, base=draft["base"])
            self.assertEqual(self.p.plan.read_bytes(), plan)
            self.assertFalse((self.store.root / target["file"]).exists())
            self.assertEqual(w.call("proof.read"), draft)
            refs.append("x4")
            self.p.submit("problem", "rfl", reuse=names, base=draft["base"])

    def test_batch_strict_action_and_single_model_tool_result(self):
        from tenon_runtime.codex import _matches
        from tenon_runtime.flash import instructions
        from tenon_runtime.protocol import proof_request

        w, names = self.batch()
        (job,) = self.db.pending()
        action = dict(kind="leanblock.use", decls=names)
        tools = w.tools()
        ctx = w.call("task.context")
        for native in (False, True):
            for continuation in (False, True):
                _, schema = proof_request(ctx, job, "", "", tools=tools, native=native, continuation=continuation)
                shape = schema["properties"]["proof"]
                self.assertTrue(_matches(action, shape))
                self.assertTrue(_matches(dict(kind="leanblock.use", decl=names[0]), shape))
                self.assertIn('decls:[string]', instructions(schema))
                for bad in (dict(decl=names[0]), dict(task="other"), dict(revision=0), dict(decls=[{}])):
                    self.assertFalse(_matches(dict(action, **bad), shape))
        pending = dict(ctx, task=dict(ctx["task"], premises=["pending"]))
        for data, grants in ((pending, tools), (ctx, [])):
            _, schema = proof_request(data, job, "", "", tools=grants)
            self.assertFalse(_matches(action, schema["properties"]["proof"]))
        with (
            patch.object(self.sup.queue, "sample_lean"),
            patch.object(self.sup, "_explore", return_value=None),
            patch.object(self.sup.agents, "turn", side_effect=[
                dict(proof=action, message="use"), dict(proof="rfl", message="done"),
            ]) as turn,
        ):
            self.sup._propose(job)
        self.assertEqual(turn.call_count, 2)
        self.assertIn('"tool":"leanblock.use"', turn.call_args.args[2][0])
        calls = [
            e["data"] for e in self.db.events()
            if e["kind"] == "tool_call" and e["data"]["tool"] == "leanblock.use"
        ]
        self.assertEqual([(e["outcome"], e["revision"], e["terms"]) for e in calls], [("success", 1, 5)])
        self.assertEqual(self.db.pending()[0]["result"]["reuse"], names)

    def test_batch_first_model_action_is_pinned_before_new_imports(self):
        w, names = self.batch()
        (job,) = self.db.pending()
        path = self.store.root / "lean-toolchain"
        actions = [dict(kind="leanblock.use", decls=names), ""]

        def turn(*args, **kwargs):
            action = actions.pop(0)
            if action:
                path.write_bytes(path.read_bytes() + b"\n")
            else:
                self.assertIn('"changed":["base"]', args[2][0])
            return dict(proof=action, message="fixture")

        with (
            patch.object(self.sup.queue, "sample_lean"),
            patch.object(self.sup, "_explore", return_value=None),
            patch.object(self.sup.agents, "turn", side_effect=turn),
        ):
            self.sup._propose(job)
        self.assertFalse(actions)
        self.assertEqual(w._saved("problem")["revision"], 0)

    def test_batch_cli_keeps_the_single_form_and_checks_real_grants(self):
        from tenon_runtime.cli import parser
        from tenon_runtime.roles import Roles
        from tenon_runtime.tool_cli import invoke

        self.p.declare("problem", claim("other"))
        self.seed()
        roles = Roles(self.db)
        owner = roles.authenticate()
        cli = parser()
        args = ["leanblock", "use", "--role", "prover", "--task", "problem"]
        batch = cli.parse_args([*args, "--decls", '["Main.seed"]', "--revision", "0"])
        with self.assertRaises(RunError):
            invoke(self.db, batch)
        roles.grant(owner, "local", "prover", task="problem", workspace="main")
        self.assertEqual(invoke(self.db, batch)["reuse"], ["Main.seed"])
        invoke(self.db, cli.parse_args(["leanblock", "reset", "--role", "prover", "--task", "problem"]))
        single = cli.parse_args([*args, "--decl", "Main.seed"])
        self.assertEqual(invoke(self.db, single)["reuse"], ["Main.seed"])

    def test_batch_two_names_in_one_file_and_ambiguous_index(self):
        w, names = self.batch(2)
        _, nodes = self.store.load()
        path = self.store.root / nodes[0].lean_file
        full = ["A.same", "B.same"]
        path.write_text("import Init\n" + "".join(f"theorem {n} : True := by trivial\n" for n in full))
        for node, name in zip(nodes, full):
            node.lean_decl_name = name
            node.lean_file = nodes[0].lean_file
        self.store.save_nodes(nodes, "test", "fixture")
        for node in nodes:
            self.audit(node)
        with self.assertRaises(ProofError):
            w.call("leanblock.use", decls=["same"])
        d = w.call("leanblock.use", decls=full)
        self.assertEqual(d["reuse"], full)
        self.assertEqual(d["text"].count(f"import {names[0]}\n"), 1)
        w.call("leanblock.reset")
        old = w._saved("problem")
        # Corrupt a synthetic index to check rejection rather than last-one-wins.
        index = self.store.state / "nodes.json"
        index.write_text(index.read_text().replace("B.same", "A.same"))
        with self.assertRaises(RunError):
            w.call("leanblock.use", decls=[full[0]])
        self.assertEqual(w._saved("problem"), old)

    def test_batch_fixed_released_and_foreign_bundle_are_not_writable(self):
        w, names = self.batch()
        w.call("claim.create", decl="Main.help", signature=": True", body="trivial")
        w.call("proof.edit", proof="rfl")
        with self.db.connect(write=True) as db:
            db.execute("UPDATE drafts SET author='old-worker'")
        old = w._saved("problem")
        with self.assertRaisesRegex(RunError, "接手"):
            w.call("leanblock.use", decls=names)
        with self.db.connect(write=True) as db:
            db.execute("UPDATE drafts SET author=?", (w.actor.name,))
            db.execute("UPDATE run SET config=json_set(config,'$.fixed',json_array('problem'))")
        self.assertNotIn("leanblock.use", [t["name"] for t in w.tools()])
        with self.assertRaises(RunError):
            w.call("leanblock.use", decls=names)
        self.assertEqual(w._saved("problem"), dict(old, author=w.actor.name))
        self.db.job(self.db.pending()[0], "released")
        with self.assertRaises(RunError):
            w.call("leanblock.use", decls=names)

    def pending_parent(self):
        p = self.p
        p.split("problem", "apply seed", [dict(id="seed", kind="leaf", statement="seed")])
        p.declare("seed", claim("seed"))
        p.declare("problem", claim("other", "Main.seed"))
        (job,) = self.db.assign([self.job])
        return job

    def test_only_saved_bundle_is_visible_read_only_then_reopens_as_a_stale_draft(self):
        p, db = self.p, self.db
        job = self.pending_parent()
        helper = new_block(p.targets["problem"], "claim.create", "Main.help", ": True")
        parts = [dict(decl="Main.help", body="trivial")]
        body = "have h := Main.help\nexact Main.seed n"
        with self.sup._session(job["agent"], job) as worker:
            worker._save_draft("problem", body, 0, parts=parts, blocks=dict(modules=[helper]), base="old")
            before = db.rows("SELECT * FROM drafts")
            view = worker.call("proof.read")
            self.assertEqual(view["proof"], body)
            self.assertEqual(view["deferred"]["premises"], ["seed"])
            self.assertEqual(view["deferred"]["modules"], [helper])
            self.assertEqual(view["deferred"]["parts"], parts)
            self.assertFalse(view["modules"] or view["parts"])
            self.assertNotIn("theorem Main.help", view["text"])
            for tool, args in (
                ("proof.edit", dict(proof="rfl")),
                ("proof.submit", {}),
                ("leanblock.reset", {}),
            ):
                with self.assertRaisesRegex(RunError, "只读"):
                    worker.call(tool, **args)
            for tool in ("check", "goals"):
                with patch.object(worker._lean, tool, return_value={"ok": True}) as check:
                    self.assertIsNone(worker.call("lean." + tool)["revision"])
                    self.assertFalse(check.call_args.kwargs["modules"])
            self.assertIsNone(worker.call("lean.diagnostics")["result"])
            self.assertEqual(db.rows("SELECT * FROM drafts"), before)
        self.seed(bind=True)
        with self.sup._session(job["agent"], job) as worker:
            draft = worker.call("proof.read")
            self.assertNotIn("deferred", draft)
            self.assertEqual((draft["modules"], draft["parts"], draft["proof"]), ([helper], parts, body))
            self.assertTrue(draft["stale"])
            with self.assertRaises(DraftChanged):
                worker.call("proof.edit", proof=body)
            with self.assertRaises(DraftChanged):
                worker.call("proof.edit", proof=body, parts=[])
            self.assertEqual(db.rows("SELECT * FROM drafts"), before)
            updated = worker.call("proof.edit", revision=1, base=draft["base"], proof=body, parts=parts)
            self.assertEqual(updated["revision"], 2)
            self.assertNotIn("proof", p.load_plan().goals["problem"])

    def test_pending_reuse_does_not_starve_child_or_retry_in_a_loop(self):
        db, s = self.db, self.sup
        job = self.pending_parent()
        with s._session(job["agent"], job) as worker:
            worker._save_draft("problem", "rfl", 0, blocks=dict(reuse=["Main.old"]), base="old")
        self.assertIn("problem", {t["id"] for t in s._frontier()[1]["ready"]})
        with patch.object(s.agents, "turn", side_effect=AssertionError("no model")):
            s._propose(job)
        self.assertFalse(db.pending())
        plan, report = s._frontier()
        tasks = layered_frontier(db, self.p, report, [], [], set(), plan=plan)
        self.assertEqual([t["id"] for t in tasks], ["seed"])
        with s._session("manager:problem") as manager, self.assertRaises(DispatchWait):
            manager._assign_batch([self.job])
        self.seed(bind=True)
        self.assertIn("problem", {t["id"] for t in s._frontier()[1]["ready"]})
        with s._session("manager:problem") as manager:
            view = manager.call("proof.read", task="problem")
            self.assertEqual(view["unavailable_reuse"], ["Main.old"])
            self.assertEqual(view["proof"], "rfl")

    def test_waiting_parent_issue_does_not_shadow_child_after_restart(self):
        job = self.pending_parent()
        with self.sup._session(job["agent"], job) as worker:
            worker._save_draft("problem", "rfl", 0, blocks=dict(reuse=["Main.old"]), base="old")
        self.db.job(job, "released", "waiting")
        self.db.event("issue_opened", goal="problem", source="problem", detail="unresolved")
        plan, report = self.sup._frontier()
        self.assertEqual(report["composition_wait"], ["problem"])
        tasks = layered_frontier(self.db, self.p, report, [], [], set(), plan=plan)
        self.assertEqual([t["id"] for t in tasks], ["seed"])
        self.assertTrue(manager_context(self.db, self.p, "problem")["issues"])
        self.seed(bind=True)
        plan, report = self.sup._frontier()
        self.assertNotIn("composition_wait", report)
        tasks = layered_frontier(self.db, self.p, report, [], [], set(), plan=plan)
        self.assertEqual([t["id"] for t in tasks], ["problem"])

    def test_existing_delivery_is_checked_without_redispatching_a_hidden_bundle(self):
        db, s = self.db, self.sup
        job = self.pending_parent()
        with s._session(job["agent"], job) as worker:
            worker._save_draft("problem", "rfl", 0, blocks=dict(reuse=["Main.old"]), base="old")
        before = db.rows("SELECT * FROM drafts")
        db.job(job, "delivered", result=dict(proof="rfl", parts=[], premises=["seed"]))
        self.assertIn("problem", {t["id"] for t in s._frontier()[1]["ready"]})
        with patch.object(s.project, "check_conditional", side_effect=ProofError("failed")) as check:
            s._conditional(db.pending()[0], ["seed"])
        check.assert_called_once()
        self.assertFalse(db.pending() or db.conditions())
        self.assertEqual(db.rows("SELECT * FROM drafts"), before)
        self.assertEqual([t["id"] for t in s._frontier()[1]["ready"]], ["seed"])
