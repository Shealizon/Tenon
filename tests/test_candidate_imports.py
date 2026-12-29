"""A parse hit must never be a revision or acceptance hit."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import unittest
from unittest.mock import patch

from tenon_runtime import proof


class CandidateImports(unittest.TestCase):
    def setUp(self):
        self.files = {"A.lean": b"import B\n", "B.lean": b"import Init\n", "lean-toolchain": b"v1"}
        self.reads = Counter()
        with proof._IMPORTS_LOCK:
            proof._IMPORTS.clear()
        self.addCleanup(proof._IMPORTS.clear)

    def base(self, name="T"):
        target = dict(workspace="main", header="import A\ntheorem " + name + " : True := by")

        def load(ws, path):
            self.reads[path] += 1
            return self.files.get(path)

        return proof.draft_base(name, {name: {}}, target, target, load)

    def test_shared_chain_reparsed_only_when_changed(self):
        with patch.object(proof, "module_imports", wraps=proof.module_imports) as parse:
            first = self.base()
            other = self.base("U")
            self.assertNotEqual(first, other)
            self.assertEqual(first, self.base())
            for path in ("A.lean", "B.lean"):
                self.assertEqual(self.reads[path], 3)
                self.assertEqual(sum(c.args[0] == self.files[path].decode() for c in parse.call_args_list), 1)
            self.files["A.lean"] = b"import C\n"
            self.assertNotEqual(first, self.base())
            self.assertEqual(self.reads["B.lean"], 3)
            self.assertEqual(self.reads["C.lean"], 1)

    def test_digest_matches_uncached_and_stale_inputs_invalidate(self):
        first = self.base()
        for path, change in (("B.lean", b"import Lean\n"), ("B.lean", None),
                             ("lean-toolchain", b"v2"), ("lakefile.toml", b"name='x'"),
                             ("lake-manifest.json", b'{"packages":[{"type":"git","rev":"2"}]}')):
            with self.subTest(path=path), patch.dict(self.files):
                if change is None:
                    del self.files[path]
                else:
                    self.files[path] = change
                new = self.base()
                self.assertNotEqual(first, new)
                with patch.object(proof, "_source_imports", lambda data, _: proof.module_imports(data.decode())):
                    self.assertEqual(new, self.base())
            self.assertEqual(first, self.base())
        self.files["B.lean"] = b"\xff"
        with self.assertRaises(UnicodeDecodeError):
            self.base()

    def test_concurrent_distinct_inputs_and_bound(self):
        def parse(i):
            data = f"import M{i}\n".encode()
            return proof._source_imports(data, hashlib.sha256(data).hexdigest())

        with ThreadPoolExecutor(2) as pool:
            for i, names in enumerate(pool.map(parse, range(270))):
                self.assertEqual(names, {f"M{i}"})
        self.assertEqual(len(proof._IMPORTS), 256)
        self.assertEqual(parse(0), {"M0"})

    def test_probe_is_opt_in_and_releases_even_after_errors(self):
        from scripts.candidate_probe import phases
        original = proof.ProofProject.base
        with self.assertRaises(AttributeError):
            with phases() as rows:
                proof.ProofProject.base(None, "private")
        self.assertIs(original, proof.ProofProject.base)
        self.assertEqual(list(rows), ["ProofProject.base"])
        self.assertEqual(rows["ProofProject.base"]["calls"], 1)
        self.assertNotIn("private", str(rows))

    def test_one_read_per_snapshot_never_crosses_publish_or_workspace(self):
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            p = proof.ProofProject(root, "plan.json", "u")
            p.workspaces = ["here", "other"]
            for ws in p.workspaces:
                (root / ws).mkdir()
                (root / ws / "lean-toolchain").write_text("1")
                (root / ws / "D.lean").write_text("import E\n")
                (root / ws / "E.lean").write_text(f"-- {ws}\n")
            for key in "uvx":
                p.targets[key] = dict(workspace="here", file=key+".lean", decl=key,
                                      header="import D\ntheorem " + key + " : True := by")
            state = dict(goals={"u": {}, "v": {"children": ["q"]}, "x": {}, "q": {"proof": "other#q"}})
            p.plan.write_text(json.dumps(state))
            originals = {k: p.base(k) for k in p.targets}
            reads = Counter()
            read = Path.read_bytes

            def count(path):
                reads[path.relative_to(root).as_posix()] += 1
                return read(path)
            with patch.object(Path, "read_bytes", count):
                self.assertEqual(p.batch_bases(p.targets), originals)
            self.assertTrue(all(reads[f"{ws}/{file}"] == 1
                                for ws in p.workspaces for file in ("D.lean", "E.lean", "lean-toolchain")))
            (root / "other/E.lean").write_text("-- new\n")
            changed = p.batch_bases(p.targets)
            self.assertEqual([k for k in changed if changed[k] != originals[k]], ["v"])
            (root / "here/E.lean").write_text("-- after detached build\n")
            later = p.batch_bases(p.targets)
            self.assertTrue(all(later[k] != changed[k] for k in later))
            state["goals"]["u"]["statement"] = "revised"
            p.plan.write_text(json.dumps(state))
            self.assertNotEqual(later["u"], p.batch_bases(["u"])["u"])
            targets = {k: dict(t, header=t["header"].replace("import D", "import Missing"))
                       for k, t in p.targets.items()}
            self.assertEqual(p.batch_bases(targets, targets=targets), {k:p.base(k,t) for k,t in targets.items()})
            self.assertEqual(p.batch_bases([]), {})
            with self.assertRaises(proof.ProofError):
                p.batch_bases(["u", "absent"])
