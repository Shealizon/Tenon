"""Cross the bibliography, arXiv, and proof reference interfaces without a network."""

from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import documents, papers, reference_import, references as refs
from tenon_runtime.reference_fetch import _public_digest, prepare, fetch
from tenon_runtime.state import BudgetExhausted


TITLE = r"The affine dimension of finite sets in $\mathbb{R}^3$"
BOOK = r"""\documentclass{amsart}
\begin{thebibliography}{2}
\bibitem{WZ2} Alex Example and Robin Sample, "The affine dimension of finite sets in $\RR^3$," 2025.
\bibitem{X} A. Author. No text.
\end{thebibliography}
"""
ARTICLE = rb"""\documentclass{amsart}
\newtheorem{theorem}{Theorem}
\begin{theorem}
\label{target}
example
\end{theorem}
\bibitem{Nested} A. Another, "A further paper."
"""
NUMBER = "2401.12337v2"
META = (
    f'<meta name="citation_title" content="{TITLE}"/>'
    '<meta name="citation_author" content="Example, Alex"/>'
    '<meta name="citation_author" content="Sample, Robin"/>'
    '<meta name="citation_arxiv_id" content="2401.12337"/><strong>[v2]</strong>'
).encode()
HIT = dict(arxiv=NUMBER, title=TITLE, authors=["Alex Example", "Robin Sample"])


class ReferenceFetchTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        project = self.home / "run"
        (project / "input").mkdir(parents=True)
        self.path = project / "input" / "paper.tex"
        self.path.write_text("% arXiv:2601.14411v2\n" + BOOK)
        self.j = SimpleNamespace(home=self.home, path=project, info=lambda: {"config": {"input": "paper"}})
        _public_digest.cache_clear()
        self.addCleanup(_public_digest.cache_clear)
        self.data = {"src/2601.14411v2": BOOK.encode(), "src/" + NUMBER: ARTICLE, "abs/" + NUMBER: META}
        self.net = self.mock(patch.object(documents, "_arxiv", side_effect=self.remote))
        self.catalog = self.mock(patch.object(papers, "_query", return_value=[HIT]))
        self.mock(patch.object(reference_import, "_crossref", side_effect=AssertionError("unexpected DOI")))
        self.mock(
            patch("tenon_runtime.reference_enrich.schedule", side_effect=AssertionError("recursive lookup"))
        )

    def mock(self, replacement):
        self.addCleanup(replacement.stop)
        return replacement.start()

    def remote(self, route, **kwargs):
        if route not in self.data:
            raise TimeoutError
        return self.data[route]

    def test_local_then_public_then_search_then_versioned_index(self):
        first = prepare(self.j, "WZ2 Theorem 5.2")
        self.assertEqual(first["status"], "queued")
        self.assertEqual(first["key"], prepare(self.j, "[WZ2] 定理 5.2")["key"])
        self.assertEqual(first["key"], prepare(self.j, TITLE)["key"])
        self.net.assert_not_called()
        out = fetch(self.j, first, Mock(side_effect=AssertionError("model not required")))
        self.assertEqual((out["status"], out["arxiv"], out["mathCount"]), ("ready", NUMBER, 1))
        self.assertTrue(out["digest"])
        self.catalog.assert_called_once_with('all:"The affine dimension of finite sets"')
        self.net.reset_mock()
        self.assertTrue(fetch(self.j, first)["existing"])
        for q in ("WZ2", "WZ2 Definition 2.12", TITLE, "2401.12337", NUMBER):
            self.assertEqual(prepare(self.j, q)["id"], out["id"])
        result = refs.lookup(self.j, dict(action="search", query="WZ2 target"), "agent")
        self.assertEqual(result["items"][0]["id"], out["id"])
        self.assertEqual(len(refs.lookup(self.j, dict(action="list"), "agent")["items"]), 2)
        self.net.assert_not_called()

    def test_missing_and_private_entries_are_not_queries(self):
        self.path.write_text(BOOK)
        for q in ("WZ2", TITLE, "https://example.org/secret.pdf", "Some missing theorem", "", None):
            request = prepare(self.j, q)
            self.assertEqual(request["status"], "unavailable")
        self.assertTrue(prepare(self.j, "WZ2")["bibliographic"])
        self.assertFalse(prepare(self.j, "SpecialLemma")["bibliographic"])
        self.net.assert_not_called()
        self.catalog.assert_not_called()

    def test_private_edits_and_wrong_metadata_never_become_search_terms(self):
        self.path.write_text(self.path.read_text().replace("finite sets", "SECRET"))
        out = fetch(self.j, prepare(self.j, "WZ2"))
        self.assertEqual(out["status"], "unavailable")
        self.net.assert_called_once_with("src/2601.14411v2")
        self.catalog.assert_not_called()

    def test_ambiguity_and_mismatched_authors_or_versions_do_not_publish(self):
        self.catalog.return_value = [HIT, dict(HIT, arxiv="2510.12345v1")]
        self.assertEqual(fetch(self.j, prepare(self.j, "WZ2"))["status"], "ambiguous")
        self.catalog.return_value = [dict(HIT, authors=["Other Author"])]
        self.assertEqual(fetch(self.j, prepare(self.j, "WZ2"))["status"], "unavailable")
        self.catalog.return_value = [HIT]
        self.data["abs/" + NUMBER] = META.replace(b"Example", b"Wrong")
        self.assertEqual(fetch(self.j, prepare(self.j, "WZ2"))["status"], "unavailable")
        self.data["abs/" + NUMBER] = META.replace(b"[v2]", b"[v3]")
        self.assertEqual(fetch(self.j, prepare(self.j, NUMBER))["status"], "unavailable")
        self.assertEqual(len(refs.lookup(self.j, dict(action="list"), "agent")["items"]), 1)

    def test_conflicting_keys_are_not_resolved_by_source_order(self):
        self.path.write_text(BOOK + BOOK.replace("finite sets", "other sets"))
        self.assertEqual(prepare(self.j, "WZ2")["status"], "ambiguous")
        self.net.assert_not_called()

    def test_doi_resolves_to_verified_metadata_and_reuses_existing_placeholder(self):
        doi = "10.1234/example"
        reference_import._crossref.side_effect = None
        reference_import._crossref.return_value = [dict(HIT, doi=doi, arxiv="")]
        with refs._store(self.j.path) as db:
            record = refs._record(db, reference_import.clean({"doi": doi}))
        out = fetch(self.j, prepare(self.j, doi))
        self.assertEqual((out["status"], out["doi"], out["id"]), ("ready", doi, record["id"]))
        self.assertEqual(prepare(self.j, doi)["id"], record["id"])
        self.assertEqual(prepare(self.j, NUMBER)["id"], record["id"])

    def test_pinned_placeholder_takes_precedence_and_still_checks_the_title(self):
        with refs._store(self.j.path) as db:
            record = refs._record(db, reference_import.clean({"title": TITLE, "arxiv": NUMBER}))
        request = prepare(self.j, "WZ2")
        self.assertEqual(request["key"], prepare(self.j, NUMBER)["key"])
        self.data["abs/" + NUMBER] = META.replace(b"affine", b"Incorrect")
        self.assertEqual(fetch(self.j, request)["status"], "unavailable")
        self.data["abs/" + NUMBER] = META
        self.assertEqual(fetch(self.j, request)["id"], record["id"])
        self.catalog.assert_not_called()

    def test_missing_locator_is_not_a_match_for_the_only_document(self):
        self.path.write_text(BOOK.replace("A. Author. No text.", "Unknown"))
        request = prepare(self.j, "X")
        self.assertEqual(request["status"], "unavailable")
        self.assertTrue(request["bibliographic"])
        self.net.assert_not_called()

    def test_budget_limits_propagate_and_fallback_never_uses_arbitrary_urls(self):
        self.catalog.return_value = []
        request = prepare(self.j, "WZ2")
        with self.assertRaises(BudgetExhausted):
            fetch(self.j, request, Mock(side_effect=BudgetExhausted("stop")))
        search = Mock(return_value=["https://example.org/p.pdf", "https://arxiv.org/abs/" + NUMBER])
        with patch.object(papers, "_public_pdf", side_effect=AssertionError("untrusted destination")):
            self.assertEqual(fetch(self.j, request, search)["status"], "ready")
        search.assert_called_once_with("The affine dimension of finite sets")

    def test_explicit_identifier_is_not_satisfied_by_a_local_stamp(self):
        self.path.write_text("% arXiv:" + NUMBER + "\n" + BOOK)
        out = fetch(self.j, prepare(self.j, NUMBER))
        self.assertEqual(out["status"], "ready")
        self.assertFalse(out["existing"])
        self.assertEqual(len(refs.lookup(self.j, dict(action="list"), "agent")["items"]), 2)
        self.assertEqual(prepare(self.j, NUMBER)["id"], out["id"])
        self.catalog.assert_not_called()
