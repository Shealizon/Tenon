"""No remote provider, credentials, proof run or model needed."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs, urlparse

from tenon_runtime import documents, papers, pilot, pilot_drafts, pilot_papers, pilot_web
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import RunError


def number(n):
    return f"2601.{n:05d}v1"


def result(n):
    return papers._entry(number(n), f"Measurements in a sample {n}", ["A. Reader"], "A summary.")


def feed(ids):
    parts = ["<feed xmlns='http://www.w3.org/2005/Atom'>"]
    for i, key in enumerate(ids):
        parts.append(f"""<entry><id>http://arxiv.org/abs/{key}</id>
          <title>Title {i}</title><author><name>Reader {i}</name></author>
          <summary>Abstract {i}</summary></entry>""")
    return ("".join(parts) + "</feed>").encode()


class CandidateTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        with pilot._store(self.home) as db:
            self.key = pilot._thread(db, "", "", create=True)["id"]
        self.tools = PilotTools(self.home, "", [], "Search sample")
        self.req = pilot._Request(self.home, "", self.key, {})
        forbid = patch.object(documents, "_arxiv", side_effect=AssertionError("No network"))
        forbid.start()
        self.addCleanup(forbid.stop)
        timeline = patch.object(papers, "_next_call", 0)
        timeline.start()
        self.addCleanup(timeline.stop)

    def search(self, q="sample", kind="paper_search"):
        return self.req._research(dict(kind=kind, query=q), self.tools, "", "", 1, [])

    def save_results(self):
        with patch.object(papers, "search", return_value={"results": [result(i) for i in range(1, 11)]}):
            self.search()
        with pilot._store(self.home) as db:
            pilot_drafts.save(db, self.key, None, self.req._resources(), "Results [10]")
            return db.execute("SELECT MAX(id) FROM messages").fetchone()[0]

    def request(self, at, citation=10, **data):
        payload = dict(action="fetch_candidate", thread=self.key, at=at, citation=citation)
        payload.update(data)
        return pilot.dispatch(self.home, payload)

    def read(self):
        return pilot.dispatch(self.home, dict(action="read", thread=self.key))["messages"]

    def fetched(self, key=None):
        key = key or number(10)
        item = papers._save(self.home, b"source", "chosen.tex", "chosen text", "", format="tex")
        return dict(result(10), arxiv=key, url="https://arxiv.org/abs/" + key, files=[item])

    def test_counts_order_non_entries_and_versions(self):
        for count in (0, 1, 2, 4, 10, 15):
            with (
                self.subTest(count=count),
                patch.object(papers.time, "sleep"),
                patch.object(
                    documents, "_arxiv", return_value=feed([number(i) for i in range(1, count + 1)])
                ) as remote,
            ):
                rows = papers.search("sample")["results"]
                self.assertEqual(
                    [r["arxiv"] for r in rows], [number(i) for i in range(1, min(count, 10) + 1)]
                )
                self.assertEqual(parse_qs(urlparse(remote.call_args.args[0]).query)["max_results"], ["10"])
                if rows:
                    self.assertEqual(rows[-1]["summary"], f"Abstract {len(rows) - 1}")
        keys = [number(1), number(1), "not-a-paper", number(1)[:-1] + "2"] + [number(i) for i in range(2, 13)]
        with patch.object(papers.time, "sleep"), patch.object(documents, "_arxiv", return_value=feed(keys)):
            rows = self.search()["results"]
            self.assertEqual([r["arxiv"] for r in rows[:3]], [number(1), number(1)[:-1] + "2", number(2)])
            self.assertEqual([r["citation"] for r in rows], list(range(1, 11)))
            self.assertEqual(self.req._resources()["paper_results"][0]["results"], rows)

    def test_local_only_keeps_full_editions_out_of_public_evidence(self):
        title = "A comparison of independent recorded samples"

        def doc(i):
            return dict(
                id=str(i),
                title=title,
                authors=["Reader"],
                parsed=True,
                kind="论文",
                arxiv=number(i),
                summary="Local metadata",
            )

        with patch.object(papers, "search", side_effect=AssertionError("local only")):
            for count in (1, 2, 4, 10, 17):
                self.tools.catalog = [doc(1), *(doc(i) for i in range(1, count + 1))]
                rows = self.search(title)["results"]
                self.assertEqual([d["id"] for d in rows], [str(i) for i in range(1, min(count, 10) + 1)])
                self.assertTrue(all("url" not in r and "citation" not in r for r in rows))
            self.assertEqual(len(self.search(number(1))["results"]), 1)
        self.assertEqual(self.req.sources, [])
        self.assertFalse(self.req.downloads)
        self.assertEqual(self.req.searches, 0)
        self.assertEqual(self.req._resources()["paper_results"][0]["location"], "project")

    def test_rate_limit_errors_and_retry(self):
        with (
            patch.object(papers.time, "sleep") as delay,
            patch.object(documents, "_arxiv", side_effect=[OSError("private data"), feed([number(1)])]),
        ):
            self.assertEqual(self.search()["results"], [])
            self.assertFalse(self.req._resources())
            self.assertEqual(self.search()["results"][0]["arxiv"], number(1))
            self.assertTrue(delay.call_args.args[0] > 0)
        with patch.object(papers, "search", return_value={"results": []}) as remote:
            self.search()
            with self.assertRaisesRegex(RunError, "3 次"):
                self.search()
            remote.assert_called_once()
        self.assertEqual(self.req.searches, 3)

    def test_global_citations_and_bounded_context(self):
        link = dict(title="Separate", url="https://example.org/article")
        with patch.object(pilot_web, "search", return_value=dict(results=[link, result(2)])):
            self.search(kind="web_search")
        rows = [
            dict(result(i), summary="x" * 1200, authors=["A" * 140] * 16, title="T" * 350)
            for i in range(1, 11)
        ]
        with (
            patch.object(papers, "search", return_value={"results": rows}),
            patch.object(papers, "fetch") as fetch,
        ):
            data = self.search()
            self.search()
            fetch.assert_not_called()
        self.assertEqual([r["citation"] for r in rows], [3, 2, *range(4, 12)])
        self.assertEqual(len(self.req._resources()["paper_results"]), 1)
        compact = pilot_papers.context(data)
        self.assertLessEqual(len(compact), 14000)
        self.assertEqual(json.loads(compact)["results"][-1]["citation"], 11)
        self.assertEqual(len(self.req.paper_results[0]["results"][-1]["summary"]), 1200)
        self.assertEqual(self.req.sources[10]["url"], rows[9]["url"])
        self.assertFalse(self.req.downloads)

    def test_pick_tenth_replay_and_manual_only(self):
        at = self.save_results()
        before = self.read()[0]
        with (
            patch.object(papers, "fetch", return_value=self.fetched()) as fetch,
            patch.object(pilot, "spawn") as worker,
        ):
            ack = self.request(at)
            self.assertEqual(self.request(at), ack)
            fetch.assert_called_once_with(self.home, number(10))
            worker.assert_not_called()
        after = self.read()[0]
        self.assertEqual(len(self.read()), 1)
        self.assertEqual(before["text"], after["text"])
        self.assertEqual(before["card"]["sources"], after["card"]["sources"])
        self.assertEqual(before["card"]["paper_results"], after["card"]["paper_results"])
        self.assertEqual(len(after["card"]["papers"]), 1)
        self.assertEqual(after["card"]["papers"][0]["citation"], 10)
        self.assertEqual(after["files"], [dict(name="chosen.tex")])
        pin = after["card"]["papers"][0]["files"][0]
        item = pilot.dispatch(self.home, dict(action="commission_file", thread=self.key, at=at, **pin))
        self.assertEqual(item["content"], "chosen text")
        self.assertFalse(list(self.home.rglob("references.sqlite3")))

    def test_invalid_hidden_and_readonly_never_fetch(self):
        at = self.save_results()
        with pilot._store(self.home) as db:
            other = pilot._thread(db, "", "", create=True)["id"]
            pilot_drafts.save(
                db,
                self.key,
                None,
                {
                    "type": "research",
                    "sources": [result(1)],
                    "paper_results": [dict(location="project", results=[dict(result(1), citation=1)])],
                },
                "Local",
            )
            local = db.execute("SELECT MAX(id) FROM messages").fetchone()[0]
        with patch.object(papers, "fetch") as fetch:
            for citation in (True, 0, -1, 11, 1.5, "1", None):
                with self.assertRaises(RunError):
                    self.request(at, citation)
            for extra in (dict(url="https://example.org"), dict(thread=other), dict(thread="")):
                with self.assertRaises(RunError):
                    self.request(at, **extra)
            with self.assertRaises(RunError):
                self.request(local, 1)
            with pilot._store(self.home) as db:
                db.execute("UPDATE preferences SET access='read'")
            with self.assertRaisesRegex(RunError, "只读"):
                self.request(at)
            with pilot._store(self.home) as db:
                db.execute("UPDATE preferences SET access='confirm'")
                db.execute("UPDATE threads SET handoff=? WHERE id=?", (at, self.key))
            with self.assertRaises(RunError):
                self.request(at)
            fetch.assert_not_called()

    def test_handoff_and_duplicate_during_download(self):
        at = self.save_results()

        def handoff(home, key):
            self.assertEqual(key, number(10))
            with self.assertRaisesRegex(RunError, "正在获取"):
                self.request(at)
            with pilot._store(self.home) as db:
                db.execute("UPDATE threads SET handoff=? WHERE id=?", (at, self.key))
            return self.fetched()

        with patch.object(papers, "fetch", side_effect=handoff):
            with self.assertRaisesRegex(RunError, "当前对话"):
                self.request(at)
        self.assertEqual(self.read()[0]["files"], [])

    def test_missing_version_mismatch_and_retry_are_atomic(self):
        at = self.save_results()
        original = self.read()
        bad = self.fetched()
        bad["files"].append(dict(name="bad.pdf.txt", content=""))
        with patch.object(
            papers,
            "fetch",
            side_effect=[RunError("interrupted"), self.fetched(number(1)), bad, self.fetched()],
        ) as fetch:
            for _ in range(3):
                with self.assertRaises(RunError):
                    self.request(at)
                self.assertEqual(self.read(), original)
            self.assertEqual(self.request(at)["papers"][0]["citation"], 10)
            self.assertEqual(fetch.call_count, 4)

    def test_turn_download_budget_and_attachment_ceiling(self):
        with patch.object(papers, "fetch", side_effect=[self.fetched(number(i)) for i in (1, 2)]) as fetch:
            for i in (1, 2):
                self.req._research(dict(kind="paper_fetch", key=number(i)), self.tools, "", "", 1, [])
            with self.assertRaisesRegex(RunError, "两篇"):
                self.req._research(dict(kind="paper_fetch", key=number(3)), self.tools, "", "", 1, [])
            self.assertEqual(fetch.call_count, 2)
        at = self.save_results()
        with pilot._store(self.home) as db:
            db.execute(
                "UPDATE messages SET names=?,files=? WHERE id=?",
                (
                    json.dumps([{"name": f"{i}.tex"} for i in range(8)]),
                    json.dumps([{"name": f"{i}.tex", "content": "sample"} for i in range(8)]),
                    at,
                ),
            )
        with patch.object(papers, "fetch") as fetch:
            with self.assertRaisesRegex(RunError, "8 个"):
                self.request(at)
            fetch.assert_not_called()

    def tearDown(self):
        self.assertFalse(list(self.home.rglob("runtime.sqlite3")))
