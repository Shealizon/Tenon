"""Synthetic, isolated histories and report-only source spans."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace as NS
from unittest import TestCase

from tenon.store import digest
from tenon_runtime import prior_index, route_review
from tenon_runtime.session import _result_stats
from tenon_runtime.state import RunError, encode
from tenon_runtime.tools import validate


class History(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        folder = Path(tmp.name).resolve()
        self.db = NS(path=folder, info=lambda: dict(config=self.cfg))
        self.project = NS(goal="root", workspaces=["w"], targets={})
        self.plan = NS(retired=set(), detached=set(), contains=lambda root, k: k == "p")
        self.archive = folder / "revisions" / "v1" / "history.json"
        self.archive.parent.mkdir(parents=True)
        node = dict(
            goal="original",
            state="done",
            proof="w#topicKey",
            decl="X.TopicKey",
            source="page-X",
            via="old route",
        )
        history = dict(version=1, checkpoint="a" * 64, nodes=[node])
        content = encode(history)
        self.archive.write_text(content)
        prior = {
            "w#topicKey": "X.TopicKey",
            **{f"w#b{i}": f"X.b{i}" for i in range(100)},
            "other#outside": "Other.outside",
        }
        self.cfg = dict(
            management="layered",
            prior_proofs=prior,
            prior_versions={"w#topicKey": 1},
            prior_goals={"w#topicKey": "original"},
            revisions=[dict(version=1, checkpoint="a" * 64, history_digest=digest(content.encode()))],
        )

    def test_scope_search_ranking_and_replay(self):
        def page(q="", offset=0):
            validate("task.context", dict(view="history", query=q, offset=offset))
            return prior_index.page(self.db, self.project, self.plan, "p", q, offset)

        self.assertEqual(page()["total"], 101)
        self.assertEqual(page(offset=page()["next_offset"])["candidates"][0]["ref"], "w#b7")
        self.assertEqual(page("page-X")["candidates"][0]["via"], "old route")
        self.assertEqual(page("original")["candidates"][0]["decl"], "X.TopicKey")
        self.assertEqual(page("outside")["total"], 0)
        ranked = prior_index.ranked(self.cfg["prior_proofs"], self.cfg, dict(source="topic"), "p")
        self.assertEqual(list(ranked)[-1], "w#topicKey")
        self.archive.write_text(self.archive.read_text().replace("old route", "modified"))
        self.assertNotIn("via", page("TopicKey")["candidates"][0])
        self.cfg["revision_contract"] = dict(sources=[dict(proof="w#topicKey", mode="exclude")])
        self.assertFalse(page("TopicKey")["candidates"])
        with self.assertRaises(RunError):
            page(offset=-1)
        self.plan.detached.add("p")
        with self.assertRaises(RunError):
            page()

    def test_returned_spans_are_not_evidence(self):
        stats = _result_stats(
            "source.read",
            dict(label="tag"),
            dict(
                source="paper.tex",
                version="v",
                proof=[dict(start=6, end=15)],
                excerpt=[[3, "hidden"], [6, "body"], [7, "line"]],
            ),
        )
        self.assertNotIn("hidden", encode(stats))
        self.assertEqual(stats["source_ranges"]["lines"], [[3, 3], [6, 7]])
        row = dict(
            id=2,
            agent="manager:p",
            data=json.dumps(dict(task="p", tool="source.read", outcome="success", **stats)),
        )
        db = NS(rows=lambda query: [row])
        self.plan.goals = {
            "p": dict(
                source="p1", steps=["apply dep", "extra"], routes=[dict(version=1, reason="new constraints")]
            )
        }
        self.plan.walk = lambda root: [("p", 0, False)]
        self.plan.states = {"p": "waiting", "dep": "prove"}
        self.plan.premises = lambda k: ["dep"]

        def trace(version):
            return list(
                route_review.trace(
                    db, self.plan, "root", {}, dict(dep=dict(state="conditional")), dict(sha256=version)
                )
            )[0]

        p = trace("v")
        self.assertEqual(p["status"], "待核验")
        self.assertEqual(p["steps"][0]["mentions"], ["dep"])
        self.assertEqual(p["reads"][0]["event"], 2)
        self.assertFalse(trace("changed")["reads"])
        text = "\n".join(route_review.render([p]))
        for marker in ["仅条件通过", "未标明独立核验项", "已替换"]:
            self.assertIn(marker, text)
