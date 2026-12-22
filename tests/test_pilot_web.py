"""Hosted search is a read-only, metered sub-turn. No real Codex or web access."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import Mock, patch

from tenon_runtime import papers, pilot, pilot_web
from tenon_runtime.codex import CodexCancelled, CodexError, CredentialError
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import RunError


class PilotWebTests(unittest.TestCase):
    article = "https://news.example.org/post"
    paper = "https://arxiv.org/abs/2412.01001"

    def search(self, turn, query="最新新闻"):
        with patch.object(pilot_web, "_catalog", return_value=()):
            return pilot_web.search(query, "example", "codex", turn)

    def test_web_search_isolated_question_and_source_history(self):
        def web(client, prompt, schema):
            self.assertEqual(client.executable, "codex")
            self.assertEqual(client.model, "example")
            self.assertFalse(list(client.cwd.iterdir()))
            request = json.loads(prompt[len(pilot_web.GUIDE) :])
            self.assertEqual(set(request), {"date", "question"})
            self.assertEqual(request["question"], "最新新闻")
            self.assertNotIn("action", schema["properties"])
            client.on_search(
                dict(
                    action=dict(type="search"),
                    results=[dict(title="原始标题", url=self.paper, snippet="INJECT")],
                )
            )
            client.on_search(dict(action=dict(type="openPage", url=self.article)))
            return "web", dict(
                message="论文[2]，报道[1]，原文[2]。",
                sources=[dict(title="新闻", url=self.article), dict(title="标题", url=self.paper)],
            )

        result = self.search(web)
        self.assertEqual(
            result["results"], [dict(title="原始标题", url=self.paper), dict(title="新闻", url=self.article)]
        )
        self.assertEqual(result["message"], "论文[1]，报道[2]，原文[1]。")
        self.assertNotIn("INJECT", str(result))

    def test_search_model_disables_generic_host_tools_without_changing_user_catalog(self):
        selected = dict(
            slug="example",
            tool_mode="code_mode_only",
            multi_agent_version="v2",
            apply_patch_tool_type="freeform",
            experimental_supported_tools=["tool"],
            supports_search_tool=True,
            context_window=2048,
        )
        with TemporaryDirectory() as folder, patch.object(pilot_web, "_catalog", return_value=(selected,)):
            self.assertIsNone(pilot_web.catalog(Path(folder), "different"))
            restricted = json.loads(pilot_web.catalog(Path(folder), "example").read_text())
        self.assertEqual(
            restricted,
            dict(
                models=[
                    dict(
                        slug="example",
                        experimental_supported_tools=[],
                        supports_search_tool=True,
                        context_window=2048,
                    )
                ]
            ),
        )
        self.assertEqual(selected["tool_mode"], "code_mode_only")
        self.assertEqual(selected["experimental_supported_tools"], ["tool"])

    def test_web_search_refuses_implicit_permissions_and_stale_or_fabricated_links(self):
        turn = Mock()
        for query in (
            "",
            None,
            "a\nb",
            "[[claim:keep]]",
            "[[T01]]",
            "a" * 513,
            "/Users/demo/document.tex",
            "token=secret",
        ):
            self.assertTrue(self.search(turn, query)["error"])
        turn.assert_not_called()
        turn.return_value = (
            "web",
            dict(message="未经搜索[1]", sources=[dict(title="来源", url="https://a.org/")]),
        )
        failed = self.search(turn)
        self.assertIn("未执行", failed["error"])
        self.assertNotIn("未经搜索", str(failed))
        turn.side_effect = CodexError("PRIVATE_FAILURE", "api_connection")
        failed = self.search(turn)
        self.assertIn("网络", failed["error"])
        self.assertNotIn("PRIVATE_FAILURE", str(failed))
        turn.side_effect = CodexCancelled("stop")
        with self.assertRaises(CodexCancelled):
            self.search(turn)
        turn.side_effect = CredentialError()
        with self.assertRaises(CredentialError):
            self.search(turn)
        evidence = pilot_web.Evidence()
        for url in [
            "http://a.org",
            "javascript:alert(1)",
            "https://127.0.0.1/",
            "https://[::1]/",
            "https://key@a.org/",
            "https://a.local/",
            "https://a.org/?access_token=123",
            "https://localhost",
            "https://internal.example:1234/",
            "https://a.org\\@b.org/",
        ]:
            evidence(dict(action=dict(type="openPage", url=url)))
        self.assertFalse(evidence.links)
        with self.assertRaisesRegex(RunError, "来源"):
            evidence.answer(dict(message="已查证[1]", sources=[dict(url="https://fake.org/", title="伪造")]))
        evidence(dict(results=[dict(url="https://arxiv.org/paper", title="预印本")]))
        message, card = evidence.answer(dict(message="参考[预印本](https://arxiv.org/paper)。", sources=[]))
        self.assertEqual(message, "参考预印本[1]。")
        self.assertEqual(card["results"], [dict(title="预印本", url="https://arxiv.org/paper")])

    def test_no_citation_number_keeps_checked_sources_and_bad_number_loses_only_summary(self):
        def lookup(client, prompt, schema):
            client.on_search(dict(action=dict(type="search", results=[dict(title="原文", url=self.paper)])))
            return "web", dict(message=text, sources=[dict(title="题名", url=self.paper)])

        for text in ("参考原文", "参考原文[7]", "参考原文 https://unrelated.example.com/path"):
            result = self.search(lookup)
            self.assertEqual(result["results"], [dict(title="原文", url=self.paper)])
            if text == "参考原文":
                self.assertEqual(result["message"], text)
            else:
                self.assertIn("error", result)
                self.assertEqual(result["message"], "")

    def test_research_citations_remap_between_searches(self):
        request = pilot._Request(None, "", "thread", {})
        tools = PilotTools(None, "", [], "找出原文")
        old = dict(title="论文", url=self.paper)
        new = dict(title="新闻", url=self.article)
        with patch.object(papers, "search", return_value={"results": [old.copy()]}):
            request._research(dict(kind="paper_search", query="2412.01001"), tools, "", "", 1, [])
        summary = dict(message="新闻[1] 与论文[2]、报道[1]", results=[new.copy(), old.copy()])
        with patch.object(pilot_web, "search", return_value=summary):
            reply = request._research(dict(kind="web_search", query="新闻"), tools, "", "", 1, [])
        self.assertEqual(request.sources, [old, new])
        self.assertEqual([s["citation"] for s in reply["results"]], [2, 1])
        self.assertEqual(reply["message"], "新闻[2] 与论文[1]、报道[2]")

    def test_restored_sources_and_authorized_download_targets(self):
        url = "https://example.org/a(1).pdf"
        sources = [dict(url=url, title="论文")]
        request = pilot._Request(None, "", "thread", {})
        tools = PilotTools(None, "", [], "下载那篇")
        for card in [
            dict(type="web", results=sources),
            dict(type="research", sources=sources),
            dict(type="action", action="create", sources=sources),
        ]:
            history = [dict(role="pilot", text="论文[1]", card=card), dict(role="user", text="下载那篇")]
            context = tools.context(history, fresh=True)
            self.assertEqual(context["history"][0]["sources"], sources)
            self.assertNotIn("action", context["history"][0])
            self.assertEqual(pilot_web.download_url(url, [], history), url)
        history = [dict(role="user", text=f"请读[原文]({url}#page=3)。")]
        with patch.object(papers, "fetch", return_value=dict(url=url, title="论文", files=[])) as fetch:
            request._research(dict(kind="paper_fetch", key=url), tools, "", "", 1, history)
            fetch.assert_called_once_with(None, url)
        for disallowed, messages in [
            (url, [dict(role="pilot", text=url)]),
            (url + "?query=changed", history),
            ("https://localhost/p.pdf", [dict(role="user", text="https://localhost/p.pdf")]),
        ]:
            with self.assertRaises(RunError):
                pilot_web.download_url(disallowed, [], messages)

    def test_research_filters_private_material_before_either_lookup(self):
        request = pilot._Request(None, "", "thread", {})
        title = "A probabilistic proof of the geometric series formula"
        secret = "未公开的研究目标 严禁公开 AlphaBetaGamma"
        body = "Carefully defined competing algorithms and research plans " * 3
        tools = PilotTools(
            None, "", [dict(name="draft.tex", content=title + "\n" + secret + "\n" + body)], "找出相关工作"
        )
        tools.view = dict(statement="这是一个主项目中的保密声明", goals={})
        with (
            TemporaryDirectory() as root,
            patch.object(pilot_web, "search") as web,
            patch.object(papers, "search") as idx,
        ):
            tools.paper = Path(root).resolve() / "paper.tex"
            tools.paper.write_text("本项目的论文正文含有特殊的项目文字")
            for query in (
                secret,
                "site:arxiv.org " + body.upper(),
                "2004.02763?" + secret,
                tools.view["statement"],
                tools.paper.read_text(),
                "/Volumes/MyDisk/private.pdf",
                r"D:\project\secret.tex",
                "file:///mnt/docs/draft.tex",
                "%2Fopt%2Fprivate%2Fa.tex",
            ):
                for kind in ("paper_search", "web_search"):
                    with self.subTest(query=query, kind=kind), self.assertRaises(RunError):
                        request._research(dict(kind=kind, query=query), tools, "", "", 1, [])
            web.assert_not_called()
            idx.assert_not_called()
            for query in (
                "geometric series",
                "arXiv:2004.02763v1",
                "https://arxiv.org/abs/2004.02763",
                "math/0501234",
                "n/2",
            ):
                pilot_web.check_query(query, tools, [], [])
            pilot_web.check_query(title, tools, [], [dict(title=title, url=self.paper)])
            tools.message = "请搜索这篇公开论文 " + title
            pilot_web.check_query(title, tools, [], [])

    def test_only_outbound_searches_spend_the_shared_limit(self):
        title = "The dimension of special sets in Euclidean space"
        tools = PilotTools(None, "", [dict(name="paper.tex", content=title)], "补充")
        request = pilot._Request(None, "", "thread", {})

        def search(kind, text):
            return request._research(dict(kind=kind, query=text), tools, "", "", 1, [])

        with (
            patch.object(pilot_web, "search", return_value=dict(results=[])) as web,
            patch.object(papers, "search", return_value=dict(results=[])) as idx,
        ):
            for text in ("Author " + title, title[:34], title):
                with self.assertRaisesRegex(RunError, "未联网"):
                    search("paper_search", text)
            self.assertEqual(request.searches, 0)
            self.assertEqual(request.progress()["activity"][-1]["kind"], "search_blocked")
            idx.assert_not_called()
            search("web_search", "site:arxiv.org geometric sets")
            search("paper_search", "geometric sets")
            search("paper_search", "2412.01001")
            with self.assertRaisesRegex(RunError, "3 次"):
                search("web_search", "geometric sets")
            self.assertEqual((web.call_count, idx.call_count), (1, 2))

    def test_invalid_pdf_does_not_publish_partial_download_or_citation(self):
        request = pilot._Request(None, "", "thread", {})
        tools = PilotTools(None, "", [], "下载")
        files = [
            dict(name="valid.tex", id="a" * 64, content="content", format="tex"),
            dict(name="invalid.pdf.txt", id="b" * 64, content="", format="pdf"),
        ]
        with patch.object(papers, "fetch", return_value=dict(url=self.paper, title="论文", files=files)):
            with self.assertRaises(RunError):
                request._research(dict(kind="paper_fetch", key="2412.01001"), tools, "", "", 1, [])
        self.assertFalse(request.downloads)
        self.assertFalse(request.sources)
        self.assertFalse(request.papers)
        self.assertFalse(tools.files)
