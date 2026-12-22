"""Home project reads on temporary journals only. Never connect to a model."""

from contextlib import nullcontext
from datetime import datetime, timedelta
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch
from uuid import uuid4

from tenon_runtime import monitor_data, pilot, pilot_projects, pilot_web, references
from tenon_runtime.pilot_tools import PilotTools
from tenon_runtime.state import Journal, RunError, encode, now


class HomeProjectTests(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name).resolve()
        self.db = Journal.new(self.home)
        self.db.init(
            SimpleNamespace(goal="root"),
            "",
            dict(request="prove", title="Sample problem", input="problem", mode="economy", plan="plan.json"),
        )
        self.db.project.mkdir()
        self.goals = dict(
            root=dict(kind="group", statement="Root", children=["a", "b"]),
            a=dict(kind="leaf", statement="My very long private theorem statement", blocked="missing lemma"),
            b=dict(kind="leaf", statement="private@example.org /Users/hidden/path"),
            hidden=dict(kind="leaf", statement="unreachable node"),
        )
        (self.db.project / "plan.json").write_text(encode(dict(goals=self.goals)))
        self.run = self.db.id
        self.tools = PilotTools(self.home, "", [], f"Inspect [{self.run}]", {"access": "read"})

    def op(self, section, key="", query="", start=0):
        return dict(kind="inspect_project", run=self.run, section=section, key=key, query=query, start=start)

    def inspect(self, *args, **kw):
        return self.tools.lookup(self.op(*args, **kw))["result"]

    def test_scope_readonly_and_sources(self):
        original = self.db.database.read_bytes()
        self.tools.lookup(dict(kind="lookup", scope="projects", query="Sample"))
        self.assertEqual(self.tools.project_sources[0]["run"], self.run)
        self.assertEqual(self.inspect("overview")["goals"], 3)
        self.assertEqual(self.inspect("overview")["blocked"], 1)
        self.assertEqual(self.inspect("claims", "root")["items"][0]["depends"]["items"], ["a", "b"])
        (item,) = self.inspect("claims", "a")["items"]
        self.assertEqual(item["used_by"]["items"], ["root"])
        result = self.inspect("blocked")
        self.assertEqual(result["items"][0]["blocked"], "missing lemma")
        self.assertEqual(self.tools.project_sources[0]["key"], "a")
        self.assertNotIn("hidden", encode(self.inspect("claims")))
        self.assertNotIn("example.org", encode(self.tools.project_sources))
        self.assertFalse([s for s in self.tools.project_sources if s["kind"] == "project"])
        self.assertFalse((self.db.path / "references.sqlite3").exists())
        self.assertEqual(self.db.database.read_bytes(), original)
        with self.assertRaises(RunError):
            pilot_web.check_query("My very long private theorem statement", self.tools, [], [])

    def test_denied_unsupported_and_project_scoped_queries(self):
        for op in [
            self.op("lean", "../config"),
            self.op("delete"),
            self.op("claims", "hidden"),
            self.op("claims", start=True),
            dict(kind="find_verified", run="", query=""),
            dict(kind="project_trends", weeks=13),
            dict(kind="project_trends", weeks=True),
            dict(self.op("overview"), run="../projects"),
        ]:
            with self.subTest(op=op), self.assertRaises(RunError):
                self.tools.lookup(op)
        with patch.object(monitor_data, "_local_owner", return_value=False):
            with self.assertRaises(RunError):
                self.inspect("overview")
            self.assertEqual(self.tools.lookup(dict(kind="project_trends", weeks=1))["weeks"][0]["active"], 0)
        with self.assertRaises(RunError):
            PilotTools(self.home, self.run, [], "Show all").lookup(self.op("overview"))
        self.assertFalse(self.tools.project_sources)

    def test_home_links_are_scoped_to_actual_accessible_reply_sources(self):
        other = Journal.new(self.home)
        other.init(SimpleNamespace(goal="a"), "", {"plan": "plan.json"})
        other.project.mkdir()
        (other.project / "plan.json").write_text(encode(dict(goals={"a": self.goals["a"]})))
        ids = (self.run, other.id)

        def links(text):
            sources = [dict(kind="delivery", run=run) for run in ids]
            m = dict(role="pilot", text=text, card=dict(project_sources=sources))
            pilot_projects.link_claims(self.home, [m])
            return [(r["run"], r["key"]) for r in m.get("claim_refs", [])]

        self.assertEqual(links("[[claim:a]] [[claim:b]] [[claim:hidden]]"), [(self.run, "b")])
        self.assertEqual(links(f"[[project:{other.id}:claim:a]]"), [(other.id, "a")])
        self.assertFalse(links(f"[[project:{other.id}:claim:b]]"))
        self.assertFalse(links("[[project:19990101-000000-0123456789:claim:a]]"))
        with patch.object(monitor_data, "_local_owner", return_value=False):
            self.assertFalse(links(f"[[project:{other.id}:claim:a]] [[claim:b]]"))
        # A deleted source must not silently redirect an ambiguous old link.
        (other.project / "plan.json").unlink()
        self.assertFalse(links("[[claim:a]]"))
        self.assertEqual(links(f"[[project:{self.run}:claim:a]]"), [(self.run, "a")])

    def test_inline_targets_survive_source_limit_and_follow_up_without_tool_replay(self):
        self.inspect("claims", "a")
        self.tools._cite(
            {}, [dict(kind="claim", run=f"20000101-000000-{i:010x}", key="a") for i in range(12)]
        )
        self.assertEqual(len(self.tools.project_sources), 10)
        text = f"[[project:{self.run}:claim:a]]"
        card = pilot_projects.claim_scope(
            dict(project_sources=self.tools.project_sources), text, self.tools.project_runs, []
        )
        self.assertEqual(card["claim_runs"], [self.run])
        new = pilot_projects.claim_scope(None, text, set(), [dict(card=card), dict(role="user")])
        m = dict(role="pilot", text=text, card=new)
        pilot_projects.link_claims(self.home, [m])
        self.assertEqual(m["claim_refs"][0]["run"], self.run)
        self.assertIsNone(pilot_projects.claim_scope(None, text, set(), []))

    def test_references_have_real_lines_without_indexing(self):
        self.assertEqual(self.inspect("papers")["items"], [])
        self.assertFalse((self.db.path / "references.sqlite3").exists())
        article = "Test manuscript\nTheorem 1. A theorem\nArgument at line three\npassword=my-secret"
        info = references.dispatch(
            self.home,
            dict(run=self.run, action="upload", file=dict(name="memo.txt", content=article), auto=False),
        )
        path = self.db.path / "references.sqlite3"
        before = path.read_bytes()
        with patch.object(references, "_upgrade", side_effect=AssertionError):
            (record,) = self.inspect("papers", query="Argument")["items"]
            self.assertEqual(record["line"], 3)
            result = self.inspect("papers", key=record["id"], start=3)
            self.assertEqual(result["lines"][0], "Argument at line three")
            self.assertNotIn("my-secret", encode(result))
            ref = self.tools.project_sources[0]
            self.assertEqual((ref["kind"], ref["key"], ref["line"]), ("reference", info["id"], 3))
            self.assertEqual(ref["digest"], info["files"][0]["digest"])
            edition = info["id"] + ":" + ref["digest"]
            self.assertEqual(self.inspect("papers", key=edition, start=3)["lines"], result["lines"])
            with self.assertRaises(RunError):
                self.inspect("papers", key=info["id"] + ":" + "a" * 64, start=3)
        self.assertEqual(before, path.read_bytes())
        path.rename(path.with_suffix(".old"))
        path.symlink_to(path.with_suffix(".old"))
        with self.assertRaises(RunError):
            self.inspect("papers")

    def test_chat_permission_is_scoped_to_user_request_thread_and_connection(self):
        with pilot._store(self.home) as db:
            for run, archived, route, text in [
                (self.run, False, None, "allowed /Users/someone/private"),
                (self.run, False, "api:0123456789abcdef:other", "unrelated-api"),
                (self.run, True, None, "archived"),
                ("", False, None, "other chat"),
            ]:
                thread = pilot._thread(db, run, "", create=True)["id"]
                db.execute(
                    "UPDATE threads SET archived=?,session_model=? WHERE id=?", (archived, route, thread)
                )
                db.execute(
                    "INSERT INTO messages(thread,time,role,text,files) VALUES(?,?,?,?,?)",
                    (thread, now(), "user", text, encode([dict(name="secret", content="private file")])),
                )
        for text in [
            f"Review progress [{self.run}]",
            f"不要查看对话 [{self.run}]",
            "show project chat",
            f"Do not read chat for {self.run}",
            f"> read chat {self.run}",
            f"阅读以下内容：`查看对话 {self.run}`",
        ]:
            with self.subTest(text=text), self.assertRaises(RunError):
                PilotTools(self.home, "", [], text).lookup(self.op("chat"))
        for text in [f"查看项目对话 [{self.run}]", "Show chat for Sample problem"]:
            tools = PilotTools(self.home, "", [], text)
            (item,) = tools.lookup(self.op("chat"))["result"]["items"]
            self.assertEqual(item["excerpt"], "allowed …")
            self.assertEqual(tools.project_sources[0]["message"], 1)
            self.assertNotIn("private file", encode(tools.private_results))

    def test_local_weeks_use_deltas_and_partial_coverage(self):
        today = datetime.now().astimezone()
        monday = today - timedelta(days=today.weekday())
        with self.db.connect(write=True) as db:
            db.execute("DELETE FROM events")
            for days, kind, data in [
                (-15, "token_usage", dict(thread_id="sample", total=100)),
                (-7, "model_request", {}),
                (-7, "token_usage", dict(thread_id="sample", total=150)),
                (0, "model_request", {}),
                (0, "token_usage", dict(thread_id="sample", total=160)),
                (0, "token_usage", dict(thread_id="sample", total=160)),
                (0, "accepted", {}),
                (0, "state", dict(state="completed")),
                (0, "state", dict(state="completed")),
            ]:
                day = (monday + timedelta(days=days)).isoformat()
                db.execute("INSERT INTO events(kind,time,data) VALUES(?,?,?)", (kind, day, encode(data)))
        result = self.tools.lookup(dict(kind="project_trends", weeks=2))
        first, second = result["weeks"]
        self.assertEqual((first["tokens"], second["tokens"]), (50, 10))
        self.assertEqual((second["created"], second["calls"], second["accepted_events"]), (1, 1, 1))
        self.assertEqual(second["completed"], 1)
        self.assertEqual(second["projects"][0]["run"], self.run)
        self.assertNotIn("thread_id", encode(result))

    def test_examples_are_excluded_until_explicitly_named_by_id(self):
        trend = dict(kind="project_trends", weeks=1)
        search = dict(kind="find_verified", run="", query="missing")
        for manifest in ({"imports": {"demo": self.run}}, {"exampleHistory": [self.run]}):
            (self.home / "collections.json").write_text(
                encode(dict(version=1, groups=[], members={}, **manifest))
            )
            for message in ("Review my work", f"[[{self.run}]]", f"wrong ID [{self.run}x]"):
                tools = PilotTools(self.home, "", [], message)
                self.assertNotIn("requested_projects", tools.context([], fresh=True))
                self.assertEqual(tools.lookup(trend)["weeks"][0]["active"], 0)
                self.assertEqual(tools.lookup(search)["scanned"], 0)
                with self.assertRaises(RunError):
                    tools.lookup(dict(search, run=self.run))
            explicit = PilotTools(self.home, "", [], f"Review Sample problem [{self.run} ]")
            self.assertEqual(explicit.context([], fresh=True)["requested_projects"], [self.run])
            self.assertEqual(explicit.lookup(trend)["weeks"][0]["active"], 1)
            self.assertEqual(explicit.lookup(search)["scanned"], 1)

    def test_connection_bound_material_is_not_forwarded_to_a_new_provider(self):
        (self.home / "connections.json").write_text(
            encode(
                dict(
                    connections=[],
                    defaults={"model": "api:0123456789abcdef:other"},
                    version=1,
                )
            )
        )
        self.assertEqual(self.inspect("overview")["goals"], 3)
        for section in ("chat", "lean", "papers"):
            with self.subTest(section=section), self.assertRaisesRegex(RunError, "连接"):
                self.inspect(section)

    def test_loop_attaches_server_targets_to_the_final_reply(self):
        with pilot._store(self.home) as db:
            key = pilot._thread(db, "", "", create=True)["id"]
            req = pilot._Request(self.home, "", key, {}, language="en")
            db.execute("UPDATE threads SET pending=?,pid=? WHERE id=?", (req.token, os.getpid(), key))
            db.execute(
                "INSERT INTO messages(thread,time,role,text,request_id) VALUES(?,?,?,?,?)",
                (key, now(), "user", f"Review Sample problem [{self.run}]", uuid4().hex),
            )
        replies = [
            ("session", dict(message="", action=self.op("claims", "a"))),
            ("session", dict(message="A missing lemma.", action=dict(kind="reply", suggestions=[]))),
        ]
        with (
            patch.object(pilot, "_client", return_value=nullcontext(SimpleNamespace())),
            patch.object(req, "_turn", side_effect=replies) as turn,
        ):
            reply, card, _ = req._answer()
            self.assertIn("inspect_project", turn.call_args_list[0].args[3])
        self.assertEqual(reply, "A missing lemma.")
        self.assertEqual(card["type"], "research")
        (source,) = card["project_sources"]
        self.assertEqual((source["kind"], source["run"], source["key"]), ("claim", self.run, "a"))
        self.assertNotIn("missing lemma", encode(card))
