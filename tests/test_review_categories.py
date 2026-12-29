"""In-memory diagnostic projection. No proof run or feedback store."""
import json
import sqlite3
import unittest
from types import SimpleNamespace as NS

from tenon.kernel_gate import STANDARD, DISCARDED_REFERENCE, axiom_diagnostics, assess
from tenon_runtime.doctor import _stalls, review_context
from tenon_runtime.protocol import doctor_request


class Classification(unittest.TestCase):
    def setUp(self):
        c = sqlite3.connect(":memory:")
        self.addCleanup(c.close)
        c.row_factory = sqlite3.Row
        c.executescript("""
            CREATE TABLE events(id INTEGER PRIMARY KEY,kind,agent,data);
            CREATE TABLE jobs(id INTEGER PRIMARY KEY,goal,state,detail);
        """)
        self.db = NS(id="synthetic", rows=lambda q, args=(): list(c.execute(q, args)))
        self.c = c

    def event(self, kind, stamp="s", **data):
        content = dict(goal="g", fingerprint=stamp, **data)
        self.c.execute("INSERT INTO events(kind,agent,data) VALUES(?,'doctor:g',?)",
                       (kind, json.dumps(content)))

    def stop(self, stamp="s", **kw):
        self.event("doctor_decision", stamp, decision="stop", detail="opinion")
        self.event("doctor_applied", stamp, decision="stop", **kw)

    def reports(self):
        return list(_stalls(self.db, "g"))

    def test_stale_advice_never_implies_stop(self):
        self.event("doctor_decision", decision="stop", detail="stale")
        self.assertEqual(self.reports(), [])

    def test_zero_wait_does_not_claim_a_failed_retry(self):
        for n in (2, 1):
            rows = [dict(source=str(i), detail="unverified") for i in range(n)]
            evidence = dict(blocked_dependencies=rows, interfaces={"0": "header"})
            facts = review_context("g", evidence, caller=True)
            self.assertEqual((facts["waiting"], facts["missing_interfaces"]), (n, n - 1))
            self.event("doctor_requested", str(n), review=facts, attempts=0)
            self.stop(str(n), caller_review=True, dependency_review=True, idle=True)
        first, last = self.reports()
        self.assertIn("等待依赖", first["title"])
        self.assertIn("从 2 项变为 1 项", last["detail"])
        self.assertIn("0 条退回", last["detail"])
        self.assertNotIn("重试", last["suggestion"])
        self.assertNotIn("unverified", str(last))
        self.assertEqual(last["fingerprint"], "stop:1")
        self.assertEqual(self.reports(), [first, last])

    def test_waits_only_compare_reports_in_the_same_mandate(self):
        for i in range(4):
            evidence = dict(blocked_dependencies=[dict(source="a"), dict(source="b" if i == 0 else "c")],
                            interfaces={"a": "declaration"})
            facts = review_context("g", evidence, caller=True, revision=2 if i == 3 else 1,
                                   targets={"a": {"header": "long" * 800 + str(i)}})
            self.assertNotIn("long", json.dumps(facts))
            self.event("doctor_requested", str(i), review=facts, attempts=0)
            self.stop(str(i), caller_review=True, dependency_review=True, idle=True)
            if i == 1:
                self.event("commission")
        first, second, third, fourth = self.reports()
        self.assertIn("b（缺少接口）", first["detail"])
        self.assertIn("声明有变化", second["detail"])
        self.assertIn("未再列出 b，不据此判断已验收", second["detail"])
        for row in third, fourth:
            self.assertNotIn("上次调用方", row["detail"])
            self.assertNotIn("声明有变化", row["detail"])

    def test_waiting_consumer_does_not_assert_a_counterexample_or_retry(self):
        row = dict(source="leaf", pending_check=True, detail="unverified")
        evidence = dict(blocked_dependencies=[row, row, dict(source="other", pending_check="true")])
        self.assertNotIn("pending_checks", review_context("g", evidence))
        facts = review_context("g", evidence, caller=True, revision=1)
        self.assertEqual((facts["waiting"], facts["pending_checks"]), (2, 1))
        for stamp, ctx in (("legacy", {}), ("new", facts), ("bad", dict(facts, pending_checks=3))):
            self.event("doctor_requested", stamp, attempts=0, review=ctx)
            self.stop(stamp, caller_review=True, dependency_review=True, idle=True)
        legacy, new, bad = self.reports()
        for item in legacy, new, bad:
            self.assertIn("调用方等待依赖", item["title"])
            self.assertIn("0 条退回", item["detail"])
            self.assertNotIn("重试", item["suggestion"])
            self.assertNotIn("unverified", str(item))
        self.assertIn("1 项原命题与其否定检查均未完成", new["detail"])
        self.assertIn("未产生核验结论", new["detail"])
        for item in legacy, bad:
            self.assertNotIn("否定检查", item["detail"])

    def test_older_flags_and_unclassified_stops(self):
        self.stop()
        self.stop("t", caller_review=True, dependency_review=True, idle=True)
        self.stop("w", caller_review=True)
        self.stop("u", reason="invalid_output")
        self.stop("v", reason="caller_timeout")
        first, wait, old, invalid, timeout = self.reports()
        self.assertEqual(first["detail"], "opinion")
        self.assertIn("等待依赖", wait["title"])
        self.assertNotIn("0 条", wait["detail"])
        self.assertEqual(first["title"], old["title"])
        self.assertIn("格式异常", invalid["title"])
        self.assertIn("超时", timeout["title"])

    def test_negative_handoff_and_unrelated_acceptance(self):
        review = review_context("g", dict(refutes="other", previous=[
            dict(id=8, revision=3, outcome="handoff", detail="no evidence")]))
        self.event("doctor_requested", review=review, attempts=1)
        self.event("accepted", stamp="another")
        self.stop()
        issue, = self.reports()
        self.assertIn("否定检查未完成", issue["title"])
        self.assertIn("未产生有效反证", issue["detail"])
        self.assertIn("交回记录 #8", issue["detail"])
        self.assertNotIn("no evidence", str(issue))

    def test_labels_do_not_change_a_gate_result(self):
        self.assertEqual(len(list(axiom_diagnostics(STANDARD))), 1)
        findings = dict(axiom_diagnostics(STANDARD | {"newAxiom", "sorryAx"}))
        self.assertEqual(findings["未允许的公理"], ["newAxiom"])
        self.assertEqual(findings["证明未完成"], ["sorryAx"])
        for extra, unused, status in (([], False, "fully_verified"), ([], True, "blocked"),
                                      (["custom"], False, "blocked"), (["custom"], True, "blocked")):
            node = NS(id="g", lean_decl_name="G", kind="theorem", depends_on=[], header_hash=None)
            row = dict(name="G", type="True", kind="theorem", value="body", refs=[],
                       localSorry=False, axioms=[*STANDARD, *extra], discarded=["H"] if unused else [],
                       external={"H": "external"})
            assess([node], {"g": row})
            self.assertEqual(node.status, status)
            self.assertEqual(DISCARDED_REFERENCE in row["invalid"], unused)

    def test_audit_only_from_last_rejection(self):
        report = "tenon verify failed (1)\n未允许的公理 custom\ng 未允许的公理 custom。g " + DISCARDED_REFERENCE + "H"
        info = dict(previous=[dict(id=1, outcome="failed", detail=report)])
        facts = review_context("g", info)
        self.assertTrue(facts["unused_dependency"] and facts["nonstandard_axioms"])
        self.assertEqual(set(facts["allowed_axioms"]), STANDARD)
        self.event("doctor_requested", attempts=1, review=facts)
        self.stop()
        issue, = self.reports()
        self.assertIn("未实际使用", issue["title"])
        self.assertIn("未允许", issue["detail"])
        for message in ("says " + report, report.replace("g ", "other "),
                        report + "\nerror: Main.lean:1:2: unknown identifier"):
            new = dict(previous=[dict(outcome="failed", detail=message), *info["previous"]])
            self.assertNotIn("unused_dependency", review_context("g", new))
        for other in (report.replace("g 未允许", "other 未允许"),
                      report.replace("g 未允许的公理 custom。", "")):
            other_facts = review_context("g", dict(previous=[dict(outcome="failed", detail=other)]))
            self.assertTrue(other_facts["unused_dependency"])
            self.assertNotIn("nonstandard_axioms", other_facts)
        prompt, _ = doctor_request("g", dict(info, review=facts, allowed=["stop"]))
        self.assertIn("允许的公理不构成拒绝原因", prompt)
        self.assertIn("unused_dependency", prompt)
