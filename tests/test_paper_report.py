"""Project-free report fixtures. No files from any proof workspace are opened."""

from copy import deepcopy
import json
import unittest
from unittest.mock import patch

from tenon_runtime import paper_report as paper, tex_report as tex
from tenon_runtime.report_markup import Reader, markdown_paper


def sample():
    # Each proof identity is unique. The scheduled edge to 'unused' is intentional.
    statements = {
        "d": r"记 $S(x,y)=x+y$。下文所有变量均取实数值。",
        "l": r"若 $x\geq 0$ 且 $y\geq 0$，则 $S(x,y)\geq 0$。",
        "a": r"若 $u\geq 0$，则 $S(u,u)\geq 0$。",
        "b": r"若 $u\geq 0$，则 $S(u,1)\geq 0$。",
        "c": r"对所有 $x,y$ 都有 $S(x,y)>0$。",
        "z": r"若 $S(x,y)>0$，求 $x$ 的最小值。",
        "unused": "仅出现在计划中的旧分支",
    }
    goals = {}
    branches = {}
    targets = {}
    records = {}
    calls = {"d": [], "l": ["d"], "a": ["l"], "b": ["l"], "c-refutation": ["d"], "unused": []}
    route = {
        "l": "两个加数均非负。对第二个加数应用加法的保序性，得到 $x+y\\geq x\\geq 0$。",
        "a": "将两个加数均取为 $u$，两项非负性同由条件 $u\\geq 0$ 给出。",
        "b": "取 $x=u$、$y=1$。第二项非负，故引理仍适用。",
    }
    status = {"c": "refuted", "z": "blocked"}
    items = []
    for key in statements:
        goals[key] = dict(statement=statements[key], proof="w#" + key)
        if key == "c":
            goals["c-refutation"] = dict(statement="否定断言", proof="w#c-refutation")
        branches[key] = dict(
            statement=statements[key],
            via=route.get(key),
            children=["unused"] if key == "a" else [],
            status=status.get(key, "proved"),
            kind={"d": "definition", "b": "corollary"}.get(key, "lemma"),
            declaration="Example." + key,
        )
    for k, used in calls.items():
        decl = "Example." + k.replace("-", "_")
        targets[k] = dict(decl=decl, workspace="w", file="Example.lean")
        records["w#" + k] = dict(
            decl=decl,
            file="Example.lean",
            node=k,
            passed=True,
            binding=dict(literal_statement=goals[k]["statement"]),
            calls=["w#" + dep for dep in used],
        )
    for k in ("a", "b", "c", "z"):
        actual = k if k != "c" else "c-refutation"
        ev = (
            dict(proof="w#" + actual, decl=targets.get(actual, {}).get("decl"), file="Example.lean")
            if k != "z"
            else {}
        )
        items.append(
            dict(
                goal=k,
                statement=statements[k],
                status=status.get(k, "proved"),
                evidence=ev,
                declaration=ev.get("decl"),
                via=route.get(k),
                steps=[route[k]] if k in route else [],
                reason="缺少对另一加数的限制。" if k == "z" else "",
            )
        )
    data = dict(
        id="typeset-sample",
        title="实数加法的保序性（合成样张）",
        accepted=False,
        integrity=False,
        items=items,
        can_export=False,
        assumptions=r"只用实数的序与加法运算律。",
        proof_note=r"""研究两个实数之和的符号。先从逐项非负出发，再检验去掉条件后能否保留严格不等式。本文来自**合成记录**，用于检查排版与引用。

| 记号 | 含义 |
| --- | --- |
| $S(x,y)$ | 两数之和 |
| $|x|$ | 绝对值 |

比较时使用下式。参见 \eqref{eq:order}。

$$
x+y\geq x+0=x \label{eq:order}
$$""",
        counterexample_note=r"取 $x=y=0$，即有 $S(x,y)=0$，与严格不等式矛盾。",
    )
    return data, branches, goals, targets, records


def article():
    data, branches, goals, targets, records = sample()
    paper.bind_calls(branches, data["items"], goals, targets, records, {"c": "negative"})
    data["article"] = paper.compose(data, branches)
    return data, branches


class Paper(unittest.TestCase):
    def test_verified_paths_and_deduplication(self):
        data, branches = article()
        original = deepcopy(data)
        doc = data["article"]
        printed = json.dumps(doc, ensure_ascii=False)
        self.assertNotIn("旧分支", printed)
        self.assertEqual(printed.count("将两个加数均取为"), 1)
        self.assertEqual([row["goal"] for row in doc["appendix"]], ["d", "l", "a", "b", "c", "z"])
        self.assertEqual(
            [row["uses"] for row in doc["appendix"]], [[], ["node1"], ["node2"], ["node2"], ["node1"], []]
        )
        md = "\n".join(markdown_paper(data))
        pdf = tex.document(data, branches).decode()
        for text in [md, pdf]:
            self.assertNotIn("旧分支", text)
            self.assertIn("否定结论", text)
            self.assertIn("受阻中", text)
            self.assertIn("缺少对另一加数的限制", text)
            self.assertLess(text.index("预备引理"), text.index("主定理"))
            self.assertIn("推论", text)
            self.assertNotIn("eq:order", text)
        self.assertEqual(md.count("### 引理 1"), 1)
        self.assertIn("[引理 1](#node2)", md)
        self.assertIn(r"\hyperlink{node2}{引理 1}", pdf)
        self.assertIn(r"\hyperlink{eq1}{(1)}", pdf)
        self.assertIn(r"\begin{longtable}", pdf)
        self.assertNotIn("**", pdf)
        self.assertEqual(data, original)

    def test_stale_missing_and_cyclic_proofs_are_not_replaced_by_plan_edges(self):
        for case in ("decl", "text", "file", "call", "cycle", "pass", "unbound", "negative"):
            with self.subTest(case=case):
                data, b, g, t, r = sample()
                if case == "decl":
                    r["w#l"]["decl"] = "Other"
                if case == "text":
                    r["w#l"]["binding"]["literal_statement"] = "other"
                if case == "file":
                    r["w#l"]["file"] = "Other.lean"
                if case == "call":
                    r["w#a"]["calls"] = r["w#b"]["calls"] = []
                if case == "cycle":
                    r["w#l"]["calls"] = ["w#a"]
                if case == "pass":
                    r["w#l"]["passed"] = False
                if case == "unbound":
                    r.pop("w#l")
                paper.bind_calls(b, data["items"], g, t, r, {} if case == "negative" else {"c": "neg"})
                if case == "negative":
                    self.assertNotIn("checked", b["c"])
                else:
                    self.assertNotIn("l", paper.article_order(data["items"], b))
                self.assertNotIn("unused", paper.article_order(data["items"], b))

    def test_markup_boundaries(self):
        r = Reader("fixture", {}, {})
        source = r"""### 接口

- **第一项**
  - *第二项* 与 \* 字符
  - `$no$`

```text
$unchanged$ **verbatim**
```
| 输入 | 标签 |
|---|---|
| $|x|$ | a\|b |
$$\input{unsafe}$$
$$\frac{1}{2}$$"""
        blocks = r.blocks(source)
        r.finish()
        text = tex._tex_blocks(blocks, set())
        self.assertIn(r"\textbf{第一项}", text)
        self.assertIn(r"\emph{第二项}", text)
        self.assertIn(r"\begin{longtable}", text)
        self.assertNotIn(r"\input", text)
        self.assertIn("公式待核对", text)
        self.assertIn(r"\frac{1}{2}", text)
        self.assertIn("a|b", text)
        self.assertIn(r"\$unchanged\$", text)
        self.assertEqual([b.get("depth") for b in blocks if b["type"] == "list"], [0, 1, 1])

    def test_partial_delivery_needs_current_checks_and_disambiguates_labels(self):
        from tenon_runtime.monitor_report import _reports

        data, branches, goals, targets, records = sample()
        items = data.pop("items")
        data.update(branches=branches, verdict="refuted")
        records["w#b"]["source_hash"] = "a" * 64
        records["w#b"]["binding"]["literal_statement"] = "earlier"
        paper.bind_calls(branches, items, goals, targets, records, {"c": "negative"})
        self.assertNotIn("checked", branches["b"])
        result = _reports(data, items, document=True)
        self.assertEqual(
            [row["status"] for row in result["items"]], ["proved", "review", "refuted", "blocked"]
        )
        self.assertNotIn("verdict", result)
        self.assertNotIn("counterexample_note", result)
        self.assertNotIn("Example.b", json.dumps(result["article"], ensure_ascii=False))
        records["w#b"]["binding"]["literal_statement"] = goals["b"]["statement"]
        paper.bind_calls(branches, items, goals, targets, records, {"c": "negative"})
        self.assertEqual(branches["b"]["verified_source"], "a" * 64)
        self.assertIn("a" * 64, "\n".join(markdown_paper(_reports(data, items, document=True))))
        paper.bind_calls(branches, items, goals, targets, {}, {})
        for key in ("checked", "verified_source", "uses"):
            self.assertNotIn(key, branches["b"])
        unconfirmed = _reports(data, items, document=True)
        text = "\n".join(markdown_paper(unconfirmed))
        self.assertIn("待复核", text)
        self.assertNotIn("断言的否定成立", text)
        self.assertNotIn("主定理与证明", text)
        self.assertNotIn("证明思路", text)
        self.assertNotIn("a" * 64, text)
        reader = Reader(
            "test", {"a": "1", "b": "2", "d": "3"}, {"a": "定理 1", "b": "定理 2", "d": "D01 name"}
        )
        self.assertEqual(reader.inline("[[claim:定理]]"), [["text", "未收录的命题"]])
        self.assertEqual(reader.inline("[[claim:D01]]"), [["ref", "D01 name", "node3"]])

    def test_markdown_preserves_math_bars_and_separates_raw_anchors(self):
        data, _ = article()
        text = "\n".join(markdown_paper(data))
        self.assertIn(r"$\vert{}x\vert{}$", text)
        self.assertIn("</a>\n\n### 引理 1", text)
        from tenon_runtime.report_markup import md_inline

        self.assertEqual(md_inline([["math", r"\|x\|", 0]], table=True), r"$\Vert{}x\Vert{}$")

    def test_bad_equation_only_demotes_itself(self):
        data, branches = article()
        serial = next(
            t[3]
            for s in data["article"]["sections"]
            for b in s["blocks"]
            for t in b.get("text", [])
            if t[0] == "math" and t[2]
        )
        with patch.object(tex, "_compile", side_effect=[tex._BadFormula(serial), b"%PDF-sample"]):
            source = tex.render(data, branches, stats=False, source=False)["delivery.tex"].decode()
        self.assertEqual(source.count("公式待核对"), 1)
        self.assertIn(r"\(S(x,y)\geq 0\)", source)
        self.assertNotIn("部分公式不兼容", source)

    def test_long_equation(self):
        formula = " + ".join(f"x_{{{i}}}" for i in range(40))
        self.assertIn(r"\begin{aligned}", tex._spread(formula))
        self.assertEqual(tex._spread(r"\left(" + formula + r"\right)"), r"\left(" + formula + r"\right)")
