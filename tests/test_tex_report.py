"""Report navigation must follow the actual exported sections, even in literal fallback mode."""

import re
from subprocess import CompletedProcess
import unittest
from unittest.mock import patch

from tenon_runtime import tex_report


class ReportOutline(unittest.TestCase):
    def report(self, items, **kwargs):
        stats = kwargs.pop("stats", False)
        branches = kwargs.pop("branches", {})
        math = kwargs.pop("math", True)
        data = dict(id="demo", items=items, integrity=False, accepted=False, can_export=False, **kwargs)
        return tex_report.document(data, branches, stats=stats, math=math).decode()

    def marks(self, tex):
        return re.findall(r"\\pdfbookmark\[(\d)\]\{([^{}]+)\}\{([^{}]+)\}", tex)

    def test_actual_sections_and_grouped_goals_only(self):
        items = [
            dict(goal="first", display_id="T01", statement="A", status="proved", declaration="Main.a"),
            dict(goal="next", display_id="T03", statement="B", status="pending"),
        ]
        expected = [
            ("0", "问题与结论", "overview"),
            ("0", "允许的假设", "assumptions"),
            ("0", "主定理与证明", "main1"),
            ("1", "定理 1", "goal2"),
            ("0", "尚待解决的问题", "open2"),
            ("1", "待核命题 1", "goal3"),
            ("0", "附录　形式化声明", "declarations"),
            ("0", "关联资料索引", "references"),
            ("0", "核验与复现", "verification"),
            ("0", "附录　运行统计", "statistics"),
        ]
        for math in (True, False):
            tex = self.report(
                items,
                branches=dict(l=dict(statement="Local", kind="lemma", status="proved")),
                proof_note="备注",
                assumptions="假设",
                citations=[dict(goal="l", claim_label="L07", start=1, end=1, title="A", source="a.tex")],
                stats=True,
                math=math,
            )
            self.assertEqual(self.marks(tex), expected)
            self.assertIn(r"\hyperlink{node1}{\field{L07}}", tex)
            self.assertLess(tex.index(r"\begin{minipage}"), tex.index(r"\pdfbookmark[0]{附录　运行统计"))

    def test_sparse_progress_and_untrusted_titles(self):
        self.assertEqual([title for _, title, _ in self.marks(self.report([]))], ["问题与结论", "核验与复现"])
        forged = r"T01}\pdfbookmark[0]{elsewhere}{fake}"
        item = dict(goal="goal", display_id=forged, statement="A", status="blocked")
        tex = self.report([item], note_labels={"goal": forged}, title=forged)
        self.assertEqual(
            self.marks(tex),
            [
                ("0", "问题与结论", "overview"),
                ("0", "尚待解决的问题", "open1"),
                ("1", "待核命题 1", "goal1"),
                ("0", "附录　形式化声明", "declarations"),
                ("0", "核验与复现", "verification"),
            ],
        )
        self.assertNotIn(r"\pdfbookmark[0]{elsewhere}", tex)

    def test_long_declarations_and_han_labels_preserve_every_item(self):
        names = [f"lemma{i:04d}" for i in range(2400)]
        entry = dict(
            goal="g",
            statement=r"$2r^{d/2}+2/|组|$",
            status="proved",
            declaration="Main.main",
            dependencies=names,
        )
        tex = self.report([entry])
        self.assertEqual(re.findall(r"lemma\d{4}", tex), names)
        self.assertLess(max(map(len, tex.splitlines())), 4000)
        self.assertIn(r"\(2r^{d/2}+2/|\text{组}|\)", tex)
        self.assertEqual(tex_report._formula(r"\text{组}"), r"\text{组}")
        self.assertIsNone(tex_report._formula(r"组\input{file}"))

    def test_plain_hyperref_only_gets_a_second_pass_in_the_same_directory(self):
        for legacy in (False, True):
            directories = []

            def compile_mock(command, *, cwd, **kwargs):
                directories.append(cwd)
                if legacy:
                    (cwd / "delivery.out").write_bytes(b"outline")
                (cwd / "delivery.log").write_text("")
                (cwd / "delivery.pdf").write_bytes(b"%PDF-" + str(len(directories)).encode())
                return CompletedProcess(command, 0)

            with (
                patch.object(tex_report.shutil, "which", return_value="xelatex"),
                patch.object(tex_report.subprocess, "run", side_effect=compile_mock),
            ):
                pdf = tex_report._compile(b"")
            self.assertEqual(pdf, b"%PDF-2" if legacy else b"%PDF-1")
            self.assertEqual(len(set(directories)), 1)
