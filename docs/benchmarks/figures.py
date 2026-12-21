"""Recreate the two README charts and print the resource table, using only the standard library."""

from collections import defaultdict
from decimal import Decimal, ROUND_HALF_UP
from html import escape
from pathlib import Path

from summarize import common_pairs, pair_key, records, score, total

HERE = Path(__file__).resolve().parent
INK, BLUE, GREY, MUTED = "#142942", "#2456d6", "#889cb5", "#415573"
TASKS = ("small", "medium", "large", "xl")


def show(x, digits=2):
    return f"{Decimal(x).quantize(Decimal(1).scaleb(-digits), rounding=ROUND_HALF_UP):,}"


def resources(rows):
    def key(r):
        return r["suite"], r["task"], r["round"]

    extra = {key(r): r for r in records("resources.csv")}
    selected = [
        r
        for r in rows
        if r["entry"] == "tenon"
        and r["model"] == "gpt-6.3-astra"
        and r["suite"] in ("archon", "leanflow")
        and r["task"] in TASKS
    ]
    if len(selected) != 24 or len(extra) != 24 or set(map(key, selected)) != extra.keys():
        raise ValueError("Missing or duplicate resource records")
    print("task  trials  wall_s  tokens  credits  cpu_s  peak_mib  (total / mean)")
    for task in (*TASKS, "all"):
        group = [dict(r, **extra[key(r)]) for r in selected if task in (r["task"], "all")]
        n = len(group)
        tokens, cached, output = (total(group, k) for k in ("tokens", "cached", "output"))
        fresh = tokens - cached - output
        credits = (200 * fresh + 10 * cached + 1000 * output) / 1_000_000
        print(
            task,
            f"{score(group)}/{n}",
            *(
                f"{show(v, p)} / {show(v / n, p)}"
                for v, p in [
                    (total(group, "wall_s"), 2),
                    (tokens, 0),
                    (credits, 2),
                    (total(group, "cpu_s"), 2),
                ]
            ),
            show(max(Decimal(r["peak_mib"]) for r in group)),
            sep="   ",
        )


class Chart:
    def __init__(self, title, height):
        self.lines = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="864" height="{height}" viewBox="0 0 864 {height}" role="img">',
            f"<title>{escape(title)}</title>",
            '<rect width="100%" height="100%" fill="#ffffff"/>',
            '<g font-family="Arial, Helvetica, sans-serif" font-size="16" style="font-variant-numeric:tabular-nums">',
        ]

    def text(self, x, y, value, color=INK, weight=400, end=False):
        anchor = "end" if end else "start"
        self.lines.append(
            f'<text x="{x}" y="{y}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{escape(str(value))}</text>'
        )

    def line(self, y):
        self.lines.append(f'<path d="M18 {y}H846" stroke="#dde5f0"/>')

    def bar(self, x, y, width, value, limit, label, active):
        length = float(value / limit) * width
        color = BLUE if active else GREY
        self.lines.append(
            f'<rect x="{x}" y="{y - 11}" width="{length:.2f}" height="12" rx="2" fill="{color}"/>'
        )
        self.text(x + width + 92, y, label, BLUE if active else INK, 700 if active else 400, True)

    def save(self, filename):
        (HERE / filename).write_text("\n".join(self.lines + ["</g>", "</svg>", ""]), encoding="utf8")


def paired(rows):
    chart = Chart("Single-theorem comparisons with Archon and LeanFlow", 264)
    for x, heading in [
        (20, "Framework"),
        (144, "Within budget"),
        (366, "Time on matched passes (s)"),
        (604, "Tokens on matched passes"),
    ]:
        chart.text(x, 29, heading, MUTED, 600)
    chart.line(44)
    for i, (suite, name) in enumerate([("archon", "Archon"), ("leanflow", "LeanFlow")]):
        groups = {k: [r for r in rows if r["suite"] == suite and r["entry"] == k] for k in ("tenon", suite)}
        paired = common_pairs(groups)
        n = len(paired["tenon"])
        y = 68 + 108 * i
        chart.text(
            20,
            y,
            f"{name} study   ·   {len(groups[suite])} attempts each   ·   both systems passed {n} pairs",
            MUTED,
        )
        for j, (k, label) in enumerate([("tenon", "Tenon"), (suite, name)]):
            a = not j
            y += 32
            chart.text(20, y, label, BLUE if a else INK, 700 if a else 400)
            count, size = score(groups[k]), len(groups[k])
            chart.bar(144, y, 108, count, size, f"{count}/{size}", a)
            wall, tokens = (total(paired[k], field) for field in ("wall_s", "tokens"))
            chart.bar(366, y, 125, wall, 1600, show(wall), a)
            chart.bar(604, y, 150, tokens, 2300000, show(tokens, 0), a)
        if i == 0:
            chart.line(y + 19)
        for metric in ("wall_s", "tokens"):
            matched = {pair_key(r): Decimal(r[metric]) for r in paired[suite]}
            wins = sum(Decimal(r[metric]) < matched[pair_key(r)] for r in paired["tenon"])
            print(suite, metric, "lower", wins, "/", n)
    chart.save("paired.svg")


def large(rows):
    names = {r["entry"]: r["name"] for r in records("entries.csv")}
    groups = defaultdict(list)
    for r in rows:
        if r["suite"] == "large":
            groups[r["entry"]].append(r)
    passed = [
        (total(group, "wall_s") + total(group, "verify_s"), total(group, "tokens"), names[key])
        for key, group in groups.items()
        if score(group) == len(group) == 6
    ]
    chart = Chart("Large theorems, all six attempts passed, sorted by total time", 60 + len(passed) * 31)
    for x, title in [
        (20, "All six attempts passed"),
        (243, "Time incl. independent check (s)"),
        (552, "Tokens incl. cached input"),
    ]:
        chart.text(x, 29, title, MUTED, 600)
    chart.line(44)
    for i, (wall, tokens, name) in enumerate(sorted(passed)):
        y = 70 + i * 31
        active = name == "Tenon"
        chart.text(20, y, name, BLUE if active else INK, 700 if active else 400)
        chart.bar(243, y, 187, wall, 500, show(wall), active)
        chart.bar(552, y, 202, tokens, 270000, show(tokens, 0), active)
    chart.save("large.svg")


if __name__ == "__main__":
    results = records("results.csv")
    resources(results)
    paired(results)
    large(results)
