"""Recompute the published aggregates using only Python's standard library."""

import argparse
import csv
from collections import defaultdict
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path

HERE = Path(__file__).resolve().parent


def records(name):
    with (HERE / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def total(rows, key):
    return sum(Decimal(row[key]) for row in rows)


def number(value):
    return str(value.quantize(Decimal(".01"), rounding=ROUND_HALF_UP))


def score(rows):
    return sum(r["status"] == "pass" for r in rows)


def pair_key(row):
    return row["model"], row["task"], row["round"]


def common_pairs(groups):
    """Select successful pairs by identity, not by row order or time."""
    pair_sets = [{pair_key(r) for r in rows} for rows in groups.values()]
    if len(groups) != 2 or pair_sets[0] != pair_sets[1]:
        raise ValueError("Incomplete pairing")
    common = set.intersection(
        *({pair_key(r) for r in rows if r["status"] == "pass"} for rows in groups.values())
    )
    return {name: [r for r in rows if pair_key(r) in common] for name, rows in groups.items()}


def summarize(suite, groups):
    print(f"\n[{suite}]")
    for name, rows in groups.items():
        fields = [name, f"通过 {score(rows)}/{len(rows)}"]
        if rows[0]["verified"]:
            fields.append(f"独立通过 {total(rows, 'verified')}")
        if rows[0]["nodes"]:
            fields.append(f"节点 {total(rows, 'accepted_nodes')}/{total(rows, 'nodes')}")
            fields.append(f"边 {total(rows, 'matched_edges')}/{total(rows, 'expected_edges')}")
        if suite == "root":
            fields.append(f"根提前派发 {total(rows, 'root_early')} 次")
            fields.append(f"根拒绝 {total(rows, 'root_rejections')} 次")
        print("  ".join(fields))

    paired = suite in ("archon", "leanflow")
    if paired:
        groups = common_pairs(groups)
    print("共同通过配对" if paired else "全部尝试")
    print("入口\t次数\t框架秒\t含复核秒\t响应\t总Token\t扣缓存Token\t峰值MiB")
    for name, rows in groups.items():
        if not rows:
            continue
        wall = total(rows, "wall_s")
        tokens = total(rows, "tokens")
        metered = all(r["metered"] == "1" for r in rows)
        with_review = number(wall + total(rows, "verify_s")) if all(r["verify_s"] for r in rows) else "—"
        peak = max((r["peak_mib"] for r in rows if r["peak_mib"]), key=Decimal, default="—")
        print(
            name,
            len(rows),
            number(wall),
            with_review,
            total(rows, "calls") if metered else "—",
            tokens if metered else "—",
            tokens - total(rows, "cached") if metered else "—",
            peak,
            sep="\t",
        )
        if suite == "strategy":
            print(f"  每轮平均 {number(wall / len(rows))} 秒，{tokens / len(rows)} Token")
    if paired and groups["tenon"]:
        left = groups["tenon"]
        right = groups[suite]
        for key in ("wall_s", "calls", "tokens"):
            reduction = 100 * (1 - total(left, key) / total(right, key))
            print(f"Tenon 相对 {suite} 的 {key} 降幅 {number(reduction)}%")


def main():
    rows = records("results.csv")
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("suite", "task", "model"):
        parser.add_argument("--" + key, choices=sorted({r[key] for r in rows}))
    filters = vars(parser.parse_args())
    reports = defaultdict(lambda: defaultdict(list))
    seen = set()
    for row in rows:
        key = row["suite"], row["entry"], pair_key(row)
        if key in seen:
            raise ValueError(f"Repeated measurement {key}")
        seen.add(key)
        if row["status"] == "pass" and (row["metered"] != "1" or row["verified"] == "0"):
            raise ValueError(f"Inconsistent verdict {key}")
        if all(not value or row[k] == value for k, value in filters.items()):
            reports[row["suite"]][row["entry"]].append(row)
    if not reports:
        parser.error("No matching results")
    for suite, groups in reports.items():
        summarize(suite, groups)


if __name__ == "__main__":
    main()
