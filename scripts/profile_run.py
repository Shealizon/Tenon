"""Measure a foreground Tenon run on macOS/Linux, without polling model clients.

python3 scripts/profile_run.py --output run.json -- tenon start --wait ...
python3 scripts/profile_run.py --output run.json --run /path/to/runs/<id>
"""

import argparse
from collections import defaultdict
from contextlib import closing
import json
import math
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tenon_runtime.assessment import process_sample
from tenon_runtime.codex import CodexError, profile_path
from tenon_runtime.proof import _memory_pressure
from tenon_runtime.report import model_stats, token_metrics
from tenon_runtime.state import Journal, home_path, RUN_ID, RunError


def measure(command, interval):
    """Aggregate snapshots over descendants, including supervisors in new sessions."""
    cpu, samples = {}, []
    failures = 0
    start = time.monotonic()
    next_pressure = start
    with subprocess.Popen(command) as child:
        while child.poll() is None:
            before = time.monotonic()
            try:
                sample = process_sample(child.pid, cpu, timeout=5)
            except (OSError, ValueError, subprocess.SubprocessError):
                failures += 1
            else:
                if sample:
                    samples.append(dict(elapsed_s=round(before - start, 3), **sample))
                    if before >= next_pressure:
                        level, swaps = _memory_pressure(sample_swap=True)
                        samples[-1].update(host_pressure=level, host_swapouts=swaps)
                        next_pressure = before + 5
            try:
                child.wait(timeout=max(0, interval - (time.monotonic() - before)))
            except subprocess.TimeoutExpired:
                continue
    counters = [s["host_swapouts"] for s in samples if s.get("host_swapouts") is not None]
    return dict(
        exit_code=child.returncode,
        elapsed_s=round(time.monotonic() - start, 3),
        interval_s=interval,
        sample_failures=failures,
        sample_count=len(samples),
        peak_rss_kib=max((s["rss_kib"] for s in samples), default=None),
        peak_host_pressure=max((s["host_pressure"] for s in samples if s.get("host_pressure")), default=None),
        host_swapouts_delta=(
            counters[-1] - counters[0] if len(counters) > 1 and counters[-1] >= counters[0] else None
        ),
        observed_cpu_s=samples[-1]["cpu_s"] if samples else None,
        samples=samples,
    )


def read_only(path):
    db = sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    db.execute("BEGIN")
    return closing(db)


def context_costs(turns):
    """Measure long Codex continuations, without modifying any conversation.

    Compare only input costs. A fully cold restart must beat the equivalent
    fresh-input budget *including* any summary work. No assumed compression ratio.
    """
    groups = {}
    for records in turns:
        for old, current in zip(records, records[1:]):
            # Use the previous observation, available before starting this turn.
            if old[0] < 32768 or old[2] != current[2]:
                continue
            key = "64k+" if old[0] >= 65536 else "32k-64k"
            group = groups.setdefault(key, dict(turns=0, input=0, cached=0, cold=0, models=set()))
            inputs, cached, model = current
            group["turns"] += 1
            group["cold"] += int(cached == 0)
            group["input"] += inputs
            group["cached"] += cached
            group["models"].add(model)
    for group in groups.values():
        models = group.pop("models")
        cost = token_metrics(group["input"], group["cached"], 0, models)
        group["cache_hit_pct"] = cost["cache_hit_pct"]
        if cost["standard_credits"] is not None:
            cold = token_metrics(group["input"], 0, 0, models)["standard_credits"]
            if cold:
                group["cold_break_even_pct"] = round(100 * cost["standard_credits"] / cold, 2)
    return groups


def rollout_usage(run, conn, home, requests):
    """Opt-in reconciliation for older journals and compactions. Never export messages."""
    turn_ids, compacted = defaultdict(set), set()
    for row in conn.execute(
        "SELECT kind,data FROM events WHERE kind IN ('turn_started','context_compacted')"
    ):
        turn = json.loads(row["data"])
        if turn.get("thread_id") and turn.get("turn_id"):
            if row["kind"] == "turn_started":
                turn_ids[turn["thread_id"]].add(turn["turn_id"])
            elif not turn.get("local"):
                compacted.add((turn["thread_id"], turn["turn_id"]))
    if not turn_ids:
        return None
    seen, metered, models = set(), set(), set()
    inp = cached = out = errors = 0
    turns, pairs = [], []
    sessions = run / "sessions"
    with read_only(home / "state_5.sqlite") as index:
        for thread, ids in turn_ids.items():
            row = index.execute("SELECT rollout_path,cwd FROM threads WHERE id=?", (thread,)).fetchone()
            if not row or not row["cwd"] or not row["rollout_path"]:
                errors += 1
                continue
            path = Path(row["rollout_path"]).resolve()
            if (
                sessions not in Path(row["cwd"]).resolve().parents
                or not any(home / sub in path.parents for sub in ("sessions", "archived_sessions"))
                or path.suffix != ".jsonl"
            ):
                errors += 1
                continue
            records, inside = {}, defaultdict(list)
            try:
                with path.open("rb") as f:
                    for line in f:
                        if b'"token_usage_record"' not in line[:180]:
                            continue
                        record = json.loads(line)
                        if record.get("type") != "token_usage_record":
                            continue
                        data = record["payload"]
                        if data.get("thread_id") != thread or data.get("turn_id") not in ids:
                            continue
                        response = data["response_id"]
                        if response in seen:
                            continue
                        u = data["usage"]
                        i, c, o = u["input_tokens"], u["cached_input_tokens"], u["output_tokens"]
                        if (
                            not response
                            or not all(type(t) is int and t >= 0 for t in (i, c, o))
                            or i < c
                            or i + o != u["total_tokens"]
                        ):
                            errors += 1
                            continue
                        inp += i
                        cached += c
                        out += o
                        models.add(data.get("model"))
                        seen.add(response)
                        metered.add((thread, data["turn_id"]))
                        # Collapse multiple responses in one turn before counting continuations.
                        t = data["turn_id"]
                        if (thread, t) in compacted:
                            inside[t].append(token_metrics(i, c, 0, [data.get("model")]))
                        a, b, previous_model = records.get(t, (0, 0, data.get("model")))
                        records[t] = (
                            a + i,
                            b + c,
                            previous_model if previous_model == data.get("model") else None,
                        )
                # Only a two-response turn with a native compaction event
                # provides an unambiguous pair. No prompts or IDs leave the log.
                pairs.extend(group for group in inside.values() if len(group) == 2)
                if len(records) == len(ids):
                    turns.append(list(records.values()))
            except (KeyError, TypeError, ValueError, OSError):
                errors += 1
    if not seen:
        return None
    return dict(
        **token_metrics(inp, cached, out, models),
        responses=len(seen),
        native_compactions=len(compacted),
        compaction_input_pairs=pairs,
        metered_requests=len(metered),
        errors=errors,
        context_costs=context_costs(turns),
        partial=errors > 0 or len(metered) != requests,
    )


def analyze(run):
    home = Path(os.environ.get("CODEX_HOME") or Path.home() / ".codex").expanduser().resolve()
    try:
        base = run.parent.parent if run.parent.name == "runs" else home_path()
        profile = profile_path(base)
        if profile and (profile / "state_5.sqlite").is_file():
            home = profile
    except (RunError, CodexError):
        pass
    with read_only(run / "runtime.sqlite3") as conn:
        row = conn.execute("SELECT id,state,config FROM run").fetchone()
        slots = json.loads(row["config"])["max_agents"]
        summary = model_stats(conn, row["state"], slots)
        metrics = summary.pop("performance")
        lean = [
            dict(tool)
            for tool in conn.execute("""
            SELECT json_extract(data,'$.tool') AS tool, count(*) AS calls,
                   sum(json_extract(data,'$.duration_ms')) AS cumulative_ms,
                   sum(json_extract(data,'$.lean_wait_ms')) AS lean_wait_ms,
                   sum(json_extract(data,'$.lean_queue_ms')) AS lean_queue_ms
            FROM events WHERE kind='tool_call'
                AND tool IN ('proof.edit','lean.check','lean.goals','proof.submit','verify.run')
            GROUP BY tool""")
        ]
        try:
            # A Codex transcript cannot account for the API portion of a mixed run.
            usage = None if "by_model" in metrics else rollout_usage(run, conn, home, summary["calls"])
        except sqlite3.Error:
            usage = None
        source = "journal" if "usage" in metrics else None
        if usage and (not usage["partial"] or usage["tokens"] >= metrics.get("usage", {}).get("tokens", 0)):
            source = "rollout"
            metrics["usage"] = usage
        return dict(id=row["id"], state=row["state"], usage_source=source, lean=lean, **summary, **metrics)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--interval", type=float, default=0.5)
    parser.add_argument("--run", type=Path)
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if bool(command) == bool(args.run):
        parser.error("specify either a foreground command after -- or an existing --run directory")
    if not math.isfinite(args.interval) or args.interval < 0.1:
        parser.error("--interval must be at least 0.1s")
    if command:
        if args.output.exists():
            parser.error("choose a new output file for each run")
        data = dict(resources=measure(command, args.interval))
    else:
        data = json.loads(args.output.read_text()) if args.output.exists() else {}
        if args.output.exists() and not ("resources" in data or "run" in data):
            parser.error("existing output is not a profile")
        run = Journal.select(home_path(), str(args.run)).path if RUN_ID.fullmatch(str(args.run)) else args.run
        result = analyze(run.expanduser().resolve())
        if data.get("run", {}).get("id", result["id"]) != result["id"]:
            parser.error("this profile already belongs to another run")
        data["run"] = result
    args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    if command:
        return data["resources"]["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
