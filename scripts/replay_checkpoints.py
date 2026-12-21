"""Read-only counterfactual replay. No model, Lean, project or journal writes.

Run from the repository root via python3 -m scripts.replay_checkpoints RUN.
Freeze historical initial checks, leaf results and failures. Only reschedule
promotions for which the old runner recorded a terminal verdict.
"""

import argparse
from collections import Counter
from contextlib import closing
from datetime import datetime
import json
from pathlib import Path
import re
import sqlite3
from statistics import median

from tenon_runtime.parallel import CHECKPOINT_LIMIT, checkpoint_batch, next_limit


def read_events(run, through):
    uri = (run.expanduser().resolve() / "runtime.sqlite3").as_uri() + "?mode=ro"
    with closing(sqlite3.connect(uri, uri=True)) as db:
        stop = db.execute("select max(id) from events where id <= coalesce(?,id)", (through,)).fetchone()[0]
        rows = db.execute(
            """select id,time,kind,data from events where id<=? and kind in
            ('assigned','conditional','applying','accepted','rejected','invalidated',
             'released','superseded','awaiting_review','manager_state','model_request')
             order by id""",
            (stop,),
        )
        return stop, [(i, datetime.fromisoformat(t), k, json.loads(d)) for i, t, k, d in rows]


def observed(events):
    """Pair conditional, applying and verdict by job, never by goal alone."""
    conditions, starts, outcomes, failures = {}, {}, {}, []
    next_retry, in_retry = {}, {}
    invalidated = set()
    for i, time, kind, data in events:
        if kind == "model_request":
            if data.get("role") == "prover" and data.get("task") in in_retry:
                in_retry[data["task"]][0]["retry_requests"] += 1
            continue
        job, goal = data.get("job"), data["goal"]
        if kind == "assigned":
            if goal in next_retry:
                record = next_retry.pop(goal)
                record.update(retry_job=job, retry_requests=0)
                in_retry[goal] = (record, time)
        elif kind == "conditional":
            conditions[job] = i
            starts.pop(job, None)
        elif kind == "invalidated" and job in conditions:
            invalidated.add(job)
        elif kind == "applying" and job in conditions:
            starts.setdefault(job, []).append(time)
        elif kind in ("accepted", "rejected"):
            if goal in in_retry and in_retry[goal][0]["retry_job"] == job:
                record, start = in_retry.pop(goal)
                record.update(retry_result=kind, retry_elapsed_s=round((time - start).total_seconds(), 3))
            if len(starts.get(job, [])) != 1 or job in invalidated:
                continue
            elapsed = (time - starts[job][0]).total_seconds()
            outcomes[job] = (kind, elapsed)
            if kind == "rejected":
                message = data.get("detail", "")
                downstream = bool(
                    re.search(r"完整核验通过 ([1-9][0-9]*)/\1 项", message) and "downstream" in message
                )
                next_retry[goal] = dict(
                    job=job,
                    goal=goal,
                    event=i,
                    downstream=downstream,
                    assumption_error="Tactic `assumption` failed" in message,
                    elapsed_s=round(elapsed, 3),
                )
                failures.append(next_retry[goal])
    seconds = [t for _, t in outcomes.values()]
    return (
        conditions,
        outcomes,
        dict(
            conditional_jobs=len(conditions),
            invalidated=len(invalidated),
            promotions=len(seconds),
            accepted=len(seconds) - len(failures),
            rejected=len(failures),
            failures=failures,
            aggregate_s=round(sum(seconds), 3),
            median_s=round(median(seconds), 3) if seconds else None,
        ),
    )


def replay(events, limit=CHECKPOINT_LIMIT, *, adaptive=False):
    if limit < 1:
        raise ValueError("limit must be positive")
    conditions, outcomes, baseline = observed(events)
    waiting, owners, parents, workspaces = {}, {}, {}, {}
    done, boundaries, replayed = set(), set(), set()
    limits = {}
    sizes, reasons = Counter(), Counter()
    fallback = 0

    def schedule(*, flush=False):
        nonlocal fallback
        while waiting:
            # Journal.conditions() orders by assigned job ID, not by the
            # order in which concurrent initial checks happened to finish.
            remaining = {g: [p for p in waiting[g] if p not in done] for g in sorted(waiting, key=owners.get)}
            _, batch, reason = checkpoint_batch(
                remaining,
                parents,
                workspaces,
                boundaries=boundaries,
                limit=limits if adaptive else limit,
                flush=flush,
            )
            if not batch:
                return
            sizes[len(batch)] += 1
            reasons[reason] += 1
            workspace = workspaces[batch[0]]
            failed = any(outcomes[owners[g]][0] == "rejected" for g in batch)
            if adaptive:
                limits[workspace] = next_limit(limits[workspace], len(batch), failed=failed, ceiling=limit)
            if len(batch) > 1 and failed:
                # Charge both the failed attempt and the independent first item.
                fallback += 1
                sizes[1] += 1
                batch = batch[:1]
                if adaptive:
                    limits[workspace] = next_limit(
                        limits[workspace],
                        1,
                        isolated=True,
                        ceiling=limit,
                        failed=outcomes[owners[batch[0]]][0] == "rejected",
                    )
            for g in batch:
                job = owners.pop(g)
                del waiting[g]
                if job in replayed:
                    raise ValueError(f"duplicate promotion for job {job}")
                replayed.add(job)
                if outcomes[job][0] == "accepted":
                    done.add(g)

    for i, _, kind, data in events:
        if kind == "model_request":
            continue
        goal, job = data["goal"], data.get("job")
        if kind == "manager_state":
            ps = data["parents"]
            boundary = data["level"] <= 1 or data["version"] > 1
            if parents.get(goal) == ps and (goal in boundaries) == boundary:
                continue
            parents[goal] = ps
            (boundaries.add if boundary else boundaries.discard)(goal)
        elif kind == "assigned":
            if goal in owners:
                # A historical retry needs its previous verdict first.
                schedule(flush=True)
            workspaces[goal] = data["workspace"]
            limits.setdefault(data["workspace"], limit)
            continue
        elif kind == "conditional":
            owners[goal] = job
            # A pending parent still counts as a consumer. Do not infer a
            # successful verdict for it from the absence of a rejection.
            waiting[goal] = list(data["premises"])
            if job not in outcomes or conditions[job] != i:
                waiting[goal].append(None)
        elif kind == "accepted" and job not in outcomes:
            done.add(goal)
            if owners.get(goal) == job:
                owners.pop(goal)
                waiting.pop(goal)
        elif kind in ("released", "superseded", "invalidated", "rejected", "awaiting_review"):
            if job in outcomes or owners.get(goal) != job:
                continue
            del owners[goal], waiting[goal]
        else:
            continue
        schedule()
    schedule(flush=True)
    return dict(
        observed=baseline,
        simulated=dict(
            limit=limit,
            adaptive=adaptive,
            covered=len(replayed),
            uncovered_jobs=sorted(outcomes.keys() - replayed),
            attempts=sum(sizes.values()),
            candidates=sum(n * count for n, count in sizes.items()),
            fallback_retries=fallback,
            sizes=dict(sorted(sizes.items())),
            triggers=dict(reasons),
        ),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="run directory containing runtime.sqlite3")
    parser.add_argument("--through", type=int, help="inclusive journal event ID")
    parser.add_argument("--limit", type=int, default=CHECKPOINT_LIMIT, help="checkpoint batch limit")
    parser.add_argument(
        "--adaptive", action="store_true", help="adapt the limit after simulated proof failures"
    )
    args = parser.parse_args()
    stop, events = read_events(args.run, args.through)
    result = replay(events, args.limit, adaptive=args.adaptive)
    print(json.dumps(dict(through=stop, **result), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
