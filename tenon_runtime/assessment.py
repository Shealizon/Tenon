"""Doctor's local post-run analysis. Only numeric summaries and event references leave here."""

from collections import Counter, defaultdict
import os
import subprocess
import threading

from .monitor_data import _json
from .monitor_library import _bytes
from .monitor_report import _number
from .proof import write
from .state import RunError, encode


def cpu_seconds(value):
    """BSD mm:ss.ss and procps [[dd-]hh:]mm:ss."""
    days, _, clock = value.rpartition("-")
    seconds = 0
    for part in clock.split(":"):
        seconds = 60 * seconds + float(part)
    return int(days or 0) * 86400 + seconds


def subtree(snapshot, root):
    children = defaultdict(list)
    processes = {}
    for line in snapshot.splitlines():
        fields = line.split()
        if len(fields) != 4:
            continue
        pid, parent, rss, cpu = fields
        children[int(parent)].append(int(pid))
        processes[int(pid)] = (int(rss), cpu_seconds(cpu))
    selected = {}
    queue = [root]
    while queue:
        pid = queue.pop()
        if pid in processes and pid not in selected:
            selected[pid] = processes[pid]
            queue.extend(children[pid])
    return selected


def _process_tree(root, timeout):
    if os.name == "nt":
        from tenon._win32 import process_tree

        return process_tree(root)
    command = ["ps", "-axo", "pid=,ppid=,rss=,time="]
    with subprocess.Popen(
        command,
        stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL,
        text=True,
        env=dict(os.environ, LC_ALL="C"),
    ) as ps:
        try:
            table, _ = ps.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            ps.kill()
            raise
        if ps.returncode:
            raise subprocess.CalledProcessError(ps.returncode, command)
    tree = subtree(table, root)
    tree.pop(ps.pid, None)  # The in-process sampler is itself a descendant.
    return tree


def process_sample(root, cpu, *, timeout=1):
    """Count each process's cumulative CPU only once. Never read its command line."""
    tree = _process_tree(root, timeout)
    if not tree:
        return None
    for pid, (_, used) in tree.items():
        cpu[pid] = max(cpu.get(pid, 0), used)
    return dict(
        processes=len(tree), rss_kib=sum(v[0] for v in tree.values()), cpu_s=round(sum(cpu.values()), 3)
    )


_SAMPLES = "assessment-resources.json"
_INTERVAL = 3


def _profile(db, filename):
    try:
        profile = _json(_bytes(db.path / filename))
    except (OSError, RunError):
        return {}
    run, data = profile.get("run"), profile.get("resources")
    if not isinstance(run, dict) or run.get("id") != db.id or not isinstance(data, dict):
        return {}
    fields = ("peak_rss_kib", "observed_cpu_s", "sample_count", "sample_failures", "interval_s")
    return {key: data[key] for key in fields if _number(data.get(key)) is not None}


def _collect(db, stopped):
    # The supervisor holds the run lock throughout. Each resume starts a fresh PID.
    totals = _profile(db, _SAMPLES)
    totals["interval_s"] = _INTERVAL
    totals.setdefault("sample_count", 0)
    totals.setdefault("sample_failures", 0)
    previous = totals.get("observed_cpu_s", 0)
    cpu = {}
    while True:
        try:
            sample = process_sample(os.getpid(), cpu)
        except (OSError, ValueError, subprocess.SubprocessError):
            sample = None
        if sample:
            totals["sample_count"] += 1
            totals["peak_rss_kib"] = max(totals.get("peak_rss_kib", 0), sample["rss_kib"])
            totals["observed_cpu_s"] = round(previous + sample["cpu_s"], 3)
        else:
            totals["sample_failures"] += 1
        # Checkpoint a small summary every 30 seconds and on clean shutdown.
        done = stopped.wait(_INTERVAL)
        if done or (totals["sample_count"] + totals["sample_failures"]) % 10 == 0:
            write(db.path / _SAMPLES, encode(dict(run=dict(id=db.id), resources=totals)))
        if done:
            return


def start_sampling(db):
    """Best effort only. Never let a profiler error alter the proof lifecycle."""
    stopped = threading.Event()

    def collect():
        try:
            _collect(db, stopped)
        except Exception:
            pass

    worker = threading.Thread(target=collect, name="tenon-sampler", daemon=True)
    try:
        worker.start()
    except (OSError, RuntimeError):
        return lambda: None

    def stop():
        stopped.set()
        worker.join(timeout=1.5)

    return stop


def _resources(db):
    # A separately recorded foreground profile may overlap, so never add both.
    data = _profile(db, "profile.json")
    source = "profile"
    if not ({"peak_rss_kib", "observed_cpu_s"} & data.keys()):
        source, data = "supervisor", _profile(db, _SAMPLES)
    rss = data.get("peak_rss_kib")
    note = "进程树采样可能漏计短进程与瞬时峰值，RSS 合计可能重复计算共享内存。"
    if data.get("interval_s"):
        note = f"采样间隔 {data['interval_s']:g} 秒。" + note
    if data.get("sample_failures"):
        note += f"采样失败 {data['sample_failures']} 次。"
    return dict(
        peak_rss_bytes=_number(rss * 1024) if rss is not None else None,
        cpu_s=data.get("observed_cpu_s"),
        samples=data.get("sample_count"),
        sample_interval_s=data.get("interval_s"),
        sample_failures=data.get("sample_failures", 0),
        resource_source=source if data else None,
        resource_note=note if data else None,
    )


def _examples(samples):
    return "、".join(f"#{sample[0]}" for sample in samples[:5])


_CHECKS = ("lean.goals", "lean.check", "proof.edit", "batch_checked")
_QUERIES = ("lean.types", "lean.definition")
_RELEASES = {
    "lookup_switch": "切换到查询",
    "document_switch": "切换文档",
    "capacity": "名额复用",
    "verification": "核验占用",
    "pressure": "内存保护",
    "limit": "并发缩减",
    "closed": "会话关闭",
    "unknown": "未记录",
}


def release_summary(counts):
    return "、".join(f"{label} {counts[k]} 次" for k, label in _RELEASES.items() if counts.get(k))


def analyze(db, review):
    """Use the current delivery for results, never the count of historic acceptance events."""
    perf, delivery = review["performance"], review["delivery"]
    usage = perf.get("usage") or {}
    counts = delivery["counts"]
    metrics = {
        k: review[k]
        for k in (
            "state",
            "mode",
            "strategy",
            "calls",
            "automatic_calls",
            "unknown_calls",
            "failed_calls",
            "interrupted_calls",
            "max_agents",
            "peak_agents",
        )
    }
    metrics.update(
        accepted=delivery["accepted"],
        validation=delivery["validation"],
        targets=len(delivery["items"]),
        model_s=review["model_ms"] / 1000,
        job_counts=dict(review["counts"]),
        checkpoint_goals=review["checkpoints"]["goals"],
        background_builds=len(review["background_builds"]),
        background_hits=sum(b.get("cache") == "hit" for b in review["background_builds"]),
        background_s=sum(b["duration_ms"] for b in review["background_builds"]) / 1000,
        partial=usage.get("partial", True),
        tokens=usage.get("tokens", review["budget"].get("tokens")),
        **_resources(db),
    )
    if review["budget"].get("has_api"):
        metrics.update(
            api_cents=review["budget"].get("api_cents"), api_incomplete=review["budget"].get("api_incomplete")
        )
    metrics.update({k: counts.get(k, 0) for k in ("proved", "refuted", "pending", "blocked")})
    metrics.update({k: perf.get(k) for k in ("elapsed_s", "setup_s", "active_s", "occupancy_pct", "threads")})
    metrics.update(
        {
            k: usage.get(k)
            for k in ("uncached_input", "cached_input", "output", "cache_hit_pct", "standard_credits")
        }
    )

    totals, queues, releases = Counter(), defaultdict(list), defaultdict(list)
    checks, waits, reasons = defaultdict(Counter), defaultdict(list), defaultdict(Counter)
    with db.connect() as conn:
        conn.execute("BEGIN")
        metrics["events"] = conn.execute("SELECT count(*) FROM events").fetchone()[0]
        # As in monitor_report, integrated and checkpoint_verified mirror tool receipts.
        for row in conn.execute("""SELECT id,kind,data FROM events
                                   WHERE kind IN ('tool_call','batch_checked') ORDER BY id"""):
            data = _json(row["data"])
            tool = data.get("tool") if row["kind"] == "tool_call" else "batch_checked"
            if tool in ("verify.run", "proof.submit"):
                duration = _number(data.get("duration_ms"))
                if duration is not None:
                    totals["verify"] += duration
                for key in ("lean_hold", "lean_queue"):
                    value = _number(data.get(key + "_ms"))
                    if value is not None:
                        totals["verify_" + key] += value
                continue
            for key in ("lean_hold", "lean_wait", "lean_queue"):
                duration = _number(data.get(key + "_ms"))
                if duration is not None:
                    totals[key] += duration
            hold = _number(data.get("lean_hold_ms"))
            queued = _number(data.get("lean_queue_ms"))
            if tool not in _CHECKS + _QUERIES or tool == "lean.definition" and data.get("view") == "source":
                continue
            cause = None
            if type(data.get("reused")) is bool:
                checks[tool][data["reused"]] += 1
                if not data["reused"] and data.get("cold_reason") == "released":
                    cause = data.get("release_reason")
                    if not isinstance(cause, str) or cause not in _RELEASES:
                        cause = "unknown"
                    reasons[tool][cause] += 1
            if queued is not None:
                waits[tool].append(queued)
            if hold is None:
                continue
            if queued is not None and queued >= max(1000, hold):
                queues[(tool,)].append((row["id"], queued, None))
            if cause and hold >= 2000 and data.get("actor") and data.get("workspace"):
                releases[(tool, data["actor"], data["workspace"])].append((row["id"], hold, cause))
    # Keep historical proof-check counts comparable. Lookups have their own rows.
    metrics.update(
        lean_checks=sum(sum(checks[t].values()) for t in _CHECKS),
        lean_reused=sum(checks[t][True] for t in _CHECKS),
        lean_by_tool={},
    )
    for tool in _CHECKS + _QUERIES:
        times = sorted(waits[tool])
        if checks[tool] or times:
            metrics["lean_by_tool"][tool] = dict(
                checks=sum(checks[tool].values()),
                reused=checks[tool][True],
                queue_s=sum(times) / 1000 if times else None,
                queue_p95_s=times[(95 * len(times) - 1) // 100] / 1000 if times else None,
                long_queues=len(queues[(tool,)]),
                release_reasons=dict(reasons[tool]),
            )
    for name, key in (
        ("verify", "verify"),
        ("verify_lean", "verify_lean_hold"),
        ("verify_queue", "verify_lean_queue"),
        ("lean", "lean_hold"),
        ("lean_wait", "lean_wait"),
        ("lean_queue", "lean_queue"),
    ):
        metrics[name + "_s"] = totals[key] / 1000 if key in totals else None

    findings = []
    # Require repeated, substantial observations. Neither a small input nor a first turn is a miss.
    misses = [
        (item["event"], item["uncached_input"])
        for item in perf["zero_cache_repeats"]
        if item["uncached_input"] >= 8192
    ]
    metrics["zero_cache_repeats"] = len(perf["zero_cache_repeats"])
    groups = metrics["large_continuations"] = perf.get("large_continuations", {})
    if len(misses) >= 3 and not metrics["partial"]:
        tokens = sum(t for _, t in misses)
        breakdown = "、".join(
            f"{name} {groups[k]['zero']}/{groups[k]['calls']}"
            for k, name in (("continuous", "连续会话"), ("resumed", "会话重连"), ("restart", "重启后续接"))
            if k in groups
        )
        intervals = "、".join(
            f"{label} {sum(g.get(key + '_zero', 0) for g in groups.values())}/{total}"
            for key, label in (("short", "间隔不足 30 分钟"), ("long", "间隔至少 30 分钟"))
            if (total := sum(g.get(key, 0) for g in groups.values()))
        )
        if intervals:
            breakdown += "。" + intervals
        findings.append(
            dict(
                category="cost",
                priority="P3" if tokens >= 100000 else "P4",
                goal="",
                title="续接会话多次未命中输入缓存",
                fingerprint="continued-zero-cache",
                detail=f"{len(misses)} 次续接请求各输入至少 8,192 Token，缓存均为零，合计 {tokens:,} 输入 Token。",
                evidence=f"请求事件 {_examples(misses)}。零命中次数 / 同类续接总数为 {breakdown}。",
                suggestion="固定题面、模型和工具清单复测，检查前缀变化与会话续接间隔，对比未缓存输入量。",
            )
        )

    # One stable fingerprint per pattern. Never pool unrelated one-off misses
    # to cross the threshold, or put agent/workspace names in the report.
    for groups, code, title, field, label, hint in (
        (
            queues,
            "lean-queue",
            "Lean 检查反复排队",
            "lean_queue_ms",
            "排队",
            "同一工具每次排队至少 1 秒且不短于占用时间。保持模型并发不变，对比不同 Lean 并发数下的排队和总耗时。",
        ),
        (
            releases,
            "lean-release",
            "Lean 会话释放后反复冷启动",
            "lean_hold_ms",
            "占用",
            "同一执行者和工作区反复出现 cold_reason=released，每次占用至少 2 秒。复测保留热会话前后的耗时与峰值内存。",
        ),
    ):
        by_tool = defaultdict(list)
        for key, group in groups.items():
            if len(group) >= 3 and sum(row[1] for row in group) >= 10000:
                by_tool[key[0]].extend(group)
        if by_tool:
            samples = [row for group in by_tool.values() for row in group]
            total = sum(row[1] for row in samples)
            split = "、".join(
                f"{t} {len(rows)} 次（{sum(r[1] for r in rows) / 1000:.2f} 秒）"
                for t, rows in by_tool.items()
            )
            causes = release_summary(Counter(row[2] for row in samples)) if groups is releases else ""
            examples = [rows[0] for rows in by_tool.values()]
            examples.extend(row for row in samples[:5] if row not in examples)
            detail = f"{split}，累计{label} {total / 1000:.2f} 秒，包含并行时间。"
            findings.append(
                dict(
                    category="performance",
                    priority="P3" if total >= 60000 else "P4",
                    goal="",
                    title=title,
                    fingerprint=code,
                    detail=detail + (f"释放原因 {causes}。" if causes else ""),
                    evidence=f"事件 {_examples(examples)}。核对 {field} 与对应检查记录。",
                    suggestion=hint,
                )
            )
    return dict(metrics=metrics, findings=findings)
