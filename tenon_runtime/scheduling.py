"""Shared scheduling decisions. No model, workspace or verification privileges here."""

from dataclasses import dataclass

from tenon.kernel_gate import heartbeat_limit

from .state import FINISHED, RunError, encode

MODES = ("economy", "fast")
DEFAULT_MODE = "economy"
DIRECT_TRIAL_TURNS = 12
GROUP_CLAIMS = 6


def effective_mode(value, state=None):
    """Use economy on legacy resumes, but keep the actual mode in archived runs."""
    return DEFAULT_MODE if state not in FINISHED and value in (None, "solve") else value


@dataclass(frozen=True)
class Policy:
    strategy: str
    slots: int
    mode: str = DEFAULT_MODE

    def __post_init__(self):
        if self.mode not in MODES:
            raise RunError("未知调度模式")

    @property
    def auto(self):
        return self.strategy == "auto"

    @property
    def serial(self):
        return self.strategy in ("solo", "direct")

    @property
    def window(self):
        return 1 if self.serial else 2 * self.slots

    @staticmethod
    def busy(lean):
        return bool(lean.get("pressure") or lean["waiting"])

    def admission(self, lean):
        """Keep at most one extra wave of tool sessions. Drain a Lean backlog
        by reducing *new* sessions, never by blocking continuations or commits."""
        if self.serial:
            return 1
        if lean.get("pressure"):
            return min(self.slots, lean["limit"] + 1)
        extra = min(self.slots, max(0, lean["limit"] - len(lean["waiting"])))
        return self.slots + extra

    @property
    def lookahead(self):
        # Speculating before the parent has established its interface risks
        # wasted child work if it hands back the entire route.
        return self.slots if self.auto and self.mode == "fast" else 0

    def rank(self, task, group=None, hint=None):
        if task.get("action") == "replan" or task.get("revising"):
            return 0
        base = task.get("level", 0) * 3
        shared = len(task.get("parents", ())) > 1 or task.get("kind") == "definition"
        rank = group[1] if group else base + (1 if shared else 2 if task.get("action") == "compose" else 3)
        # A hint can promote a peer within its level, never displace a
        # revision, skip prerequisites or defeat FIFO aging at admission.
        if hint and hint["priority"] == "critical":
            rank = min(rank, 1 if group else base + 1)
        return rank

    def grouping(self, default, size, splitting, *, cap=GROUP_CLAIMS):
        if not self.auto:
            return self.strategy, GROUP_CLAIMS
        if splitting:
            return "grouped", min(GROUP_CLAIMS, (size + 1) // 2)
        if self.mode == "fast" and self.slots > 1:
            # Bound the group size so an otherwise idle worker can take a branch.
            return "grouped", min(cap, (size + self.slots - 1) // self.slots)
        return default, GROUP_CLAIMS

    def review_limit(self, attempts):
        return 2 if self.mode == "economy" else max(2, attempts)

    def explore(self, hint, *, stalled=False):
        if not self.auto or self.slots < 2 or self.mode != "fast":
            return False
        return stalled or bool(
            hint and hint["alternatives"] and (hint["difficulty"] == "high" or hint["priority"] == "critical")
        )


def prover_effort(db, config, task):
    if config.get("prover_effort"):
        return config["prover_effort"]
    # A handoff keeps the rejected state for recovery. Only a real failed
    # candidate merits higher effort. Old rows without a result retain policy.
    count = db.execute(
        """SELECT count(*) FROM jobs WHERE goal=? AND state='rejected'
                       AND coalesce(json_extract(result,'$.outcome'),'failed')='failed'
                       AND trim(coalesce(json_extract(result,'$.proof'),'legacy')) != ''""",
        (task,),
    ).fetchone()[0]
    if effective_mode(config.get("mode")) == "economy":
        count = max(0, count - 1)
    return ("medium", "high", "xhigh", "max")[min(count, 3)]


def _stalled(steps, volume):
    return steps >= 12 or steps >= 6 and volume >= 96000


def unfinished_proof(message):
    # Both diagnostics can point at the theorem keyword, even with a valid signature.
    return message.lstrip().startswith(("unsolved goals", "declaration uses `sorry`"))


def review_errors(diagnostics, first_line):
    """Select errors for routing only. Preserve the original failed check.

    Lean can report a final heartbeat exception at the theorem keyword
    after emitting specific tactic failures. Do not classify those drafts
    as broken interfaces or wait for imports on that evidence.
    """
    errors = [d for d in diagnostics if d.get("severity") == "error"]
    body = [d for d in errors if d.get("line", 0) >= first_line]
    if not body:
        return errors
    specific = any(not d.get("message", "").lstrip().startswith("unsolved goals") for d in body)
    return [
        d
        for d in errors
        if d.get("line", 0) >= first_line
        or not (
            d.get("message", "").lstrip().startswith("unsolved goals")
            or specific
            and d.get("column") == 1
            and heartbeat_limit(d.get("message", ""))
        )
    ]


def diagnostic_excerpt(message):
    """Leave room for the goal after a long local context."""
    return message if len(message) <= 300 else message[:137] + " … " + message[-160:]


class SingleProgress:
    """Review repeated Lean errors, never charge lookups or unverified edits."""

    def __init__(self, attempts):
        self.limit = max(2, attempts)
        self.base = self.best = self.failure = None
        self.steps = self.volume = self.repeats = 0
        self.outcome = "handoff"
        self.tool_error = None

    def review(self, draft, check, request, action, *, note=None):
        if (
            not check
            or draft.get("stale")
            or not draft.get("revision")
            or not draft.get("base")
            or any(check.get(k) != draft[k] for k in ("task", "base", "revision"))
        ):
            return
        if check["ok"] or draft["base"] != self.base:
            self.base = draft["base"]
            self.best = self.failure = None
            self.steps = self.volume = self.repeats = 0
        errors = review_errors(check.get("diagnostics", ()), draft["first_proof_line"])
        # A model can request engineering help but cannot turn an invalid
        # Lean proof into a tool fault. Require matching observed evidence.
        tool_error = str(check.get("error") or "")[:300] if not check["ok"] and not errors else ""
        previous, self.tool_error = self.tool_error, (draft["base"], tool_error)
        if tool_error and self.tool_error == previous and note and note["obstacle"] == "engineering":
            self.outcome = "engineering"
            return f"重复试检故障，请先复查编译环境。已保留草稿第 {draft['revision']} 版。{tool_error}"
        if check["ok"] or not errors:
            return
        first = min(errors, key=lambda d: d["line"])
        line, detail = first["line"], diagnostic_excerpt(first["message"])
        # Lean locates an unfinished proof on the 'by' at the end of its
        # declaration. Its local context can be much longer than the excerpt.
        header = (
            line < draft["first_proof_line"]
            and not draft.get("parts")
            and not unfinished_proof(first["message"])
        )
        # Reaching a later error or removing errors at the same position is progress.
        score = (line, -len(errors))
        if self.best is None or score > self.best:
            self.best = score
            self.steps = self.volume = 0
        self.steps += 1
        self.volume += len(request[0]) + len(encode(action))
        failure = tuple((d["line"], d.get("column"), d["message"]) for d in errors)
        self.repeats = self.repeats + 1 if failure == self.failure else 1
        self.failure = failure
        if header and self.repeats >= 2:
            reason = "声明或条件前提在正文前重复报错，请复核接口"
        elif (
            self.repeats >= 2
            and note
            and note["obstacle"] == "math"
            and note["recommendation"] in ("split", "replan")
        ):
            reason = "重复诊断与 Prover 反馈一致，请复核拆分"
        elif self.repeats >= self.limit:
            reason = f"连续 {self.repeats} 次试编译出现相同错误，请复核证明路线"
        elif _stalled(self.steps, self.volume):
            reason = f"连续 {self.steps} 次试编译未改善首个报错位置或错误数量，请复核拆分"
        else:
            return
        self.outcome = "interface" if header else "stalled"
        return f"{reason}。已保留草稿第 {draft['revision']} 版。Lean 第 {line} 行 · {detail}"
