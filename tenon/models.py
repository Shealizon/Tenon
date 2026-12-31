"""Tenon's four records."""

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import List, Optional, Dict
from uuid import uuid4


def now():
    return datetime.now(timezone.utc).isoformat()


def uid():
    return uuid4().hex


@dataclass
class Workspace:
    id: str
    title: str
    lean_project_root: str
    root_node_id: str
    created_at: str = field(default_factory=now)
    source: Optional[str] = None


@dataclass
class Node:
    id: str
    kind: str
    title: str
    parent_id: Optional[str]
    depends_on: List[str]
    literal_statement: str
    lean_file: Optional[str] = None
    lean_decl_name: Optional[str] = None
    header_hash: Optional[str] = None
    status: str = "draft"
    notes: str = ""
    source: Optional[str] = None


@dataclass(frozen=True)
class VerificationRecord:
    node_id: str
    verifier: str
    git_commit: Optional[str]
    content_hash: str
    passed: bool
    has_sorry: Optional[bool]
    axioms: List[str]
    output: str
    id: str = field(default_factory=uid)
    created_at: str = field(default_factory=now)
    statement_hash: Optional[str] = None
    # Registered local declarations actually used by Lean, distinct from planned edges.
    direct_refs: Optional[List[str]] = None
    # Actual imported declaration names and header hashes when checking a plan.
    external_refs: Optional[Dict[str, str]] = None
    run_id: Optional[str] = None
    call_id: Optional[str] = None
    # Display-only sample of Mathlib theorem constants in the live proof term.
    mathlib_refs: Optional[List[str]] = None


@dataclass(frozen=True)
class OperationLog:
    actor: str
    node_id: Optional[str]
    action_kind: str
    channel: str
    intent: str
    diff_summary: str
    outcome: str
    duration_ms: Optional[int]
    friction: Optional[str]
    snapshots: Dict[str, str] = field(default_factory=dict)
    id: str = field(default_factory=uid)
    timestamp: str = field(default_factory=now)
    argv: Optional[List[str]] = None
    exit_code: Optional[int] = None
    stdin_hash: Optional[str] = None
    # The first successful check is always isolated. A grouped replay records
    # its own exact stdin separately, keeping individual inputs replayable.
    caller_key: Optional[str] = None
    caller_batch: Optional[str] = None
    caller_output: Optional[dict] = None
    phase_ms: Optional[Dict[str, int]] = None
    # A runtime caller can delegate a check to a different executor (actor).
    run_id: Optional[str] = None
    call_id: Optional[str] = None
    requested_by: Optional[str] = None
    actor_type: Optional[str] = None
    role: Optional[str] = None
    task: Optional[str] = None
    tool: Optional[str] = None
    caller_channel: Optional[str] = None
    caller_fallback: Optional[dict] = None
    caller_plan: Optional[dict] = None
