"""Confirm a destructive replacement, independently of any proof syntax."""

import json
import secrets

from .draft_history import digest
from .state import RunError, encode


class ReadBackRequired(RunError):
    """An unversioned retry must not grant authorship or run a new check."""


class ReplacementRequired(RunError):
    """Public metadata only. Never attach either draft to an error or an event."""

    def __init__(self, review, summary):
        self.review = review
        self.summary = summary
        super().__init__(
            "未保存。此操作将替换已有多文件稿或大幅缩短主文。若确需整份替换，请核对变更范围后，保留原参数并补上 review 内的三个字段。"
            + encode(dict(review=review, **summary))
        )


def large_reduction(before, after):
    """Use the same long-body boundary as the readback and recovery slots."""
    size = len(before.strip())
    return size >= 2000 and 4 * len(after.strip()) <= size


def require_intent(run_id, commission, task, target, actor, old, proof, parts, blocks, base, args):
    """Inside the writer transaction, after revision, scope and base checks.

    A receipt binds the exact before/after pair. It grants no rights and is
    useless after a successful write, even if the old text is later restored.
    """
    before = {p["decl"]: p["body"] for p in json.loads(old["parts"] or "[]")}
    after = {p["decl"]: p["body"] for p in parts}
    if not before.keys() <= after.keys() or any(
        body.strip() and not after[key].strip() for key, body in before.items()
    ):
        raise RunError("整稿编辑不能漏掉或清空已有辅助正文。请重新读取并按声明核对。")
    changed = sum(bool(body.strip()) and after[key] != body for key, body in before.items())
    main = bool(old["proof"].strip()) and proof != old["proof"]
    if not main and not changed:
        if "confirm" in args:
            raise RunError("本次没有待确认的整稿替换。")
        return
    identity = [
        run_id, commission, task, target["workspace"], target["decl"], target.get("modules", []),
        actor.name, actor.role, actor.kind, actor.job_id,
    ]
    stamp = digest(encode([identity, dict(old), base, proof, parts, blocks, args.get("check", False)]))
    review = dict(revision=old["revision"], base=base, confirm=stamp)
    if "confirm" not in args:
        raise ReplacementRequired(review, dict(
            main_changed=main, before_bytes=len(old["proof"].encode()), after_bytes=len(proof.encode()),
            helpers_changed=changed, helpers_before=len(before), helpers_after=len(after),
            check=args.get("check", False),
        ))
    if any(args.get(k) != v for k, v in review.items()):
        raise RunError("整稿确认与当前版本、输入或替换内容不符，未保存。请重新读取并核对。")


def offer(review, proposal):
    """Keep the writer's compare-and-set private to this turn of the loop."""
    return dict(review, confirm=secrets.token_hex(16)), dict(proposal, **review)


def without_offer(schema):
    """Recognize the one transient action, never permit other schema changes."""
    fields = schema.get("properties", {})
    proof = fields.get("proof", {})
    options = proof.get("anyOf", ())
    keep = [
        option for option in options
        if not (set(option.get("properties", {})) == {"kind", "revision", "base", "confirm"}
                and option["properties"]["kind"].get("enum") == ["proof.edit"])
    ]
    if len(keep) != len(options):
        return dict(schema, properties=dict(fields, proof=dict(proof, anyOf=keep)))


def confirm_once(pending, args):
    """An explicit second action on the next turn, never a replay on a retry."""
    if not pending:
        raise RunError("没有待确认的整稿变更，未保存。")
    review, proposal = pending
    if args != review or type(args.get("revision")) is not int:
        raise RunError("确认字段不匹配，未保存。")
    # Never send the one-turn handle to the writer as a credential.
    return dict(review, **proposal)
