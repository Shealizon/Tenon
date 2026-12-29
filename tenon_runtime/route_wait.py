"""A busy route stays a proposal until its Manager can publish it normally."""

import json

from .proof import ProofError, RouteBusy
from .scope import management_log, manager_context
from .state import RunError


class RouteWait(dict):
    """One journaled proposal per Manager. No extra worker, lock or model turn."""

    def __init__(self, supervisor):
        super().__init__()
        self.s = supervisor
        if supervisor.layered:
            for row in supervisor.db.rows("""SELECT kind,data FROM events
                    WHERE kind IN ('route_wait','route_discarded','route_resumed') ORDER BY id"""):
                entry = json.loads(row["data"])
                if row["kind"] == "route_wait":
                    self[entry["goal"]] = entry
                else:
                    self.pop(entry["goal"], None)

    def _base(self, item, action, issues):
        # A handoff can change the proof status of children. Require the same
        # route and the same frozen interfaces, then revalidate actual use.
        goal = action["goal"]
        refs = set(action["reuse"]) | {goal}
        for child in action["children"]:
            refs.update(child.get("uses", ()))
        return self.s._signature([item, issues, [(k, self.s.project.targets.get(k)) for k in sorted(refs)]])

    def defer(self, session, action, exc):
        goal = action["goal"]
        if not self.s.layered or session.actor.name != "manager:" + goal or action["kind"] != "route":
            raise exc
        issues = [i for i in management_log(self.s.db)[1] if i["goal"] == goal]
        # A retry may also encounter a newly assigned descendant. Keep the
        # previously observed idle jobs in the same atomic handoff.
        waiting = sorted(set(exc.goals).union(self.get(goal, {}).get("waiting_for", ())))
        entry = dict(
            goal=goal,
            proposal=action,
            base=self._base(exc.item, action, issues),
            waiting_for=waiting,
            detail="等待旧路线交接 " + "、".join(waiting),
        )
        self.s.db.event("route_wait", session.actor.name, **entry)
        self[goal] = entry

    def _idle(self, jobs):
        # Only the scheduler thread can start a worker. A resumed assignment
        # with a previous attempt, a delivery or a manual owner must finish.
        for job in jobs:
            if (
                job["state"] != "assigned"
                or job["agent"] != "prover:" + job["goal"]
                or job.get("result")
                or self.s.db.rows(
                    """SELECT 1 FROM events WHERE kind='task_preparing' AND agent=?
                            AND json_extract(data,'$.job')=? LIMIT 1""",
                    (job["agent"], job["id"]),
                )
            ):
                return False
        return True

    def retry(self, running):
        """Try at most one proposal, then let the scheduler refresh the frontier."""
        s = self.s

        def active(goal, item):
            return goal in running or any(k in running for k in item["waiting_for"])

        if all(active(goal, item) for goal, item in tuple(self.items())):
            return False
        with s.queue.commit():
            s.control.checkpoint(boundary=True)
            if s.db.has_messages(s.control):
                return False
            pending = s.db.pending()
            for goal, entry in list(self.items()):
                if active(goal, entry) or any(j["goal"] == goal for j in pending):
                    continue
                jobs = [j for j in pending if j["goal"] in entry["waiting_for"]]
                if not self._idle(jobs):
                    continue
                self._replay(goal, entry, jobs)
                return True
        return False

    def _replay(self, goal, entry, idle):
        s, action = self.s, entry["proposal"]
        plan = s.project.load_plan()
        manager = manager_context(s.db, s.project, goal, plan=plan, reusable=True)
        if (
            not manager
            or goal in s._pruned(plan)
            or plan.states[goal] == "done"
            or action.get("kind") != "route"
            or action.get("goal") != goal
            or self._base(plan.items[goal], action, manager["issues"]) != entry["base"]
        ):
            self._discard(goal, "任务范围、路线、接口或反馈已更新")
            return
        context = dict(manager=manager, target=s.project.targets.get(goal))
        with s._session("manager:" + goal) as session:
            session._queue = s.queue
            session._route_idle = {j["id"] for j in idle}
            try:
                feedback = s._act(action, "", {goal: context}, session)
                if feedback is not None:
                    raise RunError(feedback.get("message", "需要重新检查复用接口"))
            except RouteBusy as exc:
                # A different descendant was assigned since the last attempt.
                self.defer(session, action, exc)
                return
            except (ProofError, RunError, KeyError, TypeError, ValueError) as exc:
                # The route can succeed and its optional immediate dispatch
                # still collide. A fresh frontier can dispatch it independently.
                if not session._route_committed:
                    self._discard(goal, str(exc), revise=True)
                    return
            self.pop(goal)
            for issue in manager["issues"]:
                s.db.event("issue_handled", session.actor.name, **issue, action="route")
            s.db.event("route_resumed", "system:scheduler", goal=goal, detail="交接完成，已切换路线")

    def _discard(self, goal, reason, *, revise=False):
        self.s.db.event("route_discarded", "system:scheduler", goal=goal, detail=reason[:500])
        self.pop(goal)
        if revise:
            self.s.db.event(
                "issue_opened",
                "system:scheduler",
                goal=goal,
                source=goal,
                detail="换线未提交，请重新规划。" + reason[:500],
                reopened=True,
            )
