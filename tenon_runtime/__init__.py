"""Standalone orchestration for Tenon's proof CLI."""

from .session import Session
from .state import RunError
from .proof import ProofError

__all__ = ["Workspace", "Session", "RunError", "ProofError"]


def __getattr__(name):
    if name == "Workspace":
        from .workspace import Workspace

        return Workspace
    raise AttributeError(name)
