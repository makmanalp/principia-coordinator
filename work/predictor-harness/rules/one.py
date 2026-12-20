"""g = 1: trivially accurate on 3x+1 below the verified range; earns no credit (anton's note)."""

from __future__ import annotations

from typing import Any

NAME = "one"


def g(x: int, ctx: Any) -> int:
    return 1
