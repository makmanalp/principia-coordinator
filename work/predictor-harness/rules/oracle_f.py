"""g = f itself (reads the label table, so the harness marks the run ORACLE)."""

from __future__ import annotations

from typing import Any

NAME = "oracle_f"


def table(ctx: Any) -> bytes:
    return ctx.oracle()
