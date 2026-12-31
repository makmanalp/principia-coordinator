"""One machine-readable status line from a `./p chores` step, instead of chores guessing from the step's prose.

A step run by chores gets PRINCIPIA_CHORES_STEP=<step> in its environment. A command that knows its outcome better
than its exit code says (a stale source, an upload that did not finish) prints, only then, one line

    CHORES-STATUS {"status": "partial", "detail": "stale source(s): erd"}

with status one of ok | partial | failed (and optional "counts"). Chores merges every such line of the step: the worst
status wins, details are joined. Its regexes over the output stay as a fallback for commands that print none, and chores
takes the worse of the two, so a status line can only make a step stricter. Shell scripts print the same line by hand
(tools/publish_index.sh). Standard library only.
"""

from __future__ import annotations

import json
import re
import sys
from typing import Any, TextIO

from principia import flags

MARK = "CHORES-STATUS "
RANK = {"ok": 0, "partial": 1, "failed": 2}
_LINE = re.compile(r"^CHORES-STATUS (\{.*\})\s*$", re.M)


def active() -> bool:
    """True when this process runs as a chores step (so the line is wanted)."""
    return bool(flags.get("PRINCIPIA_CHORES_STEP"))


def line(status: str, detail: str = "", **counts: Any) -> str:
    if status not in RANK:
        raise ValueError(
            f"chores status must be one of {', '.join(RANK)}, not {status!r}"
        )
    d: dict[str, Any] = {"status": status}
    if detail:
        d["detail"] = detail
    if counts:
        d["counts"] = counts
    return MARK + json.dumps(d, ensure_ascii=False)


def emit(
    status: str, detail: str = "", out: TextIO | None = None, **counts: Any
) -> None:
    """Print the status line when running under chores; a no-op otherwise."""
    if active():
        print(line(status, detail, **counts), file=out or sys.stderr, flush=True)


def worst(a: str, b: str) -> str:
    return a if RANK.get(a, 2) >= RANK.get(b, 2) else b


def parse(out: str) -> dict[str, Any] | None:
    """Merge every CHORES-STATUS line in `out` -> {status, detail, counts}, or None when there is none.
    A line that is not valid JSON or names an unknown status counts as "failed" (a broken contract is loud)."""
    found = _LINE.findall(out)
    if not found:
        return None
    status = "ok"
    details: list[str] = []
    counts: dict[str, Any] = {}
    for raw in found:
        try:
            loaded = json.loads(raw)
        except json.JSONDecodeError:
            loaded = None
        d: dict[str, Any] = loaded if isinstance(loaded, dict) else {}
        st = d.get("status")
        if st not in RANK:
            st, d = "failed", {"detail": f"unreadable status line: {raw[:120]}"}
        status = worst(status, st)
        if d.get("detail") and d["detail"] not in details:
            details.append(str(d["detail"]))
        got = d.get("counts")
        if isinstance(got, dict):
            counts.update({str(k): v for k, v in got.items()})
    return {"status": status, "detail": "; ".join(details), "counts": counts}
