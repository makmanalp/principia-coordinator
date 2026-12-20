"""The core relevance rule of the snowball (one place; snow.py and principia/fringe.py read it).

A work is core (a Collatz-looking paper) when its title or abstract matches RX, case-insensitive."""

import re

RX = re.compile(
    r"collatz|3\s*[xn]\s*\+\s*1\b|3\s*[xn]\s*[±\\pm]+\s*1|syracuse (?:conjecture|problem|map|function|sequence|random)"
    r"|hailstone|\bterras\b|wirsching|3x\s*\+\s*k|qx\s*\+\s*r|ulam problem|kakutani",
    re.I,
)


def rel(w: dict) -> bool:
    """True when the short OpenAlex record w (title, abstract) passes the core filter."""
    return bool(RX.search((w.get("title") or "") + " " + (w.get("abstract") or "")))
