"""orbit_word, shared."""
from __future__ import annotations


def orbit_word(x: int, d: int) -> tuple[str, list[int]]:
    w, xs, y = "", [], x
    while True:
        xs.append(y)
        if y % 2:
            w += "1"
            y = (3 * y + d) // 2
        else:
            w += "0"
            y //= 2
        if y == x:
            return w, xs
