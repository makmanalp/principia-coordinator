"""C13b scan: which cycles of 3x+d (d odd, 3 not dividing d, |d| < 200) are the least member of their own class?
Stdlib; exact integers. Starts <= 2^17 prime to d. Usage: python3 -I c13_scan.py"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from joint import build, mk, word  # noqa: E402


def has00(w: tuple[int, ...]) -> bool:
    s = "".join(map(str, w))
    return "00" in s + s[:1]


def main() -> None:
    rows = []
    for d in [
        x for x in range(-199, 200, 2) if x % 3 and x != 1 and x != -1 or x == -1
    ]:
        if d == 1:
            continue
        w = build(mk(3, d), 2**17, 2**60)
        for m, c in w.cycles.items():
            if m == w.main:
                continue
            M = min(n for n, t in w.label.items() if t == m)
            rows.append(
                {
                    "d": d,
                    "m": m,
                    "M": M,
                    "own_min": M == m,
                    "A": len(c),
                    "k": sum(word(c)),
                    "has00": has00(word(c)),
                    "m/|d|": round(m / abs(d), 2),
                }
            )
    own = [r for r in rows if r["own_min"]]
    summ = {
        "cycles": len(rows),
        "own_class_min": len(own),
        "own and no 00": sum(1 for r in own if not r["has00"]),
        "not own and no 00": sum(
            1 for r in rows if not r["own_min"] and not r["has00"]
        ),
        "own: max m/|d|": max((r["m/|d|"] for r in own), default=None),
        "not own: min m/|d|": min(
            (r["m/|d|"] for r in rows if not r["own_min"]), default=None
        ),
        "own, d>0 / d<0": (
            sum(1 for r in own if r["d"] > 0),
            sum(1 for r in own if r["d"] < 0),
        ),
        "all, d>0 / d<0": (
            sum(1 for r in rows if r["d"] > 0),
            sum(1 for r in rows if r["d"] < 0),
        ),
        "own list (first 30)": [
            (r["d"], r["m"], r["A"], r["k"], r["has00"]) for r in own
        ][:30],
    }
    Path(__file__).with_name("c13_scan.json").write_text(
        json.dumps({"summary": summ, "rows": rows}, indent=0)
    )
    print(json.dumps(summ))


if __name__ == "__main__":
    main()
