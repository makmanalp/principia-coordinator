"""Exact census, per (h, r), of the all-prefix-critical gap sequences on which SOME admissible
(a, b) satisfies Spans(h, r, a, b) at every testable i (i + r + h <= n - 1).

Paper reduction used (stated in the note, re-derived here, not taken from the Lean proof):
  on a critical sequence date_r <= r*log2(3), so the second alternative of Spans at i = 0 would need
  2^b <= 3^r: not admissible.  Hence a = A_0 := date(r+h) - date(r) is forced, and b is forced as
  B_i := date(i+r) - date(i) at the first i with A_i != a.  So each (h, r) has ONE candidate (a, b)
  per sequence and the union over all admissible (a, b) is a single transfer system with state
  (a, b or None, date, last r+h gaps).

Run:  python3 -I family_hr.py HMAX NMAX [STATECAP]
"""
from __future__ import annotations

import json
import math
import sys
from pathlib import Path

State = tuple[int, int, int, tuple[int, ...]]  # (a or -1, b or -1, date, window)


def amin(q: int, h: int) -> int:
    a = 0
    while 2**a <= q**h:
        a += 1
    return a


def census(h: int, r: int, nmax: int, cap: list[int], statecap: int) -> dict[str, object]:
    w = r + h
    a0, b0 = amin(3, h), amin(3, r)
    states: dict[State, int] = {(-1, -1, 0, ()): 1}
    counts = [1]
    status = "alive"
    for k in range(nmax):
        new: dict[State, int] = {}
        lim = cap[k + 1]
        for (a, b, date, win), c in states.items():
            if len(win) == w:
                sa = sum(win[r:])
                sb = sum(win[:r])
                if a < 0:  # i = 0: a is forced
                    if sa < a0:
                        continue
                    a = sa
                elif sa != a:
                    if b < 0:
                        if sb < b0:
                            continue
                        b = sb
                    elif sb != b:
                        continue
                gmin = max(1, win[r] - win[0] + 1)
                base = win[1:]
            else:
                gmin = 1
                base = win
            for g in range(gmin, lim - date + 1):
                key = (a, b, date + g, base + (g,))
                new[key] = new.get(key, 0) + c
        states = new
        counts.append(sum(states.values()))
        if not states:
            status = "dead"
            break
        if len(states) > statecap:
            status = "statecap"
            break
    by_ab: dict[str, int] = {}
    for (a, b, _d, _w), c in states.items():
        by_ab[f"{a},{b}"] = by_ab.get(f"{a},{b}", 0) + c
    last = max(i for i, c in enumerate(counts) if c)
    return {"h": h, "r": r, "status": status, "max_len": last, "counts": [str(c) for c in counts],
            "alive_ab": by_ab}


def main() -> None:
    hmax = int(sys.argv[1])
    nmax = int(sys.argv[2])
    statecap = int(sys.argv[3]) if len(sys.argv) > 3 else 300000
    cap = [(3**j).bit_length() - 1 for j in range(nmax + 2)]
    rows = []
    for h in range(1, hmax + 1):
        for r in range(1, hmax + 1):
            row = census(h, r, nmax, cap, statecap)
            rows.append(row)
            n = row["max_len"]
            c = int(row["counts"][n])  # type: ignore[index]
            rate = math.log2(c) / n if c > 1 else 0.0
            ab = row["alive_ab"]
            top = sorted(ab.items(), key=lambda t: -t[1])[:4]  # type: ignore[union-attr]
            print(h, r, row["status"], "len", n, "count 2^%.1f" % math.log2(max(c, 1)),
                  "rate %.3f" % rate, "alive (a,b):", [(k, "2^%.1f" % math.log2(v)) for k, v in top], flush=True)
    out = Path(__file__).with_name("out")
    out.mkdir(exist_ok=True)
    out.joinpath(f"family_hr_h{hmax}_n{nmax}.json").write_text(json.dumps(rows))
    dead = [x for x in rows if x["status"] == "dead"]
    print("pairs:", len(rows), "dead:", len(dead), "longest dead:", max((x["max_len"] for x in dead), default=None))


if __name__ == "__main__":
    main()
