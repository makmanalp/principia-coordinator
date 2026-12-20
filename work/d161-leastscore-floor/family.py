"""Exact census of the gap sequences that are all-prefix critical AND satisfy Spans(h, r, a, b).

A gap sequence e_0..e_(n-1) (n odd visits) is critical when date_k <= floor(k*log2(3)) for 1 <= k <= n
(the gap form of HLScopeScore.Least.critical: 2^i <= 3^(odd count) at every shortcut time i).
Spans is tested at every i with i + r + h <= n - 1 (the clause at i reads e_i .. e_(i+r+h)).

Breadth-first transfer with exact counts: state = (date, last r+h gaps).
Run:  python3 -I family.py HMAX NMAX BEXTRA [STATECAP]
"""
from __future__ import annotations

import json
import sys
from pathlib import Path


def amin(q: int, h: int) -> int:
    a = 0
    while 2**a <= q**h:
        a += 1
    return a


def census(h: int, r: int, a: int, b: int, nmax: int, cap: list[int], statecap: int) -> tuple[list[int], str]:
    """counts[n] = number of critical sequences of n gaps with Spans at all testable i."""
    w = r + h
    states: dict[tuple[int, tuple[int, ...]], int] = {(0, ()): 1}
    counts = [1]
    for k in range(nmax):  # place gap e_k
        new: dict[tuple[int, tuple[int, ...]], int] = {}
        lim = cap[k + 1]
        for (date, win), c in states.items():
            full = len(win) == w
            if full:
                ok_block = sum(win[r:]) == a or sum(win[:r]) == b
                if not ok_block:
                    continue
                gmin = max(1, win[r] - win[0] + 1)
                nwin_base = win[1:]
            else:
                gmin = 1
                nwin_base = win
            for g in range(gmin, lim - date + 1):
                key = (date + g, nwin_base + (g,))
                new[key] = new.get(key, 0) + c
        states = new
        counts.append(sum(states.values()))
        if not states:
            return counts, "dead"
        if len(states) > statecap:
            return counts, "statecap"
    return counts, "alive"


def main() -> None:
    hmax = int(sys.argv[1])
    nmax = int(sys.argv[2])
    bextra = int(sys.argv[3])
    statecap = int(sys.argv[4]) if len(sys.argv) > 4 else 300000
    cap = [(3**j).bit_length() - 1 for j in range(nmax + 2)]
    rows = []
    for h in range(1, hmax + 1):
        for r in range(1, hmax + 1):
            a0, b0 = amin(3, h), amin(3, r)
            # i = 0 forces block_h(r) = a with date_(r+h) <= cap[r+h] and date_r >= r
            for a in range(a0, cap[r + h] - r + 1):
                for b in range(b0, b0 + bextra + 1):
                    counts, status = census(h, r, a, b, nmax, cap, statecap)
                    last = max(i for i, c in enumerate(counts) if c)
                    rows.append({"h": h, "r": r, "a": a, "b": b, "status": status,
                                 "max_len": last, "peak": max(counts), "tail": counts[-6:]})
                    print(h, r, a, b, status, "max_len", last, "peak", max(counts), "tail", counts[-4:], flush=True)
    out = Path(__file__).with_name("out")
    out.mkdir(exist_ok=True)
    out.joinpath(f"family_h{hmax}_n{nmax}_b{bextra}.json").write_text(json.dumps(rows))
    dead = [x for x in rows if x["status"] == "dead"]
    print("rules:", len(rows), "dead:", len(dead), "longest dead:", max((x["max_len"] for x in dead), default=None))
    print("not dead:", [(x["h"], x["r"], x["a"], x["b"], x["status"]) for x in rows if x["status"] != "dead"])


if __name__ == "__main__":
    main()
