"""Remaining delayed-label disagreements split by the least members of the two components.

Extends work/d168-label-disagreement/ld.py (same windows, widths, references, Hankel
multiplicities; `widths` and `count_below` are imported from there). Setting of
n-0003eeabed (anton): components of [1, L] are the connected components of the graph
with one undirected edge y -- T(y) for every y <= L with T(y) <= L (in the planted world
the edge out of the plant is deleted); every y > L is its own singleton; a(y) is the
least member of the component of y. Labels are constant on components.

Each component of [1, L] is the basin of exactly one terminal: a cycle inside [1, L], the
plant, or an exit root r <= L with T(r) > L. We give every endpoint T^k x a terminal id:
-1 (reaches 1), -(least element of the cycle) for another cycle, -plant, r for an exit
root, and y itself for a singleton y > L. The least member of a component is the least
z >= 1 with that terminal id; we compute it for every z <= Bmax = k^3 (larger cutoffs
are not needed).

Remaining mass at cutoff B, for a label bit u: (XN)^{-1} sum over depths t and cells with
M_t(x) = 1 of [u(T^k x) != u(T^k x_t)] [a(T^k x) <= B] [a(T^k x_t) <= B].
Bits: stay = [walk exits above L]; cyc = [ends in a cycle other than the one through 1,
or at the plant]; not1 = [does not reach 1 inside [1, L]] (late.md: arrival at the plant
is an exit).

Run: uv run --with numpy python rm.py --kmin 12 --kmax 22 --world 3x+1 > out.jsonl
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "d168-label-disagreement"))
from ld import WORLDS, count_below, widths  # noqa: E402

BITS = ("stay", "cyc", "not1")


def small_table(
    size: int, cap: int, q: int, add: int, plant: int
) -> tuple[np.ndarray, np.ndarray]:
    """Oracle code (0 exit, 1 reaches 1, 2 other cycle or plant) and terminal id, v < size."""
    solved: dict[int, tuple[int, int]] = {1: (1, -1)}
    if plant:
        solved[plant] = (2, -plant)
    for v in range(1, size):
        if v in solved:
            continue
        path: list[int] = []
        pos: dict[int, int] = {}
        x = v
        while x <= cap and x not in solved and x not in pos:
            pos[x] = len(path)
            path.append(x)
            x = (q * x + add) // 2 if x & 1 else x // 2
        if x > cap:
            res = (0, path[-1])
        elif x in solved:
            res = solved[x]
        else:
            res = (2, -min(path[pos[x] :]))
        for y in path:
            solved[y] = res
    code = np.zeros(size, dtype=np.int8)
    tid = np.zeros(size, dtype=np.int64)
    for v in range(1, size):
        code[v], tid[v] = solved[v]
    return code, tid


def terminals(
    start: np.ndarray, cap: int, q: int, add: int, plant: int, size: int
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Code and terminal id of every entry of start; also the small tables."""
    tcode, ttid = small_table(size, cap, q, add, plant)
    code = np.full(start.shape, -1, dtype=np.int8)
    tid = np.zeros(start.shape, dtype=np.int64)
    cur = start.copy()
    prev = start.copy()
    act = np.arange(start.size)
    rounds = 0
    while act.size:
        c = cur[act]
        ex = c > cap
        code[act[ex]] = 0
        tid[act[ex]] = prev[act[ex]]
        sm = (~ex) & (c < size)
        code[act[sm]] = tcode[c[sm]]
        tid[act[sm]] = ttid[c[sm]]
        keep = ~(ex | sm)
        act = act[keep]
        c = c[keep]
        prev[act] = c
        cur[act] = np.where(c & 1, (q * c + add) >> 1, c >> 1)
        rounds += 1
        if rounds > 200000:
            raise RuntimeError("walk did not resolve")
    return code, tid, tcode, ttid


def run_case(k: int, world: str, cap_names: list[str]) -> list[dict[str, object]]:
    q, add, plant = WORLDS[world]
    big, n = 1 << k, 1 << (k - 5)
    bmax = k**3
    size = max(1 << 12, bmax + 1)
    xs = np.arange(big, 2 * big + n - 1, dtype=np.int64)
    caps_all = {"3X": 3 * big, "kX": k * big, "64X": 64 * big}
    caps = {c: caps_all[c] for c in cap_names}
    state = xs.copy()
    odd_count = np.zeros(xs.size, dtype=np.int64)
    phase = {c: np.zeros(xs.size, dtype=np.int8) for c in caps}
    for i in range(1, k + 1):
        odd = state & 1
        state = np.where(odd == 1, (q * state + add) >> 1, state >> 1)
        odd_count += odd
        for c, cap in caps.items():
            ph = phase[c]
            ph[(ph == 0) & (state > cap)] = i
    key = (state << 6) | odd_count
    lo = np.maximum(0, xs - 2 * big + 1)
    hi1 = np.minimum(n - 1, xs - big) + 1
    ws = widths(k)
    rows: list[dict[str, object]] = []
    for c, cap in caps.items():
        code, tid, tcode, ttid = terminals(state, cap, q, add, plant, size)
        # least member of every component met by some z <= bmax
        least: dict[int, int] = {}
        for z in range(1, bmax + 1):
            least.setdefault(int(ttid[z]), z)
        comps = sorted(
            (a, int(tcode[a]), t) for t, a in least.items()
        )  # (least member, code, terminal id)
        ids = np.array(sorted(least), dtype=np.int64)
        avals = np.array([least[int(t)] for t in ids], dtype=np.int64)
        pos = np.searchsorted(ids, tid)
        pos = np.minimum(pos, ids.size - 1)
        amem = np.where(ids[pos] == tid, avals[pos], bmax + 1)
        bits = {
            "stay": code == 0,
            "cyc": code == 2,
            "not1": code != 1,
        }
        full = {b: 0 for b in BITS}
        split: dict[str, dict[tuple[int, int], int]] = {b: {} for b in BITS}
        for t, w in enumerate(ws):
            idx = np.arange(xs.size) if t == 0 else np.flatnonzero(phase[c] == t)
            lo_t, hi_t = lo[idx], hi1[idx]
            for a in range(w):
                wgt = count_below(hi_t, t, w, a) - count_below(lo_t, t, w, a)
                sel = wgt > 0
                if not sel.any():
                    continue
                i1 = idx[sel]
                i2 = i1 - (a << t)
                wg = wgt[sel]
                fail = key[i1] != key[i2]
                a1, a2 = amem[i1], amem[i2]
                small = (a1 <= bmax) & (a2 <= bmax)
                for b, arr in bits.items():
                    dis = arr[i1] != arr[i2]
                    assert not (dis & ~fail).any(), "merged pair disagrees"
                    full[b] += int(wg[dis].sum())
                    m = dis & small
                    if m.any():
                        lo_a = np.minimum(a1[m], a2[m])
                        hi_a = np.maximum(a1[m], a2[m])
                        pk = lo_a * (bmax + 2) + hi_a
                        uk, inv = np.unique(pk, return_inverse=True)
                        sums = np.bincount(inv, weights=wg[m].astype(np.float64))
                        sp = split[b]
                        for kk, s in zip(uk.tolist(), sums.tolist()):
                            pr = (kk // (bmax + 2), kk % (bmax + 2))
                            sp[pr] = sp.get(pr, 0) + int(round(s))
        for b in BITS:
            rows.append(
                {
                    "world": world,
                    "k": k,
                    "cap": c,
                    "bit": b,
                    "XN": big * n,
                    "bmax": bmax,
                    "D_all": full[b],
                    "pairs": sorted(
                        ([p[0], p[1], v] for p, v in split[b].items()),
                        key=lambda r: -r[2],
                    ),
                    "comps": [list(x) for x in comps[:200]],
                    "ncomps": len(comps),
                }
            )
    return rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kmin", type=int, default=12)
    ap.add_argument("--kmax", type=int, default=16)
    ap.add_argument("--world", action="append", choices=sorted(WORLDS))
    ap.add_argument("--cap", action="append", choices=["3X", "kX", "64X"])
    args = ap.parse_args()
    for world in args.world or ["3x+1"]:
        for k in range(args.kmin, args.kmax + 1):
            t0 = time.time()
            for row in run_case(k, world, args.cap or ["3X", "kX"]):
                print(json.dumps(row), flush=True)
            print(f"{world} k={k} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
