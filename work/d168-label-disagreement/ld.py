"""Label disagreement among failed mergers in anton's first-exit layers (numpy version).

Setting (github.com/antoshashakov/collatz-atg, research/layers.md, read as data):
X = 2^k, N = X/32, rows X <= n < 2X, columns 0 <= j < N, address x = n + j,
T(even) = x/2, T(odd) = (q x + add)/2, cap L, depth-t reference x_t = n + j_t with
j_t = j - 2^t (floor(j / 2^t) mod w_t), series widths w_t, depths 0..d = max(0, k-13).

For every cell and depth t with M_t(x) = 1 (first exit above L at date t; M_0 = 1) the
pair (x, x_t) is a FAILED MERGER when (T^k x, odd count) != (T^k x_t, odd count); a
balanced merger at any date <= k is equivalent to equality at date k. The pair
DISAGREES for a label bit u when u(T^k x) != u(T^k x_t). Everything is summed with the
Hankel multiplicity (number of cells (n, j) giving the pair).

Bits (anton's oracle, checks/layers.py: walk until above L, or 1, or the plant, or a
repeat): stay-bad = [code 0: the walk from T^k x exits above L]; cyc-live = [code 2: it
ends in a cycle other than 1, or at the plant].

Run: uv run --with numpy python ld.py run --kmin 12 --kmax 20 --world 3x+1 > out.jsonl
"""

from __future__ import annotations

import argparse
import json
import sys
import time

import numpy as np

WORLDS: dict[str, tuple[int, int, int]] = {
    "3x+1": (3, 1, 0),
    "3x-1": (3, -1, 0),
    "3x+5": (3, 5, 0),
    "3x+1p5": (3, 1, 5),
    "5x+1": (5, 1, 0),
}
SMALL = 1 << 12


def widths(k: int) -> list[int]:
    """Series widths w_0..w_d of layers.md section 2."""
    out = [32]
    for t in range(1, k - 12):
        out.append(
            min(64 << (t * (t + 1) - 1).bit_length(), 256 << ((k - t - 13) // 2))
        )
    return out


def small_codes(cap: int, q: int, add: int, plant: int) -> np.ndarray:
    """Oracle codes for 1 <= v < SMALL: 0 exit, 1 reaches 1, 2 other cycle or plant."""
    solved: dict[int, int] = {1: 1}
    if plant:
        solved[plant] = 2
    for v in range(1, SMALL):
        seen: set[int] = set()
        x = v
        while x <= cap and x not in solved and x not in seen:
            seen.add(x)
            x = (q * x + add) // 2 if x & 1 else x // 2
        code = 0 if x > cap else solved.get(x, 2)
        for y in seen:
            solved[y] = code
    tab = np.zeros(SMALL, dtype=np.int8)
    for v in range(1, SMALL):
        tab[v] = solved[v]
    return tab


def codes(
    start: np.ndarray, cap: int, q: int, add: int, plant: int
) -> tuple[np.ndarray, np.ndarray]:
    """Oracle code of every entry of start, and for code 0 the number of steps to the exit.

    Vectorised walk down to the small table. Entries that reach the small table with
    code 0 are walked on (plain Python) to get their exit offset.
    """
    tab = small_codes(cap, q, add, plant)
    out = np.full(start.shape, -1, dtype=np.int8)
    off = np.full(start.shape, -1, dtype=np.int64)
    cur = start.copy()
    act = np.arange(start.size)
    rounds = 0
    while act.size:
        c = cur[act]
        ex = c > cap
        out[act[ex]] = 0
        off[act[ex]] = rounds
        sm = (~ex) & (c < SMALL)
        out[act[sm]] = tab[c[sm]]
        for pos in act[sm & (tab[np.minimum(c, SMALL - 1)] == 0)]:
            y, r = int(cur[pos]), rounds
            while y <= cap:
                y = (q * y + add) // 2 if y & 1 else y // 2
                r += 1
            off[pos] = r
        keep = ~(ex | sm)
        act = act[keep]
        c = c[keep]
        cur[act] = np.where(c & 1, (q * c + add) >> 1, c >> 1)
        rounds += 1
        if rounds > 200000:
            raise RuntimeError("walk did not resolve")
    return out, off


def count_below(m: np.ndarray, t: int, w: int, a: int) -> np.ndarray:
    """#{0 <= j < m : (j >> t) mod w == a}, elementwise in m."""
    period = w << t
    return (m // period << t) + np.clip(m % period - (a << t), 0, 1 << t)


def run_case(k: int, world: str, cap_names: list[str]) -> list[dict[str, object]]:
    q, add, plant = WORLDS[world]
    big, n = 1 << k, 1 << (k - 5)
    xs = np.arange(big, 2 * big + n - 1, dtype=np.int64)
    caps = {"3X": 3 * big, "kX": k * big, "64X": 64 * big}
    caps = {c: caps[c] for c in cap_names}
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
        code, off = codes(state, cap, q, add, plant)
        bits = {
            "stay": (code == 0).astype(np.int64),
            "cyc": (code == 2).astype(np.int64),
        }
        bad = bits["stay"]
        # classes of a bad arm by its exit date e = k + off: A e = k, B k < e <= 2k,
        # C 2k < e <= 6k, D e > 6k
        classes = {
            "A": (off == 0).astype(np.int64),
            "B": ((off > 0) & (off <= k)).astype(np.int64),
            "C": ((off > k) & (off <= 5 * k)).astype(np.int64),
            "D": (off > 5 * k).astype(np.int64),
        }
        for t, w in enumerate(ws):
            idx = np.arange(xs.size) if t == 0 else np.flatnonzero(phase[c] == t)
            acc = {
                "pairs": 0,
                "fail": 0,
                "same_value_unbalanced": 0,
            }
            lab = {
                b: {"f1": 0, "f2": 0, "f12": 0, "all1": 0, "all2": 0, "bad_merged": 0}
                for b in bits
            }
            cls = {z: {"all1": 0, "f1": 0, "f2": 0, "dis": 0} for z in classes}
            lo_t, hi_t = lo[idx], hi1[idx]
            for a in range(w):
                wgt = count_below(hi_t, t, w, a) - count_below(lo_t, t, w, a)
                sel = wgt > 0
                if not sel.any():
                    continue
                i1 = idx[sel]
                i2 = i1 - (a << t)
                wg = wgt[sel]
                assert int(i2.min()) >= 0
                diff = key[i1] != key[i2]
                acc["pairs"] += int(wg.sum())
                acc["fail"] += int(wg[diff].sum())
                acc["same_value_unbalanced"] += int(
                    wg[diff & (state[i1] == state[i2])].sum()
                )
                for b, arr in bits.items():
                    u1, u2 = arr[i1], arr[i2]
                    d = lab[b]
                    d["all1"] += int((wg * u1).sum())
                    d["all2"] += int((wg * u2).sum())
                    wf = wg * diff
                    d["f1"] += int((wf * u1).sum())
                    d["f2"] += int((wf * u2).sum())
                    d["f12"] += int((wf * u1 * u2).sum())
                    d["bad_merged"] += int((wg * (~diff) * (u1 != u2)).sum())
                wf = wg * diff
                b1, b2 = bad[i1], bad[i2]
                for z, arr in classes.items():
                    z1, z2 = arr[i1], arr[i2]
                    e = cls[z]
                    e["all1"] += int((wg * z1).sum())
                    e["f1"] += int((wf * z1).sum())
                    e["f2"] += int((wf * z2).sum())
                    e["dis"] += int((wf * (z1 * (1 - b2) + z2 * (1 - b1))).sum())
            row: dict[str, object] = {
                "world": world,
                "k": k,
                "cap": c,
                "t": t,
                "w": w,
                "XN": big * n,
            }
            row.update(acc)
            for b, d in lab.items():
                for name, val in d.items():
                    row[f"{b}_{name}"] = val
                row[f"{b}_dis"] = d["f1"] + d["f2"] - 2 * d["f12"]
            for z, e in cls.items():
                for name, val in e.items():
                    row[f"stay{z}_{name}"] = val
            rows.append(row)
    return rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run"])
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
