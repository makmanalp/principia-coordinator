#!/usr/bin/env python3
"""Pandoro307: C_k tables, balanced-merger counts and a stretched 64-block statistic in 3x+c, c in {1,-1,1091}.

Own code written from brief n-a9bd8a5d1a section 1 (same conventions as work/p305-factorize/tables.py, which I read):
T_c(2x)=x, T_c(2x+1)=(3(2x+1)+c)/2; arms A=n, B=T_c(2n+1)=3n+(3+c)/2; d_i = 1 + J_i(B) - J_i(A); H = 2^U.
C_k: (1) both first dates below H inside the window, (2) u != v, (3) persistent sign of d_i on ceil(k/2) <= i < sigma
and |d_sigma| > k^(1/3) with that sign.
Extra per row:
- bal: some i <= sigma with A_i == B_i and d_i == 0 (balanced meeting; d_i is the chain grade m of Hart App. A);
- any: some i <= sigma with A_i == B_i;
- bad label of v: c=1091 -> v in the basin of the cycle through 77213; c=-1 -> v not reaching 1 or the 5-cycle
  (i.e. the 17-cycle); c=1 -> 'slow' t(v) > M (no other cycle known);
- stretched block statistic (the literal one is identically 0 for k <= 63^3, since M = ceil(k^(1/3)) < 64):
  from r = v (tau = 0 because v < H <= R = k^100), L = min(NB, time to floor), floor = 15*|c| (16365 for 1091),
  sum over complete 64-blocks of F = D_64^2 - 128.
Usage: ctab.py --c 1091 --k 30 --U 17 --sample 262144 [--seed S] [--NB 2048] [--pair shape|transport]
The transported pair (n, 3n+2c) is the brief's pair (m, 3m+2) for m = n/c (rational 3x+1); the shape pair is not.
One JSON line of exact integer counts.
"""

from __future__ import annotations

import argparse
import json
import math
import random


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--c", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--U", type=int, required=True)
    ap.add_argument("--sample", type=int, default=1 << 18)
    ap.add_argument("--seed", type=int, default=-1)
    ap.add_argument("--NB", type=int, default=2048)
    ap.add_argument("--pair", choices=["shape", "transport"], default="shape",
                    help="shape: B = T_c(2n+1) = 3n+(3+c)/2; transport: B = 3n+2c = c*T_1(2(n/c)+1)")
    a = ap.parse_args()
    c, k, U = a.c, a.k, a.U
    H = 1 << U
    floor = 15 * abs(c)
    k2 = -(-k // 2)
    gap = k ** (1.0 / 3.0)
    centre = math.floor((k - U) / (1 - 0.5 * math.log2(3)))
    rad = math.isqrt(k)
    if rad * rad < k:
        rad += 1
    rad *= math.ceil(math.log2(k))
    lo, hi = centre - rad, centre + rad
    off = (3 + c) // 2 if a.pair == "shape" else 2 * c
    M = round((U - 4) / (1 - 0.5 * math.log2(3)))

    def step(x: int) -> int:
        return (3 * x + c) >> 1 if x & 1 else x >> 1

    # bad-label sets: cycle elements of the non-principal cycles
    if c == 1091:
        badcyc: set[int] = set()
        x = 77213
        while x not in badcyc:
            badcyc.add(x)
            x = step(x)
    elif c == -1:
        badcyc = set()
        x = 17
        while x not in badcyc:
            badcyc.add(x)
            x = step(x)
    goodmin = {1: 1, -1: 1, 1091: 1}[c]
    memo_bad: dict[int, int] = {}

    def bad(y: int) -> int:
        if y in memo_bad:
            return memo_bad[y]
        x, t = y, 0
        if c == 1:
            while x > 15:
                x = step(x)
                t += 1
            r = int(t > M)
        else:
            seen = set()
            while x not in badcyc and x not in seen:
                seen.add(x)
                x = step(x)
            r = int(x in badcyc)
        memo_bad[y] = r
        return r

    memo_blk: dict[int, tuple[int, int]] = {}

    def blocks(r0: int) -> tuple[int, int]:
        """(number of complete blocks, sum of F) from r0 with budget NB, stopping at the floor."""
        if r0 in memo_blk:
            return memo_blk[r0]
        x = r0
        par = []
        while len(par) < a.NB and not (x <= floor):
            par.append(x & 1)
            x = step(x)
        m = len(par) // 64
        s = 0
        for j in range(m):
            W = 2 * sum(par[64 * j : 64 * j + 64]) - 64
            s += W * W - 128
        memo_blk[r0] = (m, s)
        return m, s

    seed = a.seed if a.seed >= 0 else 307_000 + 100 * k + (c % 997)
    rng = random.Random(seed)
    rows = 0
    skipped = 0
    cnt = {"all": [0, 0, 0, 0, 0, 0], "C": [0, 0, 0, 0, 0, 0]}  # rows, bal, any, badv, viol(u good, v bad), landed
    blk = {"all": [0, 0, 0], "C": [0, 0, 0]}  # rows with blocks, sum m, sum F
    blk_bad = {"all": [0, 0], "C": [0, 0]}  # sum m, sum F over bad-v rows
    for _ in range(a.sample):
        n = (1 << k) + rng.getrandbits(k)
        if abs(c) > 1 and n % abs(c) == 0:
            skipped += 1
            continue
        rows += 1
        A, B = n, 3 * n + off
        ja = jb = 0
        ta = tb = -1
        u = v = 0
        pos_ok = neg_ok = True
        cond3 = False
        sig_done = False
        balm = anym = False
        i = 0
        while i <= hi:
            if ta < 0 and A < H:
                ta, u = i, A
            if tb < 0 and B < H:
                tb, v = i, B
            dd = 1 + jb - ja
            if ta < 0 and tb < 0 and A == B:
                anym = True
                if dd == 0:
                    balm = True
            if not sig_done:
                if ta >= 0 or tb >= 0:
                    sig_done = True
                    cond3 = (pos_ok and dd > gap) or (neg_ok and -dd > gap)
                elif i >= k2:
                    if dd <= 0:
                        pos_ok = False
                    if dd >= 0:
                        neg_ok = False
            if ta >= 0 and tb >= 0:
                break
            if ta < 0:
                ja += A & 1
                A = step(A)
            if tb < 0:
                jb += B & 1
                B = step(B)
            i += 1
        landed = ta >= 0 and tb >= 0
        inC = landed and lo <= ta <= hi and lo <= tb <= hi and u != v and cond3
        keys = ["all", "C"] if inC else ["all"]
        bv = bu = 0
        if landed:
            bv, bu = bad(v), bad(u)
        for key in keys:
            z = cnt[key]
            z[0] += 1
            z[1] += balm
            z[2] += anym
            z[3] += bv
            z[4] += int(landed and bv == 1 and bu == 0)
            z[5] += landed
            if landed:
                m, s = blocks(v)
                blk[key][0] += m > 0
                blk[key][1] += m
                blk[key][2] += s
                if bv:
                    blk_bad[key][0] += m
                    blk_bad[key][1] += s
    print(json.dumps({
        "c": c, "k": k, "U": U, "H": H, "M_slow": M if c == 1 else None, "window": [lo, hi], "NB": a.NB, "pair": a.pair,
        "floor": floor, "seed": seed, "rows": rows, "skipped_mult_c": skipped,
        "fields": "rows,bal_merge,any_merge,bad_v,viol,landed", "cnt": cnt,
        "blk_rows_m_F": blk, "blk_bad_m_F": blk_bad,
    }), flush=True)


if __name__ == "__main__":
    main()
