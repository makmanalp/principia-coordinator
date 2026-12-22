"""Pandoro300: (1) merger decay of the arms n, B0=T(2n+1) in three worlds;
(2) sampled C_k with H above all small cycles; (3) 64-step block cost on cycles >= 16.
Stdlib, fixed seeds, written from the brief's definitions. Evidence only."""

from __future__ import annotations

import math
import random
import sys


def T(x: int, c: int) -> int:
    return x >> 1 if x % 2 == 0 else (3 * x + c) // 2


def merger_decay(c: int, ls: list[int], N: int = 20000, bits: int = 400, seed: int = 7):
    """Fraction of n (uniform `bits`-bit) whose arms A=n, B=T(2n+1) are not equal at any date <= l.
    bits >> max(ls), so the first l parities of both arms are those of fair 2-adic digits."""
    rnd = random.Random(seed + c)
    L = max(ls)
    first = []
    for _ in range(N):
        n = rnd.getrandbits(bits) | (1 << (bits - 1))
        a, b = n, 3 * n + (3 + c) // 2
        m = None
        for i in range(L + 1):
            if a == b:
                m = i
                break
            a, b = T(a, c), T(b, c)
        first.append(m)
    out = []
    for l in ls:
        f = sum(1 for m in first if m is None or m > l) / N
        out.append((l, round(f, 4), round(f * math.sqrt(l), 3)))
    return out


def cycle_rep(x: int, c: int) -> int:
    S = set()
    while x not in S:
        S.add(x)
        x = T(x, c)
    cyc = [x]
    y = T(x, c)
    while y != x:
        cyc.append(y)
        y = T(y, c)
    return min(cyc)


def sample_C(c: int, k: int, U: int, N: int, seed: int = 11):
    H = 2**U
    nu = 1 - 0.5 * math.log2(3)
    center = math.floor((k - U) / nu)
    rad = math.ceil(math.sqrt(k)) * math.ceil(math.log2(k))
    gap = k ** (1 / 3)
    half = (k + 1) // 2
    rnd = random.Random(seed + 100 * k + c)
    stats = {"C": 0, "viol_in_C": 0, "rev_in_C": 0, "viol": 0, "rev": 0, "bad_merge": 0,
             "viol_in_C_cycle_ge16": 0, "C_row_violation_of_inclusion": 0}
    for _ in range(N):
        n = rnd.randrange(2**k, 2 ** (k + 1))
        B0 = 3 * n + (3 + c) // 2
        a, b, d, i = n, B0, 1, 0
        tA = tB = u = v = None
        ds = []
        merged = None
        while True:
            if tA is None and a < H:
                tA, u = i, a
            if tB is None and b < H:
                tB, v = i, b
            ds.append(d)
            if merged is None and a == b:
                merged = i
                if a >= H and d != 0:
                    stats["bad_merge"] += 1
            if tA is not None and tB is not None:
                break
            oa, ob = a & 1, b & 1
            a, b = T(a, c), T(b, c)
            d += ob - oa
            i += 1
        sigma = min(tA, tB)
        w = ds[half:sigma]
        inC = False
        if u != v and abs(tA - center) <= rad and abs(tB - center) <= rad:
            for s in (1, -1):
                if all(s * x > 0 for x in w) and s * ds[sigma] > gap:
                    inC = True
        if inC and merged is not None and merged <= half:
            stats["C_row_violation_of_inclusion"] += 1
        ga = cycle_rep(u, c) == 1
        gb = cycle_rep(v, c) == 1
        stats["C"] += inC
        if ga and not gb:
            stats["viol"] += 1
            if inC:
                stats["viol_in_C"] += 1
                if cycle_rep(v, c) >= 16:
                    stats["viol_in_C_cycle_ge16"] += 1
        if gb and not ga:
            stats["rev"] += 1
            stats["rev_in_C"] += inC
    f = math.sqrt(k) / N
    return {"c": c, "k": k, "U": U, "N": N,
            "C*sqrtk/2^k": round(stats["C"] * f, 3),
            "a*sqrtk": round(stats["viol"] * f, 3), "b*sqrtk": round(stats["viol_in_C"] * f, 3),
            "rev*sqrtk": round(stats["rev"] * f, 3), "brev*sqrtk": round(stats["rev_in_C"] * f, 3),
            "share_viol_in_C": round(stats["viol_in_C"] / max(1, stats["C"]), 3),
            "viol_in_C_on_cycle_min>=16": stats["viol_in_C_cycle_ge16"],
            "bad_merge": stats["bad_merge"], "inclusion_failures": stats["C_row_violation_of_inclusion"]}


def block_F_on_cycle(c: int, start: int, blocks: int = 50):
    x = start
    Fs = []
    for _ in range(blocks):
        W = 0
        for _ in range(64):
            W += 1 if x & 1 else -1
            x = T(x, c)
        Fs.append(W * W - 128)
    return sum(Fs) / len(Fs), min(Fs)


if __name__ == "__main__":
    what = sys.argv[1]
    if what == "merger":
        for c in (1, -1, 5):
            print("merger c=%d" % c, merger_decay(c, [4, 8, 16, 32, 64, 128, 256]), flush=True)
    elif what == "C":
        c = int(sys.argv[2])
        U = int(sys.argv[3])
        for k in [int(x) for x in sys.argv[4].split(",")]:
            print(sample_C(c, k, U, int(sys.argv[5])), flush=True)
    elif what == "cycF":
        for c, s in ((-1, 17), (5, 19), (5, 23), (5, 187), (5, 347), (1, 1)):
            print("c=%d cycle %d: mean F per 64-block, min F" % (c, s), block_F_on_cycle(c, s))
