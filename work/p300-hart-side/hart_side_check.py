"""Independent finite check of the Hart-side inputs of n-a9bd8a5d1a (Pandoro300).

Written from the brief's section 1 statement, not from anyone's code. Stdlib only.
World c: T(2x)=x, T(2x+1)=(3(2x+1)+c)/2, so B0 = T(2n+1) = 3n+(3+c)/2.
c=1 is Collatz (B0=3n+2); c=-1 and c=5 are controls with extra cycles.

Per octave 2^k <= n < 2^(k+1), exhaustive (or a fixed-seed sample), it reports
  nomerge : #{n : no integer merger A_i == B_i at a date i <= ceil(k/2)}     (merger input)
  C       : |C_k| exactly as in the brief (window, u != v, sign guard, gap)
  a, b    : forward violations (g(n)=1, g(B0)=0) in the octave / in C_k
  reverse : g(n)=0, g(B0)=1 in the octave
  why     : a - b split by the first failed clause (merged, u=v, tie, gap, window)
  bad_merge : integer mergers A_i == B_i >= H with d_i != 0 (should be 0)
all scaled by sqrt(k)/2^k where useful.
"""

from __future__ import annotations

import math
import random
import sys


def step(x: int, c: int) -> int:
    return x >> 1 if x % 2 == 0 else (3 * x + c) // 2


def make_label(c: int):
    memo: dict[int, bool] = {}

    def g(x: int) -> bool:
        path = []
        seen = set()
        y = x
        while y not in memo and y not in seen:
            seen.add(y)
            path.append(y)
            y = step(y, c)
        if y in memo:
            val = memo[y]
        else:  # y starts a cycle: label = 1 is on it
            cyc = [y]
            z = step(y, c)
            while z != y:
                cyc.append(z)
                z = step(z, c)
            val = 1 in cyc
        for p in path:
            memo[p] = val
        if len(memo) > 3_000_000:
            memo.clear()
        return val

    return g


def row(n: int, k: int, c: int, U: int, H: int, center: int, rad: int, gap: float):
    """Return (in_C, reason, merged_early, bad_merge, B0)."""
    B0 = 3 * n + (3 + c) // 2
    a, b = n, B0
    d = 1
    tA = tB = None
    u = v = None
    half = (k + 1) // 2
    merged_at = None
    bad = 0
    ds = []  # d_i for i = 0..
    i = 0
    while tA is None or tB is None:
        if tA is None and a < H:
            tA, u = i, a
        if tB is None and b < H:
            tB, v = i, b
        ds.append(d)
        if merged_at is None and a == b:
            merged_at = i
            if a >= H and d != 0:
                bad += 1
        if tA is not None and tB is not None:
            break
        oa, ob = a & 1, b & 1
        a, b = step(a, c), step(b, c)
        d += ob - oa
        i += 1
        if i > 50 * k + 1000:
            return (False, "runaway", False, bad, B0)
    early = merged_at is not None and merged_at <= half
    sigma = min(tA, tB)
    if early:
        return (False, "merged", True, bad, B0)
    if u == v:
        return (False, "u=v", False, bad, B0)
    # sign guard on [ceil(k/2), sigma)
    window_d = ds[half:sigma]
    for s in (1, -1):
        if all(s * x > 0 for x in window_d):
            if s * ds[sigma] > gap:
                ok_sign = True
                break
            else:
                ok_sign = None  # persisted, small gap
                break
    else:
        ok_sign = False
    if ok_sign is False:
        return (False, "tie", False, bad, B0)
    if ok_sign is None:
        return (False, "gap", False, bad, B0)
    if abs(tA - center) > rad or abs(tB - center) > rad:
        return (False, "window", False, bad, B0)
    return (True, "in", False, bad, B0)


def octave(k: int, c: int, sample: int | None = None, seed: int = 1):
    U = math.floor(k ** 0.25 + 1e-12)
    H = 2**U
    nu = 1 - 0.5 * math.log2(3)
    center = math.floor((k - U) / nu)
    rad = math.ceil(math.sqrt(k)) * math.ceil(math.log2(k))
    gap = k ** (1 / 3)
    g = make_label(c)
    lo = 2**k
    if sample is None:
        ns = range(lo, 2 * lo)
        scale = 1.0
    else:
        rnd = random.Random(seed + 1000 * k + c)
        ns = [rnd.randrange(lo, 2 * lo) for _ in range(sample)]
        scale = lo / sample
    cnt = {"C": 0, "nomerge": 0, "a": 0, "b": 0, "rev": 0, "brev": 0, "bad": 0}
    why = {"merged": 0, "u=v": 0, "tie": 0, "gap": 0, "window": 0, "runaway": 0, "in": 0}
    for n in ns:
        inC, reason, early, bad, B0 = row(n, k, c, U, H, center, rad, gap)
        cnt["bad"] += bad
        if not early:
            cnt["nomerge"] += 1
        if inC:
            cnt["C"] += 1
        gn, gb = g(n), g(B0)
        if gn and not gb:
            cnt["a"] += 1
            why[reason] += 1
            if inC:
                cnt["b"] += 1
        if gb and not gn:
            cnt["rev"] += 1
            if inC:
                cnt["brev"] += 1
    f = math.sqrt(k) / lo * scale
    return {
        "k": k, "c": c, "U": U, "n": len(ns),
        "nomerge*sqrtk/2^k": round(cnt["nomerge"] * f, 4),
        "C*sqrtk/2^k": round(cnt["C"] * f, 4),
        "a*sqrtk": round(cnt["a"] * f, 4),
        "b*sqrtk": round(cnt["b"] * f, 4),
        "rev*sqrtk": round(cnt["rev"] * f, 4),
        "brev*sqrtk": round(cnt["brev"] * f, 4),
        "a_minus_b_by_reason": {r: why[r] for r in why if r != "in" and why[r]},
        "bad_merge": cnt["bad"],
    }


if __name__ == "__main__":
    c = int(sys.argv[1])
    ks = [int(x) for x in sys.argv[2].split(",")]
    sample = int(sys.argv[3]) if len(sys.argv) > 3 else None
    for k in ks:
        print(octave(k, c, sample), flush=True)
