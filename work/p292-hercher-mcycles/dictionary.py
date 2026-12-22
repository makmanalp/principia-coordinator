"""Pandoro292: m (number of blocks 1^k 0^l = local minima) vs return reducibility.  Stdlib only.

Reuses the reducibility DFS of work/p288-irreducible/census.py (our own code).
Usage: dictionary.py exhaust Smax          (all primitive cycle-range necklaces, 3^K < 2^S)
       dictionary.py band Smax             (only K = max with 3^K < 2^S: the tight band)
       dictionary.py sample S m N seed     (random words with exactly m blocks, tight band K)
"""

from __future__ import annotations

import math
import random
import sys
from collections import defaultdict

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/p288-irreducible")
from census import explore, in_range, lyndon, returns  # noqa: E402


def blocks(w: str) -> tuple[list[int], list[int]]:
    """Run lengths (k_i, l_i) of the cyclic word, read from the start of a 1-run."""
    n = len(w)
    s = next(i for i in range(n) if w[i] == "1" and w[i - 1] == "0")
    r = w[s:] + w[:s]
    ks: list[int] = []
    ls: list[int] = []
    i = 0
    while i < n:
        j = i
        while j < n and r[j] == "1":
            j += 1
        ks.append(j - i)
        i = j
        while j < n and r[j] == "0":
            j += 1
        ls.append(j - i)
        i = j
    return ks, ls


def bitstuck(w: str) -> bool:
    return len(set(returns(w, "0"))) >= 3 and len(set(returns(w, "1"))) >= 3


def bitstuck_runs(ks: list[int], ls: list[int]) -> bool:
    """Paper criterion: returns of 1 = {l_i} u {0 if some k_i>=2}; of 0 = {k_i} u {0 if some l_i>=2}."""
    r1 = set(ls) | ({0} if max(ks) >= 2 else set())
    r0 = set(ks) | ({0} if max(ls) >= 2 else set())
    return len(r1) >= 3 and len(r0) >= 3


def classify(w: str) -> str:
    if bitstuck(w):
        return "stuck"
    red, _, _ = explore(w)
    return "red" if red else "irr_ns"


def table(Smax: int, band: bool) -> None:
    tot: dict[int, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    for S in range(2, Smax + 1):
        kb = math.floor(S * math.log(2) / math.log(3) - 1e-12)
        while 3 ** (kb + 1) < 2**S:
            kb += 1
        for w in lyndon(S):
            if not in_range(w) or (band and w.count("1") != kb):
                continue
            ks, ls = blocks(w)
            assert bitstuck(w) == bitstuck_runs(ks, ls), w
            c = classify(w)
            tot[len(ks)][c] += 1
            tot[len(ks)]["n"] += 1
    print(f"S<={Smax} band={band}: m  words  reducible  irreducible(non-stuck)  bit-stuck")
    for m in sorted(tot):
        t = tot[m]
        print(f"  m={m:2d}  {t['n']:6d}  {t['red']:6d}  {t['irr_ns']:6d}  {t['stuck']:6d}")


def comp(total: int, parts: int, rng: random.Random) -> list[int]:
    cuts = sorted(rng.sample(range(1, total), parts - 1))
    return [b - a for a, b in zip([0] + cuts, cuts + [total])]


def sample(S: int, m: int, N: int, seed: int) -> None:
    rng = random.Random(seed)
    K = max(k for k in range(S) if 3**k < 2**S)
    L = S - K
    cnt: dict[str, int] = defaultdict(int)
    for _ in range(N):
        ks, ls = comp(K, m, rng), comp(L, m, rng)
        w = "".join("1" * k + "0" * l for k, l in zip(ks, ls))
        cnt["stuck" if bitstuck_runs(ks, ls) else classify(w)] += 1
    print(f"S={S} K={K} m={m} N={N}: {dict(cnt)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "exhaust":
        table(int(a[1]), False)
    elif a[0] == "band":
        table(int(a[1]), True)
    else:
        sample(int(a[1]), int(a[2]), int(a[3]), int(a[4]))
