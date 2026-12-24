"""How sharp is K <= Tc*(l+1) as a count?  (Dingus204)  stdlib: python3 -I sharp.py
Admissible two-level words (all gaps e_i >= 1): H = 1 on ranks [0, K-s), free on [K-s, K), s = S mod K
(a level may rise only at a gap-2 date, i.e. from a rank >= K-s; with H = 1 below K-s nothing else is asked).
For each T: least l such that all K gap lists (e_(i-1..i-l)) are distinct, minimised over random cut sets and a
short local search, against the floor ceil(K/Tc) - 1 that the count allows."""
from __future__ import annotations

import os
import random
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from count_check import stats


def first_distinct(e: list[int]) -> int:
    K = len(e)
    lo, hi = 1, K
    while lo < hi:  # the list count is nondecreasing in l
        mid = (lo + hi) // 2
        if len({tuple(e[(i - k) % K] for k in range(1, mid + 1)) for i in range(K)}) == K:
            hi = mid
        else:
            lo = mid + 1
    return lo


def build(K: int, S: int, cuts: list[int]) -> tuple[list[int], list[int]]:
    s = S % K
    H = [1] * K
    lev = 1
    prev = K - s
    for c in sorted(cuts) + [K]:
        for j in range(prev, c):
            H[j] = lev
        prev = c
        lev = 1 - lev
    h = [H[i * S % K] for i in range(K)]
    b = [(i + 1) * S // K - i * S // K for i in range(K)]
    e = [b[i] + h[i] - h[(i + 1) % K] for i in range(K)]
    assert min(e) >= 1
    return H, e


def main() -> None:
    rng = random.Random(2047)
    for (K, S) in [(94, 149), (306, 485)]:
        assert gcd(K, S) == 1
        s = S % K
        for T in (2, 4, 8, 16):
            best = None
            for _ in range(60):
                cuts = sorted(rng.sample(range(K - s + 1, K), T))
                H, e = build(K, S, cuts)
                l = first_distinct(e)
                for _ in range(60):  # local search
                    c2 = list(cuts)
                    k = rng.randrange(T)
                    c2[k] = rng.randrange(K - s + 1, K)
                    if len(set(c2)) < T:
                        continue
                    H2, e2 = build(K, S, c2)
                    l2 = first_distinct(e2)
                    if l2 <= l:
                        cuts, H, e, l = sorted(c2), H2, e2, l2
                if best is None or l < best[0]:
                    best = (l, cuts, H)
            l, cuts, H = best
            T_, V, W = stats(H)
            Tc = T_ + (1 if W else 0)
            floor_ = -(-K // Tc) - 1
            print(f"({K},{S}) T = {T_}, Tc = {Tc}: least l with all gap lists distinct = {l}; count floor ceil(K/Tc)-1 = {floor_}; "
                  f"ratio {l / floor_:.2f}; cuts {cuts}")


if __name__ == "__main__":
    main()
