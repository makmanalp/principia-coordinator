"""Extras for count_check.py (Dingus204).  stdlib: python3 -I extra_check.py
 (X1) the critic's form p(m) <= (T+L+1)*m + O(1): search for words where p(m) - (T+L+1)*m is large.
 (X2) negative controls for the exact count: drop W, or use slope T, and show the first rejected word.
 (X3) sharpness: words with all S windows of length m distinct and (T+1)*m + V + W - S small.
 (X4) exact cycles of 3x+c, c = 2^S - 3^K, built from a level function; the real parity word is compared with
      the coding, the counts are checked on it, and the d = 1 peak formula is shown to fail there (control).
"""
from __future__ import annotations

import itertools
import os
import random
import sys
from math import gcd, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script folder
from count_check import few_change_H, h_from_H, pcount, qcount, rank_levels, stats, word


def x1() -> None:
    rng = random.Random(2041)
    best = (-10**9,)
    for (K, S) in [(118, 187), (200, 317), (306, 485), (359, 569)]:
        assert gcd(K, S) == 1
        for L in (3, 5, 9):
            for T in (6, 10, 16, 24):
                for _ in range(6):
                    cuts = sorted(rng.sample(range(1, K), T))
                    H = []
                    prev = 0
                    lev = 0
                    for c in cuts + [K]:
                        H += [lev] * (c - prev)
                        prev = c
                        lev = (L - 1) - lev
                    h = h_from_H(K, S, H)
                    T_, V, W = stats(H)
                    w = word(K, S, h)
                    for m in range(4, 16):
                        p = pcount(w, m)
                        assert p <= (T_ + 1) * m + V + W
                        cr = p - (T_ + L + 1) * m
                        if cr > best[0]:
                            best = (cr, K, S, L, T_, V, W, m, p, (T_ + 1) * m + V + W, tuple(cuts))
    print("X1 largest p(m) - (T+L+1)m found: excess,K,S,L,T,V,W,m,p,exact bound,cuts =", best)


def x2() -> None:
    found = {"noW": None, "slopeT": None}
    for K in range(2, 8):
        for S in range(K + 1, 2 * K):
            if gcd(K, S) != 1:
                continue
            for h in itertools.product(range(2), repeat=K):
                H = rank_levels(K, S, list(h))
                T, V, W = stats(H)
                w = word(K, S, list(h))
                for m in range(1, S):
                    p = pcount(w, m)
                    if found["noW"] is None and p > (T + 1) * m + V:
                        found["noW"] = (K, S, h, m, p, (T + 1) * m + V)
                    if found["slopeT"] is None and p > T * m + V + W:
                        found["slopeT"] = (K, S, h, m, p, T * m + V + W)
    print("X2 control, W dropped, rejected at K,S,h,m,p,bound:", found["noW"])
    print("X2 control, slope T, rejected at K,S,h,m,p,bound:", found["slopeT"])
    assert found["noW"] and found["slopeT"]


def x3() -> None:
    rng = random.Random(2043)
    for (K, S) in [(41, 65), (94, 149), (306, 485)]:
        best = None
        for L in (2, 3):
            for T in range(1, K // 3):
                for _ in range(60 if K < 100 else 8):
                    H = few_change_H(K, L, T, rng)
                    h = h_from_H(K, S, H)
                    T_, V, W = stats(H)
                    w = word(K, S, h)
                    b = [(i + 1) * S // K - i * S // K for i in range(K)]
                    if any(b[i] + h[i] - h[(i + 1) % K] < 1 for i in range(K)):
                        continue  # not a cycle word
                    # least m with all windows distinct
                    lo = 1
                    while pcount(w, lo) < S:
                        lo += 1
                    slack = (T_ + 1) * lo + V + W - S
                    ll = 1
                    while qcount(K, S, h, ll) < K:
                        ll += 1
                    slack3 = (T_ + 1) * ll + 1 - K
                    key = (slack3, slack)
                    if best is None or key < best[0]:
                        best = (key, L, T_, lo, ll, tuple(H))
        (slack3, slack), L, T_, lo, ll, H = best
        print(f"X3 shape ({K},{S}): admissible {L}-level word, T = {T_}: all K lists distinct from l = {ll} "
              f"with (T+1)l+1-K = {slack3}; all S windows distinct from m = {lo} with (T+1)m+V+W-S = {slack}")
        if K < 100:
            print("   H (rank order) =", "".join(map(str, H)))


def x4() -> None:
    rng = random.Random(2044)
    tests = 0
    for (K, S) in [(41, 65), (94, 149), (306, 485)]:
        c = 2 ** S - 3 ** K
        assert c > 0 and gcd(K, S) == 1
        b = [(i + 1) * S // K - i * S // K for i in range(K)]
        for L in (1, 2, 3):
            for trial in range(40):
                T = 0 if (L == 1 or trial == 0) else rng.randrange(1, 12)
                H = [0] * K if L == 1 else few_change_H(K, L, T, rng)
                h = h_from_H(K, S, H)
                if any(b[i] + h[i] - h[(i + 1) % K] < 1 for i in range(K)):
                    continue
                A = [i * S // K - h[i] + h[0] for i in range(K)]  # A_0 = 0, increasing
                x0 = sum(3 ** (K - 1 - i) * 2 ** A[i] for i in range(K))
                # run the real map and read the real parity word
                xs = []
                x = x0
                bits = []
                for i in range(K):
                    assert x % 2 == 1
                    xs.append(x)
                    y = 3 * x + c
                    e = 0
                    while y % 2 == 0:
                        y //= 2
                        e += 1
                    assert e == b[i] + h[i] - h[(i + 1) % K]
                    bits += [1] + [0] * (e - 1)
                    x = y
                assert x == x0 and len(bits) == S
                if len(set(xs)) < K:
                    continue
                w = word(K, S, h)
                sh = (-h[0]) % S
                assert all(bits[t] == w[(t + sh) % S] for t in range(S))
                T_, V, W = stats(rank_levels(K, S, h))
                Lr = max(h) + 1
                Ymax = max(2 ** (Lr - 1 - h[i]) * xs[i] for i in range(K))
                l = 0
                while 3 ** l <= Ymax:
                    l += 1
                assert K <= (T_ + 1) * l + 1
                for y in (2 ** (Lr - 1 - h[i]) * xs[i] for i in range(K)):
                    assert 2 ** S * y ** K < (3 * y + c * 2 ** Lr) ** K
                for m in range(1, 40):
                    assert pcount(bits, m) <= (T_ + 1) * m + V + W
                tests += 1
                if L == 1:
                    lam = S * log(2) - K * log(3)
                    l1 = 0
                    while 3 ** l1 < 2 ** Lr * K / (3 * lam):
                        l1 += 1
                    print(f"X4 control ({K},{S}), 3x+c world, levels {Lr}, T = {T_}: true l = {l}; d=1 formula l1 = {l1}; "
                          f"K <= (T+1)*l1+1 is {K <= (T_ + 1) * l1 + 1}")
                    if L == 1:
                        break
    print("X4 exact 3x+c cycles checked:", tests)


if __name__ == "__main__":
    x2()
    x4()
    x3()
    x1()
