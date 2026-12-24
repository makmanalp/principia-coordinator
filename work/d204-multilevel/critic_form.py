"""Is the critic's intermediate count p(m) <= (T+L+1)*m + O(1) true?  (Dingus204)  stdlib: python3 -I critic_form.py
Search among ADMISSIBLE L-level words (every gap e_i >= 1) with many large jumps for p(m) - (T+L+1)*m > 0,
and compare with the exact bound Tc*m + Vc  (Tc = T + [W > 0], Vc = V + W)."""
from __future__ import annotations

import os
import random
import sys
from math import gcd

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from count_check import h_from_H, pcount, stats, word


def main() -> None:
    rng = random.Random(2045)
    K, S = 1054, 1671
    assert gcd(K, S) == 1
    b = [(i + 1) * S // K - i * S // K for i in range(K)]
    best = None
    tried = adm = 0
    for L in (3, 4):
        for T in (40, 60, 90):
            for _ in range(400):
                tried += 1
                cuts = sorted(rng.sample(range(1, K), T))
                H = []
                prev = 0
                lev = rng.randrange(L)
                for c in cuts + [K]:
                    H += [lev] * (c - prev)
                    prev = c
                    lev = rng.choice([x for x in range(L) if abs(x - lev) >= L - 2 and x != lev])
                h = h_from_H(K, S, H)
                if any(b[i] + h[i] - h[(i + 1) % K] < 1 for i in range(K)):
                    continue
                adm += 1
                T_, V, W = stats(H)
                w = word(K, S, h)
                for m in (12, 14, 16, 18):
                    p = pcount(w, m)
                    exact = (T_ + (1 if W else 0)) * m + V + W
                    assert p <= exact
                    cr = p - (T_ + L + 1) * m
                    if best is None or cr > best[0]:
                        best = (cr, L, T_, V, W, m, p, exact, (T_ + L + 1) * m, tuple(cuts), tuple(H[c] for c in [0] + cuts))
    print("tried", tried, "admissible", adm)
    if best:
        cr, L, T_, V, W, m, p, exact, critic, cuts, levs = best
        print(f"K={K} S={S} L={L} T={T_} V={V} W={W} m={m}: p(m)={p}, exact bound={exact}, (T+L+1)m={critic}, excess={cr}")
        print("cuts", cuts)
        print("levels", levs)


if __name__ == "__main__":
    main()
