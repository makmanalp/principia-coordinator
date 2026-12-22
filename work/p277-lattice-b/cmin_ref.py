"""Stdlib reference: for each (S,K) in cycle range 3^K < 2^S < 4^K, the smallest
denominator c(w) = D/gcd(D,R_w) over primitive words w (the smallest 3x+c world,
c prime to 6, in which w is an integer cycle).  R_w = sum 3^(K-1-i) 2^(t_i),
t_0 = 0 < t_1 < ... < t_{K-1} <= S-1 (one representative per rotation class at least).
Usage: python3 -I cmin_ref.py SMAX [CMAX]
"""
import sys
from itertools import combinations
from math import gcd


def primitive(t: tuple[int, ...], S: int) -> bool:
    s = set(t)
    for p in range(1, S):
        if S % p == 0 and all(((x + p) % S) in s for x in s):
            return False
    return True


def run(smax: int, cmax: int) -> None:
    for S in range(3, smax + 1):
        for K in range(1, S):
            if not (3**K < 2**S < 4**K):
                continue
            D = 2**S - 3**K
            best = None
            cnt = 0
            for rest in combinations(range(1, S), K - 1):
                t = (0,) + rest
                R = sum(3 ** (K - 1 - i) * 2 ** ti for i, ti in enumerate(t))
                c = D // gcd(D, R)
                if c > cmax:
                    continue
                if not primitive(t, S):
                    continue
                cnt += 1
                if best is None or c < best[0]:
                    best = (c, t)
            print(S, K, D, best[0] if best else f">{cmax}", cnt, best[1] if best else "")


if __name__ == "__main__":
    run(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1000)
