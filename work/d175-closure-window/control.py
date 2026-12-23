#!/usr/bin/env python3 -I
"""Dingus175, 23 Dec 2026. Stdlib only. Control for the one-candidate closure (see closure.py).
[3b] scan the last gap g up to GMAX for every member with c<=3, n<=9: G = gcd(N_b, 2^S - 3^K) > 9^n - 8^n.
[3c] m = 1 witnesses for larger n: discrete log of 3^K to base 2 modulo N_b (baby-step giant-step), so that
     N_b | 2^S - 3^K and 1 lies on an integer cycle of 3x+d, d = (2^S - 3^K)/N_b, with the member's word."""
from __future__ import annotations
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd, isqrt, log2
from closure import word_s, N_of, R_of, follow

def replay(m: int, d: int, S: int, K: int) -> bool:
    y = m; odd = 0
    for _ in range(S):
        if y & 1:
            y = (3 * y + d) // 2; odd += 1
        else:
            y //= 2
    return y == m and odd == K

def sec3b(gmax: int) -> None:
    per: dict[int, list[tuple[float, int, int, int, int, int, int, int, str]]] = {}
    for c in range(0, 4):
        for n in range(1, 10):
            Rmax = 9 ** n - 8 ** n
            for r in (1, 2):
                K = 2 * c + 2 * n + 1 + r
                p3 = 3 ** K
                for mask in range(1 << n):
                    b = [(mask >> k) & 1 for k in range(n)]
                    s = word_s(K, c, b)
                    N = N_of(s, K)
                    tgt = p3 % N
                    S = s[-1] + 3
                    t = pow(2, S, N)
                    for g in range(3, gmax + 1):
                        G = gcd(N, t - tgt)
                        if G > Rmax and (1 << S) > p3:
                            D = (1 << S) - p3
                            if D // G > 1:
                                per.setdefault(n, []).append((log2(D // G), c, r, g, S, K, N // G, G, "".join(map(str, b))))
                        t = 2 * t % N; S += 1
    print(f"[3b] c<=3, n<=9, 3<=g<={gmax}: members with G = gcd(N_b,Delta) > 9^n-8^n and d = Delta/G > 1")
    print("     columns: n | witnesses | nonconstant b | smallest log2 d: (log2 d, c, r, g, S, K, m, G, b) | replay")
    for n in sorted(per):
        ws = sorted(per[n]); nc = [w for w in ws if len(set(w[8])) > 1]
        for lab, w in (("any b", ws[0]),) + ((("nonconst", nc[0]),) if nc else ()):
            _, c, r, g, S, K, m, G, bs = w
            d = ((1 << S) - 3 ** K) // G
            f, bb, _x = follow(m, c, n, d)
            ok = replay(m, d, S, K) and f == n and "".join(map(str, bb)) == bs and R_of(list(map(int, bs))) < G
            print(f"     n={n} | {len(ws)} | {len(nc)} | {lab}: ({w[0]:.1f}, c={c}, r={r}, g={g}, S={S}, K={K}, m={m}, G={G}, b={bs})"
                  f"{' d=' + str(d) if d < 10**12 else ''} | replayed {ok}")

def bsgs(base: int, target: int, N: int, bound: int) -> int | None:
    """Smallest x in [0, bound) with base^x = target (mod N), or None."""
    mm = isqrt(bound) + 1
    table = {}; e = 1
    for j in range(mm):
        table.setdefault(e, j); e = e * base % N
    f = pow(base, -mm, N); y = target
    for i in range(mm + 1):
        if y in table:
            return i * mm + table[y]
        y = y * f % N
    return None

def sec3c(ns: list[int], tries: int) -> None:
    rng = random.Random(175)
    print("[3c] m = 1 witnesses: N_b | 2^S - 3^K (so w_b is the word of the 3x+d cycle through 1, d = (2^S-3^K)/N_b)")
    for n in ns:
        found = 0
        for _ in range(tries):
            c = rng.randint(0, 2); r = rng.choice((1, 2))
            b = [rng.randint(0, 1) for _ in range(n)]
            K = 2 * c + 2 * n + 1 + r
            s = word_s(K, c, b); N = N_of(s, K)
            x = bsgs(2, pow(3, K, N), N, N)
            if x is None:
                continue
            o = bsgs(2, pow(2, -1, N), N, N)
            assert o is not None
            o += 1
            S = x
            while S < s[-1] + 3 or (S < 4 * K and (1 << S) <= 3 ** K):
                S += o
            assert pow(2, S, N) == pow(3, K, N) and pow(2, o, N) == 1
            assert R_of(b) < N and N > 9 ** n - 8 ** n
            found += 1
            if found <= 2:
                print(f"     n={n} c={c} r={r} K={K} b={''.join(map(str, b))} N_b={N} S={S} (ord_N(2)={o}), log2 d ~ {S - log2(N):.0f}")
        print(f"     n={n}: {found}/{tries} random members have such an S")

if __name__ == "__main__":
    which = sys.argv[1]
    if which == "3b":
        sec3b(int(sys.argv[2]))
    else:
        sec3c([int(x) for x in sys.argv[2].split(",")], int(sys.argv[3]))
