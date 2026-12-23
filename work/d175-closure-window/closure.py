#!/usr/bin/env python3 -I
"""Dingus175, 23 Dec 2026. Stdlib only. Closure form of the a=1/2 delayed-jump family (n-a7b4441d80).
[1] one-unknown identity  Delta*q = A_r + 2*3^r*Rbar,  A_r = 2^(S-2c-1) + 4*3^r*9^n - e_r*8^n, e_1=14, e_2=38,
    q = (m+1)/2^(2c+1), Rbar = R of the complemented delay vector, r = K-1-2c-2n in {1,2}.
[2] window census on pairs (S,K) with record-small Lambda: per c the number of candidates q, and the
    candidate's T-orbit (how many blocks it follows, does it close).
[3] control: members that are integer cycles of 3x+d with modulus G = Delta/d > 9^n - 8^n (one candidate
    in that world).  N_b does not depend on the last gap g, so g is scanned.
The word code (independent of the identity) is band.py's, copied here: base_s, N_of."""
from __future__ import annotations
import sys
from math import gcd, log, log2

E = {1: 14, 2: 38}

def shape(K: int, c: int) -> tuple[int, int]:
    n = (K - 2 - 2 * c) // 2
    return n, K - 1 - 2 * c - 2 * n

def word_s(K: int, c: int, b: list[int]) -> list[int]:
    s = [j + max(0, (j - 2 * c) // 2) for j in range(K)]
    for k in range(1, len(b) + 1):
        if b[k - 1]:
            s[2 * c + 2 * k] -= 1
    return s

def N_of(s: list[int], K: int) -> int:
    return sum(3 ** (K - 1 - j) * (1 << sj) for j, sj in enumerate(s))

def R_of(b: list[int]) -> int:
    n = len(b)
    return sum(8 ** k * 9 ** (n - 1 - k) for k in range(n) if b[k])

def A_of(S: int, c: int, n: int, r: int) -> int:
    return (1 << (S - 2 * c - 1)) + 4 * 3 ** r * 9 ** n - E[r] * 8 ** n

def sec1() -> None:
    tot = 0
    for K in range(4, 15):
        for c in range(0, (K - 2) // 2 + 1):
            n, r = shape(K, c)
            if n < 1:
                continue
            for mask in range(1 << n):
                b = [(mask >> k) & 1 for k in range(n)]
                s = word_s(K, c, b)
                N = N_of(s, K)
                for g in (3, 4, 7, 12):
                    S = s[-1] + g
                    D = (1 << S) - 3 ** K
                    Np = A_of(S, c, n, r) + 2 * 3 ** r * R_of([1 - x for x in b])
                    assert N + D == (1 << (2 * c + 1)) * Np, (K, c, b, g)
                    assert N == 3 ** K + (1 << (2 * c + 1)) * (Np - (1 << (S - 2 * c - 1)))
                    tot += 1
    print(f"[1] N_b + Delta = 2^(2c+1) * (A_r + 2*3^r*Rbar): {tot} (K,c,b,g) with K<=14, all b: exact")

def follow(m: int, c: int, n: int, d: int = 1) -> tuple[int, list[int], int]:
    """Run 3x+d from m: 2c+1 odd steps, then blocks 101/110.  Returns (blocks followed, digits, value)."""
    x = m
    for _ in range(2 * c + 1):
        if x % 2 == 0:
            return -1, [], x
        x = (3 * x + d) // 2
    b: list[int] = []
    for _ in range(n):
        if x % 2 == 0:
            break
        y = (3 * x + d) // 2
        if y % 2 == 0:
            z = y // 2
            if z % 2 == 0:
                break
            x = (3 * z + d) // 2; b.append(0)
        else:
            z = (3 * y + d) // 2
            if z % 2:
                break
            x = z // 2; b.append(1)
    return len(b), b, x

def records(kmax: int) -> list[tuple[int, int]]:
    out = []; best = 1.0; p3 = 1
    for K in range(1, kmax + 1):
        p3 *= 3
        S = p3.bit_length()
        lam = S * log(2) - (log(p3 >> max(0, S - 900)) + max(0, S - 900) * log(2))
        if lam < best:
            best = lam; out.append((S, K))
    return out

def sec2(kmax: int) -> None:
    print("[2] pairs with record-small Lambda (Delta>0); per pair: c-range, window, candidates")
    for (S, K) in records(kmax):
        if K < 40:
            continue
        D = (1 << S) - 3 ** K
        M0 = 3 ** K // D
        rows = []; ncand = 0; nwin = 0; first_win = None; best = (-1, 0, 0); cyc = 0; cmaxc = -1
        for c in range(0, (K - 2) // 2):
            n, r = shape(K, c)
            g = S - (K - 1 + max(0, (K - 1 - 2 * c) // 2))
            if n < 1 or g < 3:
                continue
            if (1 << (2 * c + 3)) > 8 * M0 + 2:
                break
            Rmax = 9 ** n - 8 ** n
            A = A_of(S, c, n, r)
            win = Rmax < D
            if win and first_win is None:
                first_win = c
            lo = -(-A // D); hi = (A + 2 * 3 ** r * Rmax) // D
            k = 0
            for q in range(lo, hi + 1):
                Y = D * q - A
                if Y % (2 * 3 ** r):
                    continue
                k += 1; cmaxc = c
                m = (q << (2 * c + 1)) - 1
                f, b, x = follow(m, c, n)
                if f > best[0]:
                    best = (f, c, m)
                if f == n and R_of([1 - t for t in b]) == Y // (2 * 3 ** r):
                    cyc += 1
            ncand += k; nwin += win
            rows.append((c, k, win))
        tail = " ".join(f"{c}:{k}{'*' if w else ''}" for c, k, w in rows if k or w)
        print(f"  (S,K)=({S},{K}) log2(M0)={log2(M0):.1f} c-range 0..{rows[-1][0] if rows else '-'} "
              f"first c with 9^n-8^n<Delta: {first_win}  candidates total {ncand} (c: count, *=window) [{tail[:150]}] "
              f"longest follow {best[0]} blocks (c={best[1]}, m={best[2]}), cycles {cyc}")

def sec3(cmax: int, nmax: int, gmax: int) -> None:
    print("[3] control: members with G = gcd(N_b, Delta) > 9^n - 8^n (one candidate in world d = Delta/G)")
    wit = []
    for c in range(0, cmax + 1):
        for n in range(1, nmax + 1):
            for r in (1, 2):
                K = 2 * c + 2 * n + 1 + r
                Rmax = 9 ** n - 8 ** n
                for mask in range(1 << n):
                    b = [(mask >> k) & 1 for k in range(n)]
                    s = word_s(K, c, b)
                    N = N_of(s, K)
                    for g in range(3, gmax + 1):
                        S = s[-1] + g
                        D = (1 << S) - 3 ** K
                        if D <= 1:
                            continue
                        G = gcd(N, D)
                        if G > Rmax and D // G > 1:
                            d = D // G; m = N // G
                            f, bb, x = follow(m, c, n, d)
                            assert f == n and bb == b, "orbit replay failed"
                            # closure replay with plain 3x+d steps over the whole word
                            y = m; odd = 0
                            for _ in range(S):
                                if y & 1:
                                    y = (3 * y + d) // 2; odd += 1
                                else:
                                    y //= 2
                            assert y == m and odd == K
                            tau = (R_of(b)) % G
                            assert tau == R_of(b)
                            wit.append((d, n, c, r, g, S, K, m, G, "".join(map(str, b))))
    wit.sort()
    print(f"  {len(wit)} witnesses, c<={cmax}, n<={nmax}, g<={gmax}; every one replayed with plain 3x+d steps")
    seen = set(); shown = 0
    print("  smallest d first (d, n, c, r, g, S, K, m, G, b):")
    for w in wit:
        if (w[0], w[1]) in seen:
            continue
        seen.add((w[0], w[1])); shown += 1
        print("   ", w)
        if shown >= 14:
            break
    print("  smallest d for each n:")
    for n in range(1, nmax + 1):
        ws = [w for w in wit if w[1] == n]
        if ws:
            print(f"    n={n}: {len(ws)} witnesses; smallest d: {ws[0]}")
            big = [w for w in ws if w[7] > (1 << (2 * w[2] + 1))]
            if big:
                print(f"         smallest d with m > 2^(2c+1): {big[0]}")

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("1", "all"):
        sec1()
    if which in ("2", "all"):
        sec2(int(sys.argv[2]) if len(sys.argv) > 2 else 2000)
    if which in ("3", "all"):
        sec3(4, 7, 40)
