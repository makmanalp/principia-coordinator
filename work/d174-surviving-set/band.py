#!/usr/bin/env python3 -I
"""Dingus174, 23 Dec 2026. Stdlib only. The a=1/2 delayed-jump family (Prop C / Theorem S of n-d0ae4bd635)
as a 9/8 band system.  Sections: (1) normal form N_b = N_0 - U*R_b; (2) exhaustive small pairs: Delta | N_b
iff R_b = tau (mod Delta), impostor orbits follow the band in their own world; (3) min E_n by best-first
search, worlds d and the negative side; (4) deep impostors: members with gcd(N_b, Delta) >= P."""
from __future__ import annotations
import heapq, random, sys
from math import gcd, log2

def base_s(S: int, K: int, c: int) -> list[int]:
    return [j + max(0, (j - 2 * c) // 2) for j in range(K)]

def jumps(K: int, c: int) -> list[int]:
    return [2 * c + 2 * k for k in range(1, K) if 2 * c + 2 * k <= K - 2]

def word_s(S: int, K: int, c: int, b: list[int]) -> list[int]:
    s = base_s(S, K, c)
    for k, j in enumerate(jumps(K, c)):
        if b[k]:
            s[j] -= 1
    assert all(s[i] < s[i + 1] for i in range(K - 1)) and S - s[-1] >= 3, "not a Prop C shape"
    return s

def N_of(s: list[int], K: int) -> int:
    return sum(3 ** (K - 1 - j) * (1 << sj) for j, sj in enumerate(s))

def normal_form(S: int, K: int, c: int) -> tuple[int, int, int]:
    """(N_0, U, n) with N_b = N_0 - U * sum_k b_k 8^(k-1) 9^(n-k), k = 1..n."""
    n = len(jumps(K, c))
    N0 = N_of(base_s(S, K, c), K)
    U = 3 ** (K - 1 - 2 * c - 2 * n) * 2 ** (2 * c + 2)
    return N0, U, n

def R_of(b: list[int]) -> int:
    n = len(b)
    return sum(8 ** k * 9 ** (n - 1 - k) for k in range(n) if b[k])

def sec1() -> None:
    rng = random.Random(174)
    tot = 0
    for (S, K) in [(8, 5), (27, 17), (46, 29), (65, 41), (149, 94), (485, 306), (1539, 971)]:
        for c in range(0, 6):
            N0, U, n = normal_form(S, K, c)
            if n < 1 or S - base_s(S, K, c)[-1] < 3:
                continue
            for _ in range(40):
                b = [rng.randint(0, 1) for _ in range(n)]
                assert N_of(word_s(S, K, c, b), K) == N0 - U * R_of(b)
                tot += 1
    print(f"[1] normal form N_b = N_0 - U*R_b: {tot} random members, 7 pairs, c<6: all exact")

def orbit_word(x: int, d: int, S: int) -> tuple[list[int], int]:
    w = []
    for _ in range(S):
        if x & 1:
            w.append(1); x = (3 * x + d) // 2
        else:
            w.append(0); x //= 2
    return w, x

def sec2() -> None:
    tot = cyc = mut = 0; worst = 0.0
    for (S, K) in [(8, 5), (11, 6), (13, 8), (16, 10), (19, 11), (21, 13), (24, 15), (27, 17), (30, 18), (35, 22)]:
        D = (1 << S) - 3 ** K
        if D <= 0:
            continue
        for c in range(0, K):
            N0, U, n = normal_form(S, K, c)
            if n < 1 or S - base_s(S, K, c)[-1] < 3:
                continue
            tau = N0 * pow(U, -1, D) % D
            for mask in range(1 << n):
                b = [(mask >> k) & 1 for k in range(n)]
                s = word_s(S, K, c, b)
                N = N_of(s, K)
                assert (N % D == 0) == (R_of(b) % D == tau)
                tot += 1
                dw = D // gcd(D, N)
                x0 = N // gcd(D, N)           # integer cycle element of 3x+dw
                w, back = orbit_word(x0, dw, S)
                assert back == x0 and sum(w) == K
                # band test in world dw: element after the first run (2c+1 odd steps of gap 1)
                x = x0
                for _ in range(2 * c + 1):
                    assert x & 1; x = (3 * x + dw) // 2
                mut += (9 * x + (5 if x % 8 == dw % 8 else 7) * dw) % 8 != 0   # broken input: constants swapped
                for k in range(n):
                    r = x % 8
                    assert r in (dw % 8, 3 * dw % 8), "band residue"
                    x = (9 * x + (7 if r == dw % 8 else 5) * dw) // 8
                if dw == 1:
                    cyc += 1
                elif n >= 3:
                    worst = max(worst, n / log2(x0))
    print(f"[2] exhaustive: {tot} members; Delta|N_b iff R_b=tau mod Delta on all; every impostor follows the "
          f"band in its world; d=1 cycles found: {cyc}; max n/log2(x0) over impostors (n>=3): {worst:.3f}; swapped-constant mutation rejected at the first block on {mut}/{tot}")

def min_E(d: int, nmax: int, budget: int) -> list[int]:
    """min E_n^{(d)} for n = 1.. : least x>0 with x_j mod 8 in {d,3d}, x_{j+1} = (9x_j + 7d or 5d)/8, j<n."""
    r1, r3 = d % 8, 3 * d % 8
    heap = [(0, 0, 0)]  # (rep, depth, x_depth); rep 0 at depth 0 stands for all integers
    out: list[int] = []
    pops = 0
    while heap and pops < budget and len(out) < nmax:
        r, j, xj = heapq.heappop(heap); pops += 1
        if j > len(out) and r > 0:
            out.extend([r] * (j - len(out)))   # first pop at depth j is the minimum at depth j
        p8, p9 = 8 ** j, 9 ** j
        for t in ((r1 - xj) % 8, (r3 - xj) % 8):
            xx = xj + t * p9
            nxt = (9 * xx + (7 if xx % 8 == r1 else 5) * d) // 8
            heapq.heappush(heap, (r + t * p8, j + 1, nxt))
    return out

def sec3() -> None:
    for d, budget in [(1, 2_500_000), (5, 400_000), (7, 400_000), (11, 400_000)]:
        tab = min_E(d, 60, budget)
        print(f"[3] world d={d}: n, log2(min E_n), ratio log2/n")
        print("    " + "  ".join(f"{n}:{log2(v):.1f}:{log2(v)/n:.2f}" for n, v in enumerate(tab, 1) if n % 4 == 0 or n == len(tab)))
        rat = [log2(v) / n for n, v in enumerate(tab, 1) if n >= 8]
        print(f"    n reached {len(tab)}; ratio range for n>=8: {min(rat):.2f}..{max(rat):.2f}; for n>=20: {min(rat[12:]):.2f}..{max(rat[12:]):.2f}")
        if d == 1:
            print("    min E_n (d=1), n=1..%d: %s" % (len(tab), tab[:24]))
            for n, v in enumerate(tab, 1):   # direct replay of each minimum with the plain T map
                x = v
                for _ in range(n):
                    w, x = orbit_word(x, 1, 3)
                    assert w in ([1, 0, 1], [1, 1, 0])
    for x in (-5, -7):
        y = x
        for _ in range(200):
            w, y = orbit_word(y, 1, 3)
            assert w in ([1, 0, 1], [1, 1, 0])
    print("[3] negative side: -5 (110) and -7 (101) stay in the band forever (checked 200 blocks)")

def small_factor(D: int, B: int) -> list[int]:
    sieve = bytearray([1]) * (B + 1)
    ps = []
    for p in range(2, B + 1):
        if sieve[p]:
            if p > 3:
                ps.append(p)
            sieve[p * p::p] = bytearray(len(sieve[p * p::p]))
    return ps

def sec4() -> None:
    B = 3_000_000
    primes = small_factor(0, B)
    rng = random.Random(1741)
    for (S, K) in [(65, 41), (149, 94), (233, 147), (317, 200), (401, 253), (485, 306), (970, 612), (1539, 971)]:
        D = (1 << S) - 3 ** K
        fac = []
        for p in primes:
            if (pow(2, S, p) - pow(3, K, p)) % p == 0:
                e = 0; DD = D
                while DD % p == 0:
                    DD //= p; e += 1
                fac.append((p, e))
        P = 1
        for p, e in fac:
            P *= p ** e
        c = 3
        N0, U, n = normal_form(S, K, c)
        line = f"[4] (S,K)=({S},{K}) Delta {D.bit_length()} bits; prime factors < {B}: {fac}; P = {P} ({log2(P):.1f} bits); n = {n}"
        hA = 21
        hB = max(1, P.bit_length() - hA + 2)
        if P == 1 or n < hA + hB + 4:
            print(line + " ; skipped (family smaller than P)" if P > 1 else line + " ; skipped"); continue
        w = [8 ** k * 9 ** (n - 1 - k) % P for k in range(n)]
        rest = [rng.randint(0, 1) for _ in range(n)]      # random values on the bits outside the tables
        for k in range(hA + hB):
            rest[k] = 0
        tau = (N0 * pow(U, -1, P) - sum(w[k] for k in range(n) if rest[k])) % P
        A = {0: 0}
        cur = 0; g_prev = 0
        for i in range(1, 1 << hA):
            g = i ^ (i >> 1); bit = (g ^ g_prev).bit_length() - 1
            cur = (cur + w[bit]) % P if g >> bit & 1 else (cur - w[bit]) % P
            g_prev = g; A[cur] = g
        hit = None; cur = 0; g_prev = 0
        for i in range(0, 1 << hB):
            if i:
                g = i ^ (i >> 1); bit = (g ^ g_prev).bit_length() - 1
                cur = (cur + w[hA + bit]) % P if g >> bit & 1 else (cur - w[hA + bit]) % P
                g_prev = g
            a = A.get((tau - cur) % P)
            if a is not None:
                hit = (a, g_prev); break
        if hit is None:
            print(line + f" ; no member found mod {P}"); continue
        b = rest[:]
        for k in range(hA):
            b[k] = hit[0] >> k & 1
        for k in range(hB):
            b[hA + k] = hit[1] >> k & 1
        N = N_of(word_s(S, K, c, b), K)
        G = gcd(N, D)
        assert G % P == 0
        print(line + f"\n    member found: gcd(N_b, Delta) = {G} ({log2(G):.1f} bits), world d_w = Delta/gcd has "
              f"{(D // G).bit_length()} bits; b (hex, k=1 lowest) = {sum(v << k for k, v in enumerate(b)):x}")

if __name__ == "__main__":
    which = sys.argv[1:] or ["1", "2", "3", "4"]
    for wsec in which:
        {"1": sec1, "2": sec2, "3": sec3, "4": sec4}[wsec]()
