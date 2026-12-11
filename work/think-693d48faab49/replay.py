#!/usr/bin/env python3
"""Exact-integer replay of the bridges found by worlds.py. X = 2^N m.
Each certificate: caller (c,delta,d) and helper list; checks, for many (N,m):
 - every helper is 1 mod 9 and Bottom, with W1(helper) < W1(caller) when strict=True
 - union-find over exact orbit meetings (first N+delta steps of both arms) joins caller's two arms."""
import sys
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def bottom(b): return b % 288 == 244 or b % 144 == 91 or b % 288 == 82
def resmul(b):
    if b % 288 == 244: return 128 if (b // 288) % 12 == 9 else 81
    if b % 144 == 91: return 122 if (b // 144) % 8 == 5 else 81
    if b % 288 == 82: return 3 * (128 if (3 * (b // 288)) % 12 == 9 else 81)
    return 384
def extW(b):   # ThreeExtendedSkipRank.W on Bottom parents (rank b = b there)
    assert bottom(b)
    h = b // 288
    if (b % 288 == 244 and (56 + 72 * h) % 2**19 == 0 and (56 + 72 * h) % 2**27 != 0) or \
       (b % 144 == 91 and (3 * b - 1) % 2**23 == 0) or (b % 288 == 82 and (46 + 162 * h) % 2**22 == 0):
        return 2097152 * b
    if b % 288 == 82 and (46 + 162 * h) % 4 == 0 and (46 + 162 * h) % 8 != 0: return 16384 * b
    return resmul(b) * b
def W1(b):     # ThreeLow224RankWindow.W 1 on Bottom parents
    if b % 288 == 244 and (56 + 72 * (b // 288)) % 2**39 == 0: return 60831 * b
    return 1000 * extW(b)
def val(f, X):
    c, delta, d = f
    num = 3**c * X
    if delta >= 0: return num * 2**delta - d
    assert num % 2**(-delta) == 0
    return num // 2**(-delta) - d
def arm(x, steps):
    out = []
    for _ in range(steps + 1):
        out.append(x); x = T(x)
    return out
def check(name, caller, helpers, strict, Ns, need9):
    bad = 0; tot = 0; worst = 0.0
    for N in Ns:
        for m in list(range(1, 60)) + [10**6 + 7, 3**40 + 2, 2**70 + 1]:
            X = 2**N * m
            if need9 is not None and X % 9 != need9: continue
            B = val(caller, X); tot += 1
            if not (B % 9 == 1 and bottom(B)): bad += 1; print(name, "caller not bottom", N, m); continue
            par = {}
            def find(x):
                par.setdefault(x, x)
                while par[x] != x: par[x] = par[par[x]]; x = par[x]
                return x
            arms = []
            for f in [caller] + helpers:
                n = val(f, X); st = N + f[1] - 2
                if f is not caller:
                    if not (n % 9 == 1 and bottom(n)): bad += 1; print(name, "helper not bottom", f, N, m)
                    if strict and not W1(n) < W1(B): bad += 1; print(name, "not strict", f, N, m)
                    worst = max(worst, W1(n) / W1(B))
                    par[find(("lo", f))] = find(("up", f))
                arms.append((("lo", f), set(arm(n, st)))); arms.append((("up", f), set(arm(9 * n - 1, st))))
            for i in range(len(arms)):
                for j in range(i):
                    if arms[i][1] & arms[j][1]: par[find(arms[i][0])] = find(arms[j][0])
            if find(("lo", caller)) != find(("up", caller)): bad += 1; print(name, "NOT JOINED", N, m)
    print("%-28s instances %d  failures %d  max W1(helper)/W1(caller) %.6f" % (name, tot, bad, worst))
Ns = [60, 61, 64, 75, 100, 812, 999]
B = (0, 0, 12); H1 = (2, 0, 44); H2 = (0, 3, 76)
C1 = (2, 2, 53); C2 = (9, -9, 53); C3 = (4, -2, 206)
G = (2, -1, 53); A1 = (2, -3, 44); A2 = (4, -6, 44); A3 = (10, -12, 44)
check("B <= H1,H2 (ratio 9, 8)", B, [H1, H2], False, Ns, 4)
check("B <= C1,C2,C3 (kelvinleung)", B, [C1, C2, C3], False, Ns, 4)
check("C3 <= A2,A1,G  STRICT W1", C3, [A2, A1, G], True, Ns, None)
check("C2 <= A3,H1,C1 STRICT W1", C2, [A3, H1, C1], True, Ns, None)
