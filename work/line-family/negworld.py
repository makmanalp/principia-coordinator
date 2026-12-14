#!/usr/bin/env python3 -I
"""R5: the 119 leaves at NEGATIVE n (3x+1 on negative integers = the 3x-1 world on positives).
Every chain identity is replayed as an identity of integers; the cycle fates of the two arms are compared."""
import sys, json
from collections import Counter
L = json.load(open(sys.argv[1])); N = int(sys.argv[2])
B0 = 3512105790603346; S = 2 ** 32 * 3 ** 13
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def Tk(x, k):
    for _ in range(k): x = T(x)
    return x
C5 = {-5, -7, -10}; C17 = {-17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34}
def fate(x):
    assert x < 0
    while True:
        if x == -1: return -1
        if x in C5: return -5
        if x in C17: return -17
        x = T(x)
ok = bad = 0; diff = 0; firstbad = []; fates = Counter()
for n in range(-1, -N - 1, -1):
    x = next(x for x in L if (n - x["r"]) % x["m"] == 0); t = (n - x["r"]) // x["m"]
    b = B0 + S * n; cur = Tk(b, 32); good = True; fa = fate(b); fb = fate(9 * b - 1); fates[(fa, fb)] += 1
    brk = None
    for h in x["hops"]:
        c = int(h["form"][0]) + int(h["form"][1]) * t
        a_in, a_out = (9 * c - 1, c) if h["back"] else (c, 9 * c - 1)
        if Tk(a_in, h["k"]) != cur: good = False
        if brk is None and fate(c) != fate(9 * c - 1): brk = (h["kind"], h["src"], c)
        cur = Tk(a_out, h["k"])
    if cur != Tk(9 * b - 1, 32): good = False
    ok += good; bad += not good
    if fa != fb:
        diff += 1
        assert brk is not None, "arms differ but every helper has Q: impossible"
        if len(firstbad) < 3: firstbad.append((n, fa, fb) + brk)
print("negative n checked", N, "chain identities hold", ok, "fail", bad)
print("arm fates (lower, upper) -> count", sorted(fates.items()))
print("n with different fates", diff, "; each has a helper with Q false; first:", firstbad)
