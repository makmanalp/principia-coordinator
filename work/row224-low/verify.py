#!/usr/bin/env python3
"""Independent replay of a tree.py certificate: verify.py cert.json"""
import sys, json
def T(x): return (3*x+1)//2 if x % 2 else x//2
def it(x, k):
    for _ in range(k): x = T(x)
    return x
d = json.load(open(sys.argv[1])); J = d["J"]
share = 0; nh = 0; fails = 0; checks = 0; maxlen = 0
from fractions import Fraction
for c in d["closed"]:
    r, V, ch = c["r"], c["V"], c["chain"]
    share += Fraction(1, 2**V); nh += len(ch); maxlen = max(maxlen, len(ch))
    M = 18 * 2**V
    for m in list(range(12)) + [10**6 + 7, 3**30 + 1, 2**70 + 12345]:
        n = r + M*m
        assert n % 2 == 1
        k, rem = divmod(2**J * n - 56, 72); assert rem == 0
        B = 244 + 288*k; assert B == 20 + 2**(J+2)*n
        A = J + 3 + V
        cur = it(B, A); tgt = it(9*B-1, A)   # values of the two roots at this m
        for (al, a, b) in ch:
            h = al + 2**a * 3**b * m
            ok = h < B and h % 9 == 1 and (h % 288 in (244, 82) or h % 144 == 91)
            # one fixed row for all m
            ok = ok and ((al % 288 in (244, 82) and a >= 5) or (al % 144 == 91 and a >= 4)) and b >= 2
            lo, up = it(h, a), it(9*h-1, a)
            # the run must be uniform: a steps with 2^a | slope (true by construction)
            if cur == lo: cur = up
            elif cur == up: cur = lo
            else: ok = False
            checks += 1
            if not ok: fails += 1
        if cur != tgt: fails += 1
print(f"J={J} classes={len(d['closed'])} helpers={nh} longest={maxlen} share_closed={float(share):.4f} checks={checks} fails={fails}")
