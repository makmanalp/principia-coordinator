#!/usr/bin/env python3
"""Dingus27 round 2: charge law on landed/posted payments (exact integers).
(1) three-gate leaf of n-e1d91dfd0a: b_j = 1234+663552j, H1=(8192b-524)/9, H2=98304b+724, H3=(131072b+4732)/3,
    path b ~ H1 -> 9H1-1 ~ 9H2-1 -> H2 ~ 9H3-1 -> H3 ~ 9b-1, i.e. eps = (+1,-1,-1).
(2) the 2-cycle edges b_j <-> c_j = 3b_j-2 (single gates)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from zz_real import T, D
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n
J = int(sys.argv[1]); ok = 0; s1 = set(); s2 = set()
for j in range(J):
    b = 1234 + 663552 * j
    H1, r1 = divmod(8192 * b - 524, 9); H2 = 98304 * b + 724; H3, r3 = divmod(131072 * b + 4732, 3)
    assert r1 == 0 and r3 == 0
    assert Tk(b, 13) == Tk(H1, 26) == 992 + 531441 * j
    assert Tk(9 * H1 - 1, 26) == Tk(9 * H2 - 1, 28) == 80054 + 43046721 * j
    assert Tk(H2, 28) == Tk(9 * H3 - 1, 30) == 26686 + 14348907 * j
    assert Tk(H3, 30) == Tk(9 * b - 1, 13) == 26689 + 14348907 * j
    assert D(b) == D(H1) - D(H2) - D(H3), (j, D(b), D(H1), D(H2), D(H3))
    ok += 1
    c = 3 * b - 2
    s1.add(D(b) - D(c)); s2.add(D(b) + D(c))
print("three-gate leaf: identities and D(b) = D(H1) - D(H2) - D(H3) hold for all j <", J, "(%d cases)" % ok)
print("2-cycle b<->c=3b-2: D(b)-D(c) values", sorted(s1)[:6], " D(b)+D(c) values", sorted(s2)[:6])
print("sample charges j=0..5:", [(D(1234 + 663552 * j), D(3 * (1234 + 663552 * j) - 2)) for j in range(6)])
