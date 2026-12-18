#!/usr/bin/env python3
"""fullrule.py (Dingus133): the failing list of the tower-21 class with EVERY clock 0..h+54 tested (not only h+4+s, s >= 0).

For each cell h the class fixes k mod 2^(h+50); clock t cashes on the whole class iff run(t) = (x, y) has K*x <= 10+144c and
K*y <= 144*2^(h+50) (the Lean-faithful test of step_of_lower). Prints the first cashing clock per cell and the two failing lists.
Also prints, per cell, bits = log2(K*value/B) at clock h+4 and at the forced minimum (clock h+3 for even h).
Usage: fullrule.py [HMIN HMAX]   stdlib, a few seconds.
"""
import sys
from math import log2
R = 491007206725627; K = 196609; M50 = 1 << 50
def run_all(n, a, d):
    res = []
    for t in range(n + 1):
        res.append((a, d))
        if t == n: break
        assert d % 2 == 0
        if a % 2 == 0: a, d = a // 2, d // 2
        else: a, d = (3 * a + 1) // 2, 3 * (d // 2)
    return res
lo = int(sys.argv[1]) if len(sys.argv) > 1 else 20
hi = int(sys.argv[2]) if len(sys.argv) > 2 else 130
fail_old, fail_new, moved = [], [], []
for h in range(lo, hi + 1):
    inv = pow(pow(3, h - 19), -1, M50); wr = inv * R % M50
    NM = 1 << (h + 50); c = ((1 << h) * wr - 17) * pow(243, -1, NM) % NM
    a0, d0 = 10 + 144 * c, 144 * NM
    res = run_all(h + 54, a0, d0)
    cash = [t for t, (x, y) in enumerate(res) if K * x <= a0 and K * y <= d0]
    slope = [t for t, (x, y) in enumerate(res) if K * y <= d0]
    assert cash == slope, (h, cash[:3], slope[:3])     # value test = slope test at the least member
    old = [t for t in cash if t >= h + 4]
    if not old: fail_old.append(h)
    if not cash: fail_new.append(h)
    if cash and (not old or cash[0] < old[0]): moved.append((h, cash[0] - (h + 4), old[0] - (h + 4) if old else None))
    if h in (29, 30, 77, 78, 79, 80) or not old:
        fm = h + 3 if h % 2 == 0 else h + 4
        print("h=%3d bits at h+4: %6.3f  at forced min (clock h+%d): %6.3f  min over fixed word: %6.3f  first cashing clock: %s" % (
            h, log2(K * res[h + 4][1] / d0), fm - h, log2(K * res[fm][1] / d0),
            min(log2(K * y / d0) for (x, y) in res[h + 3:]), ("h+4%+d" % (cash[0] - h - 4)) if cash else "none"))
print("failing, clocks >= h+4 only (the earlier rule):", fail_old)
print("failing, every clock 0..h+54              :", fail_new)
print("cells whose first cashing clock is before h+4 (h, s_new, s_old):", moved)
