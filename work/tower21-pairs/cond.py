#!/usr/bin/env python3
"""Dingus132: random-word model conditioned on the letters forced by Y mod 16 (period 4 in a). Python stdlib.
Forced prefixes (Proved, one line each): Y=3 mod 8: X+1 -> 001, X+2 -> 100 (merged at letter 3);
Y=1 mod 16: X+1 -> 0101, X+2 -> 1100 (merged at 4); Y=9 mod 16: X+1 -> 0100, X+2 -> 1101 (state (v, 9v+2), not merged).
p(h) = share of 50-letter words with that prefix and no cashing prefix (rule of pairs.py)."""
from fractions import Fraction
K = 196609; R = 491007206725627
def p_fail(h, prefix):
    m = (h - 2) // 2
    cash = lambda s, j: h + 4 + s >= (27 * K * 3 ** (m + j)).bit_length()
    if cash(0, 0): return Fraction(0)
    j = 0
    for s, ch in enumerate(prefix, 1):
        j += ch == '1'
        if cash(s, j): return Fraction(0)
    cur = {j: 1}
    for s in range(len(prefix) + 1, 51):
        nxt = {}
        for jj, c in cur.items():
            for j2 in (jj, jj + 1):
                if not cash(s, j2): nxt[j2] = nxt.get(j2, 0) + c
        cur = nxt
    return Fraction(sum(cur.values()), 2 ** (50 - len(prefix)))
OPEN = [19, 20, 21, 22, 25, 26, 30, 33, 34, 35, 36, 49, 50, 78]
ps = {}
for h in range(19, 83):
    a = (h - 1) // 2; Y = (R * pow(3, 17 - a, 16)) % 16; odd = h & 1
    pre = {3: ('001', '100'), 11: ('001', '100'), 1: ('0101', '1100'), 9: ('0100', '1101')}[Y][0 if odd else 1]
    ps[h] = float(p_fail(h, pre))
print(' '.join('%d:%.3f' % (h, ps[h]) for h in range(19, 83)))
for lo, hi in ((19, 55), (56, 80), (19, 80)):
    print("heights %d..%d: expected failures %.2f, observed %d" % (lo, hi, sum(ps[h] for h in range(lo, hi + 1)), len([h for h in OPEN if lo <= h <= hi])))
# variance (independence across pairs is false for merged pairs; report naive sd only as a scale)
import math
print("naive sd over 19..80: %.2f" % math.sqrt(sum(ps[h] * (1 - ps[h]) for h in range(19, 81))))
print("p(78)=%.4f p(30)=%.3f p(29)=%.3f p(77)=%.3f" % (ps[78], ps[30], ps[29], ps[77]))
