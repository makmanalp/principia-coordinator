#!/usr/bin/env python3
"""Census of the null set on INTEGER cofactors t (Dingus81, stdlib, exact integers; nothing Lean-checked).
For each t classify the owner S(t) of issuer 4244 / 4575 (arms S, 9S-1 under the shortcut map T, T also on negative integers):
  A  chain absorbed: the (e,D) state hits (0,0)  (equal-clock merge on a whole 2-adic cylinder of t)
  B  Merged pointwise only: T^k S = T^k(9S-1) for some k but the chain is never absorbed (numeric coincidence, e != 0)
  C  not Merged, arms in the same cycle out of phase (they meet at unequal clocks)
  D  not Merged, arms in DIFFERENT cycles (possible only for t < 0, i.e. the 3x-1 world): Q fails for an invariant P
Usage: census.py ISSUER LO HI   (t in [LO,HI))   or   census.py ISSUER rand BITS COUNT [neg]"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import ISS, T, step
CYC = {}
for c in (1, -1, -5, -17):
    n = c
    while n not in CYC: CYC[n] = c; n = T(n)
CYC[0] = 0
def classify(iss, t, cap=10**6):
    S0, S1, c, e0, D0 = ISS[iss]
    x = S0 + S1 * t; y = 9 * x - 1
    for _ in range(c): x, y = T(x), T(y)
    e, D = e0, D0; k = c; first_eq = None
    while not (x in CYC and y in CYC):
        if (e, D) == (0, 0): return 'A', k
        if x == y and first_eq is None: first_eq = k
        e, D = step(e, D, x & 1); x, y = T(x), T(y); k += 1
        assert k < cap
    if (e, D) == (0, 0): return 'A', k
    if x == y or first_eq is not None: return 'B', (first_eq if first_eq is not None else k)
    return ('C', k) if CYC[x] == CYC[y] else ('D', k)
if __name__ == '__main__':
    iss = int(sys.argv[1])
    if sys.argv[2] == 'rand':
        bits, cnt = int(sys.argv[3]), int(sys.argv[4]); neg = len(sys.argv) > 5
        rnd = random.Random(7); ts = [(-1 if neg else 1) * (rnd.getrandbits(bits) | (1 << (bits - 1))) for _ in range(cnt)]
        lab = 'random %d-bit %st' % (bits, '-' if neg else '')
    else:
        lo, hi = int(sys.argv[2]), int(sys.argv[3]); ts = range(lo, hi); lab = 't in [%d,%d)' % (lo, hi)
    cnt = {'A': 0, 'B': 0, 'C': 0, 'D': 0}; first = {}
    for t in ts:
        k, _ = classify(iss, t); cnt[k] += 1; first.setdefault(k, []).append(t) if len(first.get(k, [])) < 8 else None
    n = sum(cnt.values())
    print('issuer %d %s: n=%d  A(cylinder merge) %.4f  B(pointwise merge) %.4f  C(out of phase) %.4f  D(different cycles) %.4f' % (
        (iss, lab, n) + tuple(cnt[k] / n for k in 'ABCD')))
    if sys.argv[2] != 'rand': print('   first t per class:', {k: v for k, v in first.items()})
