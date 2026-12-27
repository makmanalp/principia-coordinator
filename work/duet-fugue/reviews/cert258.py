"""Replay of n-1cbce977e5 §5 (two-level 2.58) in floating point. Own script from the note's formulas."""
from math import log, exp
from itertools import product
beta = log(3) / log(2)
L = {2: log(2), 3: log(3)}
a = {2: .784 * log(2), 3: .741 * log(3)}
b = {2: 1.0, 3: 2 * log(2)}
ps = {2: 1 / 2, 3: 2 / 3}
mq = {2: 2 * beta - 3, 3: 2 - beta}
ell = .99999

def E(q, z):
    if q == 2:
        return (1 + 2 * z * z) ** 3 + 2 * (2 * z + z * z) ** 3
    return (1 + 6 * z * z) ** 3 + 2 * (5 * z * z) ** 3 + 2 * (2 * z + 4 * z * z) ** 3 + 4 * (2 * z + 3 * z * z) ** 3

def T(i, q, v, t, z):
    w = 1 - i / 1000
    y = (v * b[q] - t * ell * a[q]) / w
    return v * (L[q] - b[q] * ps[q]) + w / 6 * (2 * log(1 + q * (q - 1) * exp(3 * y) / z ** 3) + log(E(q, z)))

def Tinf(i, q, v, t):
    lo, hi = 1e-4, 3.0
    for _ in range(200):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if T(i, q, v, t, m1) < T(i, q, v, t, m2): hi = m2
        else: lo = m1
    return T(i, q, v, t, (lo + hi) / 2)

# correlation identity check on single tiles (q=2 on Z/3, q=3 on Z/9 with support {0,±2,±3,±4})
def corr_sum(mod, supp, z):
    g = {x % mod: (1 if x == 0 else z) for x in supp}
    tot = 0
    for v in range(mod):
        C = sum(g.get(x, 0) * g.get((x + v) % mod, 0) for x in range(mod))
        tot += C ** 3
    return tot
for z in (.1, .37, .9):
    assert abs(corr_sum(3, [0, 1, -1], z) - E(2, z)) < 1e-12
    assert abs(corr_sum(9, [0, 2, -2, 3, -3, 5, -5], z) - E(3, z)) < 1e-12
print('E_q correlation identities: ok')

t3 = [(610,259,585,442,3075858,4215027),(630,239,548,402,2725937,3648829),(650,219,510,363,2384264,3100233),
(670,199,471,325,2052748,2574199),(690,179,432,287,1733830,2077340),(710,159,392,251,1430605,1618253),
(730,139,353,216,1146880,1207317),(750,119,312,182,887142,855521),(770,99,272,150,656248,571689),
(790,79,232,120,458724,358578),(810,59,192,91,297572,210072),(830,39,152,64,172861,112221),(840,29,132,52,123135,76896)]
last3 = (840,0,119,45,53363,19246)
worst = 0
for (i, v, z2, z3, c2, c3) in t3 + [last3]:
    for q, z, c in ((2, z2, c2), (3, z3, c3)):
        val = 1e7 * T(i, q, v / 1000, 1, z / 1000)
        worst = max(worst, val - c)
        assert val <= c, (i, q, val, c)
print('§3 table entries hold; max (computed - stated) =', round(worst, 3), '(negative = stated is an upper bound)')
for q in (2, 3):
    rows = [(r[0], r[4 if q == 2 else 5] / 1e7) for r in t3]
    s = 0.0; strue = 0.0
    for i in range(610, 840):
        for k in range(len(rows) - 1):
            if rows[k][0] <= i < rows[k + 1][0]:
                i0, T0 = rows[k]; i1, T1 = rows[k + 1]
                s += T0 + (T1 - T0) * (i - i0) / (i1 - i0)
        strue += Tinf(i, q, (869 - i) / 1000, 1)
    lastv = (last3[4] if q == 2 else last3[5]) / 1e7
    tot = .610 * L[q] + (s + 30 * lastv) / 260
    tot_true = .610 * L[q] + (strue + 30 * Tinf(840, q, 0, 1)) / 260
    print(f'§3 q={q}: interpolated bound {tot:.7f} (note {".5430211" if q==2 else ".8129632"}), with exact inf {tot_true:.7f}, a_q {a[q]:.7f}, ok {tot < a[q]}')

# whole family
t4 = [(630,259,569,423,2091575),(650,235,526,379,1778995),(670,214,486,338,1494463),(690,199,451,304,1253149),
(710,188,418,273,1043352),(730,184,391,247,876838),(750,185,367,225,741486),(762,189,354,213,677915)]
last4 = (762,0,351,221,499876)
def Tcomb(i, v, t, z2, z3):
    return mq[2] * T(i, 2, v, t, z2) + mq[3] * T(i, 3, v, t, z3)
for (i, v, z2, z3, c) in t4:
    val = 1e7 * Tcomb(i, v / 1000, 1, z2 / 1000, z3 / 1000)
    assert val <= c, (i, val, c)
val = 1e7 * Tcomb(762, 0, .66, .351, .221); assert val <= last4[4], val
print('§5 whole-family table entries hold (last row at t=.66:', round(val, 1), '<=', last4[4], ')')
Lc = sum(mq[q] * L[q] for q in (2, 3)); R = sum(mq[q] * a[q] for q in (2, 3)); c = log(3) / (2.58 * 1.000001)
print(f'L={Lc:.7f} (<=.5737484), R={R:.7f} (<=.4302122), c={c:.7f} (>=.4258182)')
import math
Lu, Ru, cl = .5737484, .4302122, .4258182
F = .630 * Lu
F = math.ceil(F * 1e10) / 1e10
ends = []
for i in range(630, 762):
    for k in range(len(t4) - 1):
        if t4[k][0] <= i < t4[k + 1][0]:
            i0, v0, _, _, T0 = t4[k]; i1, v1, _, _, T1 = t4[k + 1]
            fr = (i - i0) / (i1 - i0)
            v = (v0 + (v1 - v0) * fr) / 1000; Tv = (T0 + (T1 - T0) * fr) / 1e7
    F = F + (F + Ru - 2 * cl + Tv) / (1000 * v)
    F = math.ceil(F * 1e10) / 1e10
    if i + 1 in (650, 670, 690, 710, 730, 750, 762): ends.append(F)
print('recursion endpoints:', ['%.10f' % e for e in ends])
t = .66
br = t * Ru + last4[4] / 1e7 - (1 - .630 * (1 - t)) * cl
print(f'final bracket at t=.66 (table value): {br:.11f} (note <= -.00068028956); c - F762 = {cl - ends[-1]:.10f}')
