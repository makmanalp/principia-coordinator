"""Check the row inequalities of #general c2390a37 (Alfred, three-level exclusion through 2^98), 80-digit Decimal."""
from decimal import Decimal as D, getcontext
getcontext().prec = 90
L2, L3 = D(2).ln(), D(3).ln()

def schedule(pairs, nrows):
    v = {}
    cur = None
    pairs = dict(pairs)
    for r in range(nrows):
        if r in pairs: cur = pairs[r]
        v[r] = cur
    return v

def quads(spec, nrows):
    q = {}
    for lo, hi, a, b, c, d in spec:
        assert c * b - a * d == 1, (lo, hi)
        for r in range(lo, hi + 1): q[r] = (a, b, c, d)
    assert len(q) == nrows
    return q

def run(h, A0, nrows, vpairs, spec, lo_e, hi_e):
    vs = schedule(vpairs, nrows); qs = quads(spec, nrows)
    A = A0; worst = [D(0), D(0)]; As = []
    for r in range(nrows):
        T = A * 2 ** h * 3 ** 18
        W = 2 ** vs[r]
        l = max(-(-1000 * T // 4438), 2 ** lo_e)
        u = min(1000 * T // 4272, 2 ** hi_e)
        a, b, c, d = qs[r]
        thr = D(W) / D(T + W)
        x1 = b * L3 - a * L2 + (D("0.731") * b + 306) / (3 * D(l))
        x2 = c * L2 - d * L3 - D("0.17") * d / (3 * D(u)) + D(306) / (3 * D(l))
        worst[0] = max(worst[0], x1 / thr); worst[1] = max(worst[1], x2 / thr)
        As.append(A)
        A = 4438 * A // 4272
    return worst, As

S1 = [(0, 74, 32800287659563, 20694677410121, 217976794617, 137528045312),
      (75, 180, 1193652440098, 753110839881, 8573543875303, 5409303924479),
      (181, 185, 9767196315401, 6162414764360, 8573543875303, 5409303924479)]
S2 = [(0, 52, 18340740190704, 11571718688839, 8573543875303, 5409303924479),
      (53, 101, 2467426381869737, 1556772719068786, 18340740190704, 11571718688839),
      (102, 208, 83130157078217, 52449289519716, 683381996816440, 431166034846567),
      (209, 233, 1449894150711097, 914781359212850, 683381996816440, 431166034846567),
      (234, 244, 766512153894657, 483615324366283, 2982918458500411, 1882012007945416)]
w1, A1 = run(42, 98, 186, [(0, 39), (17, 40), (50, 41), (91, 42), (127, 43), (155, 44)], S1, 75, 85)
w2, A2 = run(53, 49, 245, [(0, 44), (14, 45), (37, 46), (53, 45), (73, 46), (99, 47), (102, 46), (109, 47), (145, 48),
                           (179, 49), (204, 50), (209, 49), (218, 50)], S2, 85, 98)
print("determinants all 1: ok")
print("list h=42: max ratios fwd %.6f back %.6f  (claimed max < .999479)" % (w1[0], w1[1]))
print("list h=53: max ratios fwd %.6f back %.6f  (claimed max < .996497)" % (w2[0], w2[1]), " last A", A2[-1])
# coverage of m-range by the row intervals
import math
def cover(h, As, lo_e, hi_e):
    ivs = sorted((max(-(-1000 * A * 2**h * 3**18 // 4438), 2**lo_e), min(1000 * A * 2**h * 3**18 // 4272, 2**hi_e)) for A in As)
    gaps = [(ivs[i][1], ivs[i + 1][0]) for i in range(len(ivs) - 1) if ivs[i + 1][0] > ivs[i][1] + 1]
    return ivs[0][0] <= 2**lo_e, ivs[-1][1] >= 2**hi_e, gaps
print("coverage h=42 (start, end, gaps):", cover(42, A1, 75, 85))
print("coverage h=53 (start, end, gaps):", cover(53, A2, 85, 98))
lb = (1 / (2 * math.log(2)) - 4 / 306 - .002) / 4
print("visit lower bound (before -1/(6m)): %.6f > .17" % lb)
