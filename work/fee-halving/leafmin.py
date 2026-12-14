#!/usr/bin/env python3
"""Exact per-leaf floor (integers only, finite enumeration).  For every leaf of the four tables, list ALL
possible first hops (entering from the buyer's lower endpoint) and ALL possible last hops (leaving to its
upper endpoint) with slope ratio <= 2^CAP, for any hop word, either arm, any helper in the target class.
A hop of ratio rho = 2^m 3^(e3-h-D) needs e3 >= h, so m <= CAP + D*log2(3): the search is complete.
usage: leafmin.py HALF.lean LINECHAIN.lean CAP"""
import sys, os, math, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from control import tables
from stages import leaves, T, endpoint, upper
L3 = math.log2(3)
def ep(c, K):
    o = 0
    for _ in range(K): o += c & 1; c = T(c)
    return c, o
def minhop(lam, e, D, arms, cap):
    """least log2 ratio over backward words from label lam + 3^e t reaching an arm base (x0 mod 3^h)."""
    best = None; stack = [(lam, 0, e)]
    hmin = min(h for _, h in arms)
    while stack:
        c, m, e3 = stack.pop()
        for (x0, h) in arms:
            if e3 >= h and (c - x0) % 3 ** h == 0:
                lg = m + (e3 - h - D) * L3
                if lg <= cap + 1e-9 and (best is None or lg < best): best = lg
        if m + 1 + (hmin - hmin - D) * L3 > cap: continue      # even with e3 = h the ratio is 2^(m+1) 3^-D
        stack.append((2 * c, m + 1, e3))
        if e3 - 1 >= hmin and (2 * c - 1) % 3 == 0: stack.append(((2 * c - 1) // 3, m + 1, e3 - 1))
    return best
tabs = tables(sys.argv[1], sys.argv[2]); CAP = float(sys.argv[3]); out = []
for (name, clock, M, init, target, fb, tree) in tabs:
    x0, od = ep(target, clock); x1, od1 = ep(9 * target - 1, clock); arms = [(x0, 2 + od), (x1, 4 + od1)]
    n = 0; cnt = {b: [0, 0, 0] for b in (0, 1, 2, 4, 8)}; none_first = none_last = 0; worst = (-1, None)
    for (fc, fs, depth, addr, hops) in leaves(tree, init, M):
        n += 1
        lam, sl = endpoint(fc, fs, clock); lam2, sl2 = endpoint(*upper(fc, fs), clock)
        e = round(math.log(sl, 3)); e2 = round(math.log(sl2, 3)); assert 3 ** e == sl and 3 ** e2 == sl2
        f = minhop(lam, e, depth, arms, CAP); l = minhop(lam2, e2, depth, arms, CAP)
        none_first += f is None; none_last += l is None
        fl = max(CAP + 1 if f is None else f, CAP + 1 if l is None else l)
        for b in cnt:
            cnt[b][0] += f is not None and f <= b; cnt[b][1] += l is not None and l <= b; cnt[b][2] += fl <= b
        # the actual chain must be consistent with the floor
        s0 = math.log2(hops[0][1] / fs); s1 = math.log2(hops[-1][1] / fs)
        assert (f is not None and f <= s0 + 1e-6) or s0 > CAP, (name, addr, f, s0)
        assert (l is not None and l <= s1 + 1e-6) or s1 > CAP, (name, addr, l, s1)
        if fl > worst[0]: worst = (fl, (addr, fc))
    r = dict(stage=name, leaves=n, cap=CAP, leaves_with_first_hop_le={b: v[0] for b, v in cnt.items()},
             leaves_with_last_hop_le={b: v[1] for b, v in cnt.items()}, leaves_with_both_le={b: v[2] for b, v in cnt.items()},
             no_first_hop_below_cap=none_first, no_last_hop_below_cap=none_last, a_witness_leaf=worst[1])
    out.append(r); print(json.dumps(r))
json.dump(out, open(os.path.dirname(os.path.abspath(__file__)) + "/leafmin.json", "w"), indent=1)
