#!/usr/bin/env python3
"""World game for B = X - 12, X = 2^N m, X = 4 mod 9 (so B = 244 mod 1152, row 224 height 3).
Helper n = 3^c 2^delta X - d  (delta may be negative).  Worlds: (cycle, conserved key).
usage: worlds.py Dmax cap Cmax span"""
import sys, math
from collections import defaultdict, deque
L3 = math.log2(3)
CYC = {1: (1, 1), 5: (2, 3), 17: (7, 11)}   # rep -> (weight on i, weight on c)
memo = {}
def reach(d):
    """steps s, odd steps o for -d to reach a cycle representative (1, 5 or 17)."""
    path = []; x = d
    while x not in (1, 5, 17) and x not in memo:
        path.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x - 1) // 2
        if len(path) > 5000: return None
    if x in (1, 5, 17): r, s, o = x, 0, 0
    else: r, s, o = memo[x]
    for y in reversed(path):
        s += 1; o += y & 1
        if y < 10**7: memo[y] = (r, s, o)
    return (r, s, o)
def key(d, delta, c):
    r, s, o = reach(d)
    wi, wc = CYC[r]
    return (r, wi * (delta - s) + wc * (c + o)), s
def level(c, delta, d):
    """worst-case residueMultiplier/81 of n = 3^c 2^delta X - d, or None if not Bottom / not 1 mod 9."""
    if c >= 2: m9 = (-d) % 9
    else: m9 = ((3 ** c) * pow(2, delta % 6, 9) * 4 - d) % 9
    if m9 != 1: return None
    r128 = (-d) % 128
    if r128 % 32 == 20: row = 224
    elif r128 % 16 == 11: row = 303
    elif r128 % 32 == 18: row = 314
    else: return None
    # n mod 27 options
    if c >= 3: opts = [(-d) % 27]
    elif c >= 1:
        opts = [((3 ** c) * pow(2, delta % 18, 27) * 4 - d) % 27]  # 3^c * (X mod 9) fixed
    else: opts = [(pow(2, delta % 18, 27) * x - d) % 27 for x in (4, 13, 22)]
    worst = 0
    for m27 in opts:
        # CRT n mod 3456
        n = next(z for z in range(r128, 3456, 128) if z % 27 == m27)
        if row == 224: lv = 128 if (n // 288) % 12 == 9 else 81
        elif row == 303: lv = 122 if (n // 144) % 8 == 5 else 81
        else: lv = 3 * (128 if (3 * (n // 288)) % 12 == 9 else 81)
        worst = max(worst, lv)
    return row, worst
def main():
    Dmax, cap, Cmax, span = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    edges = []
    for d in range(1, Dmax):
        if d % 32 not in (12, 14) and d % 16 != 5: continue
        if reach(d) is None or reach(9 * d + 1) is None: continue
        for c in range(0, Cmax + 1):
            if c >= 2 and d % 9 != 8: break
            hi = math.floor(cap - c * L3)
            for delta in range(hi - span, hi + 1):
                lv = level(c, delta, d)
                if lv is None: continue
                cost = delta + c * L3 + math.log2(lv[1] / 81)
                if cost > cap: continue
                kl, s1 = key(d, delta, c); ku, s2 = key(9 * d + 1, delta, c + 2)
                edges.append((cost, kl, ku, (c, delta, d, lv[0], lv[1], max(s1, s2) - delta)))
    edges.sort()
    print("edges", len(edges), flush=True)
    c0, d0_, dd0 = int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7])
    src, _ = key(dd0, d0_, c0); dst, _ = key(9*dd0+1, d0_, c0 + 2)
    base = d0_ + c0 * L3
    for nm, w in (("src", src), ("dst", dst)):
        tl = [e for e in edges if (e[1] == w or e[2] == w) and e[3][:3] != (c0, d0_, dd0)][:6]
        for cost, kl, ku, info in tl:
            print("   touches", nm, "rel ratio %.4f" % 2 ** (cost - base), kl, ku, info)
    print("src", src, "dst", dst)
    par = {}
    def find(x):
        par.setdefault(x, x)
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    thr = None
    for cost, kl, ku, info in edges:
        if info[:3] == (c0, d0_, dd0): continue
        a, b = find(kl), find(ku)
        if a != b: par[a] = b
        if find(src) == find(dst):
            thr = cost; break
    if thr is None:
        print("NOT CONNECTED up to cap", cap); 
        # report component sizes
        cs = sum(1 for x in par if find(x) == find(src)); cd = sum(1 for x in par if find(x) == find(dst))
        print("component sizes src", cs, "dst", cd); return
    print("minimax cost log2 = %.4f  ratio = %.4f  relative to caller %.4f" % (thr, 2 ** thr, 2 ** (thr - base)))
    adj = defaultdict(list)
    for cost, kl, ku, info in edges:
        if cost > thr + 1e-12 or info[:3] == (c0, d0_, dd0): continue
        adj[kl].append((ku, cost, info)); adj[ku].append((kl, cost, info))
    prev = {src: None}; q = deque([src])
    while q:
        x = q.popleft()
        if x == dst: break
        for y, cost, info in adj[x]:
            if y not in prev: prev[y] = (x, cost, info); q.append(y)
    x = dst; out = []
    while prev[x]:
        p, cost, info = prev[x]; out.append((p, x, cost, info)); x = p
    for p, x, cost, info in reversed(out):
        c, delta, d, row, lv, need = info
        print("  %s -- %s : n = 3^%d*2^(%d)*X - %d  row %d level %d  ratio %.4f (eff %.4f)  needs N >= %d" % (p, x, c, delta, d, row, lv, 3**c * 2.0**delta, 2**cost, need))
main()
