"""a = 41 only (information for the team covering it): ladder graph extended by the other wall fates
0, -5 cycle, -17 cycle.  Classes: P(s-2i), M(d by half), Z(i), Q5(3i-2s), Q17(11i-7s).  usage: odd5.py CMAX SMAX PMAX"""
import sys
from fractions import Fraction as F
from collections import deque
CM, SM, PM = map(int, sys.argv[1:4])
def fate(p, j, c):
    o = 0
    for _ in range(p):
        if c & 1: c = (3*c+1) >> 1; o += 1
        else: c >>= 1
    i = o-j; s = 0
    b = c - 3**i if i >= 0 else F(c) - F(1, 3**(-i))
    while True:
        if b in (1, -1, 0, -5, -17): return (int(b), i, s, p+s)
        if s >= SM: return None
        if isinstance(b, F):
            if b.numerator & 1: b = (3*b+1)/2; i += 1
            else: b = b/2
            if b.denominator == 1: b = int(b)
        else:
            if b & 1: b = (3*b+1) >> 1; i += 1
            else: b >>= 1
        s += 1
def lab(z, h):
    b, i, s = z[0], z[1], z[2]
    if b == 1: return ('P', s-2*i)
    if b == 0: return ('Z', i)
    if b == -5: return ('Q5', 3*i-2*s)
    if b == -17: return ('Q17', 11*i-7*s)
    d = i-s
    return ('M', d+1 if (d % 2 == 1) == (h == 1) else d)
rmax = F(2**45, 3**24); E = []
for p in range(4, PM+1):
    for j in range(-2, 21):
        r = F(2**p)/F(3)**j
        if r >= rmax or r < F(1, 100): continue
        for base, mod, pmin, row in ((244, 288, 5, 224), (82, 288, 5, 314), (91, 144, 4, 303)):
            if p < pmin: continue
            c = base - mod*((CM+base)//mod)
            while c <= CM:
                lo = fate(p, j, c)
                if lo is not None:
                    up = fate(p, j-2, 9*c-1)
                    if up is not None: E.append((max(lo[2], up[2]), (p, j, c, row, lo, up)))
                c += mod
print(len(E), "helpers with both arms classified")
for h in (1, 3):
    src = ('P', 2); dst = lab((-1, 2, 1), h); best = None
    for vb in range(3, SM+1):
        edges = {}
        for v0, hh in E:
            if v0 > vb: continue
            u, v = lab(hh[4], h), lab(hh[5], h)
            if u != v: edges.setdefault(u, []).append((v, hh)); edges.setdefault(v, []).append((u, hh))
        par = {src: None}; dq = deque([src])
        while dq:
            u = dq.popleft()
            if u == dst: break
            for v, hh in edges.get(u, []):
                if v not in par: par[v] = (u, hh); dq.append(v)
        if dst in par:
            path = []; u = dst
            while par[u] is not None: u, hh = par[u]; path.append(hh)
            if best is None or len(path) < best:
                best = len(path); print(f"half {h}: a = 41, V >= ~{vb}: {len(path)} helpers")
                for hh in path[::-1]: print("    ", hh)
    if best is None:
        def comp(st):
            seen = {st}; dq = deque([st])
            while dq:
                u = dq.popleft()
                for v, hh in edges.get(u, []):
                    if v not in seen: seen.add(v); dq.append(v)
            return seen
        cd = comp(dst); cs = comp(src)
        print(f"half {h}: NO CHAIN. dst component: {sorted(cd)}")
        print("   src component Q17:", sorted(x[1] for x in cs if x[0] == 'Q17'), "Q5:", sorted(x[1] for x in cs if x[0] == 'Q5'), "Z:", sorted(x[1] for x in cs if x[0] == 'Z'))
