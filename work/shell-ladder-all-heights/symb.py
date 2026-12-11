"""Symbolic (V-independent) classifier for row 314, even height a, far half-shells.
X = 2^V w = 3^Gam n + 1, Gam = a/2+1, w odd, 3^V w = 1 mod 4.
Arm x = 2^p 3^q n + c.  p forced steps on c, then value = alpha X + beta, alpha = 3^i / 2^s; step while V > s.
Ladder points: P(i,s) = 1 + 3^i X/2^s  (class s-2i),  M(i,s) = 3^i X/2^s - 1 (class d=i-s; far half: d odd ~ d+1)."""
from fractions import Fraction as F
import json, sys
from collections import deque
def classify(a, p, q, c, smax=60):
    """returns (cls, steps1, steps2, i, s, sign) or None. needs V >= s (P) / V >= s+1 (M) and V > every s used."""
    Gam = a//2+1; c = F(c); o = 0
    if p < 0: return None
    for _ in range(p):
        if c.denominator % 2 == 0: return None
        if c.numerator % 2: c = (3*c+1)/2; o += 1
        else: c = c/2
    i = q+o-Gam; s = 0; beta = c - F(3)**i; t = 0
    while True:
        if beta == 1: return (('P', s-2*i), p, t, i, s, 1)
        if beta == -1:
            d = i-s
            return (('M', d+1 if d % 2 else d), p, t, i, s, -1)
        if s >= smax: return None
        if beta.numerator % 2: beta = (3*beta+1)/2; i += 1
        else: beta = beta/2
        s += 1; t += 1
def rowof(x):
    if x % 288 == 244: return 224
    if x % 288 == 82: return 314
    if x % 144 == 91: return 303
    return None
def r81_of(a): return 46 * pow(pow(2, a, 81), -1, 81) % 81
def helper_ok(a, p, q, c):
    """V-independent admissibility: integer, one Bottom row, below B, positive, for every odd n = r81 mod 81"""
    if p < 5 or q < -2: return None
    r = r81_of(a); r = r if r % 2 else r+81
    x = F(2)**p*F(3)**q*r + F(c)
    if x.denominator != 1 or x <= 0: return None
    row = rowof(int(x))
    if row is None: return None
    mu = F(2)**p*F(3)**q; top = F(2**(a+4), 9)
    if not (mu < top or (mu == top and F(c) < F(2, 9))): return None
    B = (F(2**(a+4))*r+2)/9
    if not x < B: return None
    return row
def prep(a, cands):
    E = []
    for (p, q, c) in cands:
        row = helper_ok(a, p, q, c)
        if row is None: continue
        lo = classify(a, p, q, F(c)); up = classify(a, p, q+2, 9*F(c)-1)
        if lo is None or up is None or lo[0] == up[0]: continue
        E.append((max(lo[4], up[4]), (p, q, c, row, lo, up)))
    return E
def solve(E, vbound):
    edges = {}
    for v0, h in E:
        if v0 > vbound: continue
        edges.setdefault(h[4][0], []).append((h[5][0], h))
        edges.setdefault(h[5][0], []).append((h[4][0], h))
    src = ('P', 2); dst = ('M', 0)
    par = {src: None}; dq = deque([src])
    while dq:
        u = dq.popleft()
        if u == dst: break
        for v, h in edges.get(u, []):
            if v not in par: par[v] = (u, h); dq.append(v)
    if dst not in par: return None, len(edges)
    path = []; u = dst
    while par[u] is not None: u, h = par[u]; path.append(h)
    return path[::-1], len(edges)
if __name__ == '__main__':
    a = int(sys.argv[1])
    cands = [(p, q, c) for p, q, c, k in json.load(open(f"cand_{a}.json"))]
    best = None; E = prep(a, cands); print(f'a={a}: {len(cands)} candidates, {len(E)} V-independent ladder edges')
    for vb in range(4, 61):
        path, ne = solve(E, vb)
        if path is not None and (best is None or len(path) < len(best[1])):
            best = (vb, path)
            print(f"a={a} V0<={vb}: {len(path)} helpers")
            for (p, q, c, row, lo, up) in path:
                print(f"   row {row}: x = 2^{p} 3^{q} n + {c}   x~{lo[0]} P/M({lo[3]},{lo[4]}) steps {lo[1]}+{lo[2]};  9x-1~{up[0]} ({up[3]},{up[4]}) steps {up[1]}+{up[2]}")
    if best is None: print(f"a={a}: no V-independent chain among {len(cands)} candidates")
