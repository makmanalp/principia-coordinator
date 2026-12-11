"""Height-independent helpers for row 314, even a: x = 2^p (X-1)/3^j + c with X = 3^Gam n + 1 = 2^V w (Gam = a/2+1),
i.e. x = 2^p 3^(Gam-j) n + c.  The ladder landing of both arms does not depend on a.  BFS P(class 2) -> M(class 0).
usage: xsearch.py CMAX VMAXBOUND A0BOUND"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from collections import deque
import symb
CM, VB, AB = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
AREF = 200   # classify at a reference height; result is a-independent (i = o - j)
def a0_of(p, j, c):
    a = max(2*j+2, 2)
    if a % 2: a += 1
    while a <= 400:
        G = a//2+1
        if G-j >= 2:
            sl = 2**p*3**(G-j)
            if sl + c > 0 and 2**(a+4) - 9*sl > 0 and 2**(a+4) - 9*sl >= 9*c - 1: return a
        a += 2
    return None
E = []
for p in range(4, 26):
    for j in range(-2, 16):
        cs = []
        for base, mod, pmin in ((244, 288, 5), (82, 288, 5), (91, 144, 4)):
            if p < pmin: continue
            c = base - mod*((CM+base)//mod)
            while c <= CM: cs.append((c, {244: 224, 82: 314, 91: 303}[base])); c += mod
        for c, row in cs:
            if row == 303 and c % 288 in (244, 82): continue
            lo = symb.classify(AREF, p, AREF//2+1-j, F(c), VB)
            if lo is None: continue
            up = symb.classify(AREF, p, AREF//2+1-j+2, 9*F(c)-1, VB)
            if up is None or up[0] == lo[0]: continue
            a0 = a0_of(p, j, c)
            if a0 is None or a0 > AB: continue
            E.append((max(lo[4], up[4]), a0, (p, j, c, row, lo, up)))
print(f"{len(E)} height-independent ladder edges (|c| <= {CM}, V0 <= {VB}, a0 <= {AB})")
res = []
for ab in range(2, AB+1, 2):
    for vb in range(3, VB+1):
        edges = {}
        for v0, a0, h in E:
            if v0 > vb or a0 > ab: continue
            edges.setdefault(h[4][0], []).append((h[5][0], h)); edges.setdefault(h[5][0], []).append((h[4][0], h))
        src = ('P', 2); dst = ('M', 0); par = {src: None}; dq = deque([src])
        while dq:
            u = dq.popleft()
            if u == dst: break
            for v, h in edges.get(u, []):
                if v not in par: par[v] = (u, h); dq.append(v)
        if dst not in par: continue
        path = []; u = dst
        while par[u] is not None: u, h = par[u]; path.append(h)
        path = path[::-1]
        if any(r[0] <= ab and r[1] <= vb and r[2] <= len(path) for r in res): continue
        res.append((ab, vb, len(path), path))
        print(f"all even a >= {ab}, V >= {vb}: {len(path)} helpers")
        for (p, j, c, row, lo, up) in path:
            print(f"    row {row}: x = 2^{p} (X-1)/3^{j} + ({c});  x -> {lo[0][0]}({lo[3]},{lo[4]}) in {lo[1]+lo[2]} steps;  9x-1 -> {up[0][0]}({up[3]},{up[4]}) in {up[1]+up[2]} steps")
json.dump([dict(a0=ab, V0=vb, helpers=[dict(p=p, j=j, c=c, row=row, lo=[lo[0][0], lo[3], lo[4], lo[1]+lo[2]], up=[up[0][0], up[3], up[4], up[1]+up[2]]) for (p, j, c, row, lo, up) in path]) for ab, vb, _, path in res], open("xchains.json", "w"))
