"""Row 314, ODD height a.  Shell coordinate X = 3^G n + 1 = 2^V w, G = (a+3)/2, w odd.
T^(a+10) B = 1 + 9X/2^6 (V>=6),  T^(a+5) U = 9X/2 - 1 (V>=1),  B = 82+288k, U = 9B-1, 46+162k = 2^a n.
Helpers x = 2^p (X-1)/3^j + c = 2^p 3^(G-j) n + c (landing is a-independent).
Halves: h=1: 3^V w = 1 mod 4;  h=3: 3^V w = 3 mod 4.
usage: oddsearch.py CMAX VB AB"""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "shell-ladder-all-heights"))
from fractions import Fraction as F
from collections import deque
import symb
CM, VB, AB = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
AREF = 200  # even reference for symb.classify: Gam = 101
def lab(info, h):
    kind = info[0][0]; i, s = info[3], info[4]
    if kind == 'P': return ('P', s-2*i)
    d = i-s
    if h == 1: return ('M', d+1 if d % 2 else d)
    return ('M', d+1 if d % 2 == 0 else d)
def a0_of(p, j, c):
    a = 1
    while a <= 400:
        G = (a+3)//2
        if G-j >= 2:
            sl = 2**p*3**(G-j)
            if sl + c > 0 and 2**(a+4) - 9*sl > 0 and 2**(a+4) - 9*sl >= 9*c - 1: return a
        a += 2
    return None
E = []
for p in range(4, 44):
    for j in range(-2, 28):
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
            if up is None: continue
            a0 = a0_of(p, j, c)
            if a0 is None or a0 > AB: continue
            E.append((max(lo[4], up[4]), a0, (p, j, c, row, lo, up)))
print(f"{len(E)} candidate helpers (|c| <= {CM}, V0 <= {VB}, a0 <= {AB})")
out = {}
for h in (1, 3):
    src = ('P', 2); dst = lab((('M',), 0, 0, 2, 1), h); res = []
    print(f"half 3^V w = {h} mod 4: src {src} dst {dst}")
    for ab in range(1, AB+1, 2):
        for vb in range(3, VB+1):
            edges = {}
            for v0, a0, hh in E:
                if v0 > vb or a0 > ab: continue
                u, v = lab(hh[4], h), lab(hh[5], h)
                if u == v: continue
                edges.setdefault(u, []).append((v, hh)); edges.setdefault(v, []).append((u, hh))
            par = {src: None}; dq = deque([src])
            while dq:
                u = dq.popleft()
                if u == dst: break
                for v, hh in edges.get(u, []):
                    if v not in par: par[v] = (u, hh); dq.append(v)
            if dst not in par: continue
            path = []; u = dst
            while par[u] is not None: u, hh = par[u]; path.append(hh)
            path = path[::-1]
            if any(r[0] <= ab and r[1] <= vb and r[2] <= len(path) for r in res): continue
            res.append((ab, vb, len(path), path))
            print(f"  all odd a >= {ab}, V >= {vb}: {len(path)} helpers")
            for (p, j, c, row, lo, up) in path:
                print(f"    row {row}: x = 2^{p} (X-1)/3^{j} + ({c});  x -> {lo[0][0]}({lo[3]},{lo[4]}) in {lo[1]+lo[2]} steps;  9x-1 -> {up[0][0]}({up[3]},{up[4]}) in {up[1]+up[2]} steps")
    if not res:
        comp = set(par); print("  NO CHAIN; component of src at max bounds:", sorted(comp)[:40])
    out[h] = [dict(a0=ab, V0=vb, helpers=[dict(p=p, j=j, c=c, row=row, lo=[lo[0][0], lo[3], lo[4], lo[1]+lo[2]], up=[up[0][0], up[3], up[4], up[1]+up[2]]) for (p, j, c, row, lo, up) in path]) for ab, vb, _, path in res]
json.dump(out, open(f"oddchains_{CM}.json", "w"))
