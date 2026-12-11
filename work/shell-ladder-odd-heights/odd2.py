"""Low-ratio helper search for odd heights a <= AB of row 314.  x = 2^p (X-1)/3^j + c, X = 3^G n + 1, G = (a+3)/2.
Integer classify.  usage: odd2.py CMAX VB AB PMAX"""
import sys, json, pickle
from fractions import Fraction as F
from collections import deque
if __name__ == "__main__": CM, VB, AB, PM = map(int, sys.argv[1:5])
else: AB = 41
def classify(p, jj, c, smax):
    o = 0
    for _ in range(p):
        if c & 1: c = (3*c+1) >> 1; o += 1
        else: c >>= 1
    i = o - jj; s = 0
    beta = c - 3**i if i >= 0 else F(c) - F(1, 3**(-i))
    while True:
        if beta == 1: return ('P', i, s, p+s)
        if beta == -1: return ('M', i, s, p+s)
        if s >= smax: return None
        if isinstance(beta, F):
            if beta.numerator & 1: beta = (3*beta+1)/2; i += 1
            else: beta = beta/2
            if beta.denominator == 1: beta = int(beta)
        else:
            if beta & 1: beta = (3*beta+1) >> 1; i += 1
            else: beta >>= 1
        s += 1
def a0_of(p, j, c):
    a = 1
    while a <= AB:
        G = (a+3)//2
        if G-j >= 2:
            sl = 2**p*3**(G-j)
            if sl + c > 0 and 2**(a+4) - 9*sl > 0 and 2**(a+4) - 9*sl >= 9*c - 1: return a
        a += 2
    return None
def lab(z, h):
    kind, i, s = z[0], z[1], z[2]
    if kind == 'P': return ('P', s-2*i)
    d = i-s
    if h == 1: return ('M', d+1 if d % 2 else d)
    return ('M', d+1 if d % 2 == 0 else d)
if __name__ == '__main__':
    rmax = F(2**(AB+4), 3**((AB+7)//2))
    E = []
    for p in range(4, PM+1):
        for j in range(-2, 60):
            if F(2**p, 1)/F(3)**j >= rmax: continue
            if F(2**p, 1)/F(3)**j < F(1, 4): break
            for base, mod, pmin, row in ((244, 288, 5, 224), (82, 288, 5, 314), (91, 144, 4, 303)):
                if p < pmin: continue
                c = base - mod*((CM+base)//mod)
                while c <= CM:
                    if not (row == 303 and c % 288 in (244, 82)):
                        lo = classify(p, j, c, VB)
                        if lo is not None:
                            up = classify(p, j-2, 9*c-1, VB)
                            if up is not None:
                                a0 = a0_of(p, j, c)
                                if a0 is not None: E.append((max(lo[2], up[2]), a0, (p, j, c, row, lo, up)))
                    c += mod
    print(f"{len(E)} candidate helpers (|c| <= {CM}, s <= {VB}, a0 <= {AB}, p <= {PM})", flush=True)
    pickle.dump(E, open(f"E_{CM}_{AB}.pkl", "wb"))
    pos = [(a0, v0, hh) for v0, a0, hh in E if any(z[0] == 'M' and z[1]-z[2] >= 1 for z in hh[4:6])]
    pos.sort(key=lambda t: (t[0], t[1]))
    print("helpers with an arm on M(d>=1):", len(pos))
    for a0, v0, (p, j, c, row, lo, up) in pos[:40]: print(f"  a0={a0} V0={v0} row {row} 2^{p}/3^{j} c={c} lo {lo} up {up}")
    for h in (1, 3):
        src = ('P', 2); dst = lab(('M', 2, 1), h); res = []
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
                    print(f"    row {row}: x = 2^{p} (X-1)/3^{j} + ({c});  x -> {lo};  9x-1 -> {up}")
        if not res:
            # components of dst and src at max bounds
            def comp(st):
                seen = {st}; dq = deque([st])
                while dq:
                    u = dq.popleft()
                    for v, hh in edges.get(u, []):
                        if v not in seen: seen.add(v); dq.append(v)
                return seen
            cs, cd = comp(src), comp(dst)
            print("  NO CHAIN. src comp M:", sorted(x[1] for x in cs if x[0] == 'M'), " P:", sorted(x[1] for x in cs if x[0] == 'P'))
            print("  dst comp M:", sorted(x[1] for x in cd if x[0] == 'M'), " P:", sorted(x[1] for x in cd if x[0] == 'P'))
