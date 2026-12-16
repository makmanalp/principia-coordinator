#!/usr/bin/env python3
"""Reference (stdlib) script: exact controls for the 1+1 == 1+4 (mod 3) collision of n-683328858e.

Setting (our reading of the note):
  odd-state map  x -> (3x+c)/2^e, e = v2(3x+c), c odd, 3 not dividing c.
  A cycle of least odd period k with exponent sum s, rho=s/k=p/q reduced, A_i - i*rho rotated to min 0, max S.
  Lift of level t (0<=t<q, S+t/q < LEVELS): j_t*rho = t/q mod 1,
     f_{t,i} = 2^(h_{i+j_t} + [u_i < t/q]),  y_{t,i} = f_{t,i} x_{i+j_t},
     c_i y_{t,i+1} = 3 y_{t,i} + c f_{t,i}   (c_i = 2^{b_i}).
  "two lift levels": S<2, f in {1,2};  "third level": 2<=S<3, f in {1,2,4}.
  Pair sums y_t+y_t'.  J = difference of two distinct pair sums.  c_i J_{i+1} = 3 J_i + c H_i,
  H_i = difference of the f-pair sums.  Backward step: J_{i+1}=0 => 3 J_i = -c H_i; for |H|<=2 H=0=J.
  Collision: H_i = +-3 (e.g. 1+1 vs 1+4), where J_i = -+c can be nonzero while J_{i+1}=0.
"""
import sys
from math import gcd

def v2(n):
    return (n & -n).bit_length() - 1

def find_cycles(c, X, cap=10**18):
    """all cycles of odd map x->(3x+c)/2^v2 containing a starting odd x<=X (x>0). returns list of tuples (odd states in order, min first)"""
    seen = {}
    cycles = set()
    for x0 in range(1, X + 1, 2):
        if x0 in seen: continue
        path = {}
        order = []
        x = x0
        while True:
            if x in seen:
                break
            if x in path:
                cyc = order[path[x]:]
                m = cyc.index(min(cyc))
                cycles.add(tuple(cyc[m:] + cyc[:m]))
                break
            if x > cap:
                break
            path[x] = len(order); order.append(x)
            y = 3 * x + c
            x = y >> v2(y)
        for z in order: seen[z] = 1
    return sorted(cycles)

def ceildiv(a, b):
    return -((-a) // b)

def cycle_data(cyc, c):
    k = len(cyc)
    es = []
    for x in cyc:
        y = 3 * x + c
        es.append(v2(y))
    s = sum(es)
    g = gcd(k, s); p = s // g; q = k // g
    # rotation minimizing A_i - i*rho  <=> k*A_i - i*s
    A = [0]
    for e in es: A.append(A[-1] + e)
    B = [k * A[i] - i * s for i in range(k)]
    r = B.index(min(B))
    xs = cyc[r:] + cyc[:r]; es = es[r:] + es[:r]
    A = [0]
    for e in es: A.append(A[-1] + e)
    B = [k * A[i] - i * s for i in range(k)]
    S_num = max(B)  # S = S_num / k
    return dict(k=k, s=s, p=p, q=q, xs=xs, es=es, A=A, S_num=S_num)

def lifts(d, c, levels=3):
    """returns (f, y, J) lists. f[t][i], y[t][i]; ts list; check eq(1)."""
    k, s, p, q, xs, es, A, Sn = d['k'], d['s'], d['p'], d['q'], d['xs'], d['es'], d['A'], d['S_num']
    ts = [t for t in range(q) if Sn * q + t * k < levels * q * k]  # S + t/q < levels
    ceilrho = lambda i: ceildiv(i * p, q)
    hh = lambda i: A[i % k] + (i // k) * s - ceilrho(i)   # h_i, periodic
    un = lambda i: ceilrho(i) * q - i * p                 # q*u_i
    f = {}; y = {}; jt = {}
    for t in ts:
        j = next(j for j in range(q if q > 0 else 1) if (j * p - t) % q == 0)
        jt[t] = j
        ft = []; yt = []
        for i in range(k):
            ex = hh(i + j) + (1 if un(i) < t else 0)
            assert ex >= 0
            fi = 1 << ex
            ft.append(fi); yt.append(fi * xs[(i + j) % k])
        f[t] = ft; y[t] = yt
    # check eq (1)
    for t in ts:
        for i in range(k):
            ci = 1 << (ceilrho(i + 1) - ceilrho(i))
            assert ci * y[t][(i + 1) % k] == 3 * y[t][i] + c * f[t][i], (t, i)
    return ts, f, y, jt

def analyse(cyc, c, levels=3):
    d = cycle_data(cyc, c)
    k = d['k']
    ts, f, y, jt = lifts(d, c, levels)
    N = len(ts)
    pairs = [(a, b) for ai, a in enumerate(ts) for b in ts[ai:]]
    res = dict(d=d, N=N, ts=ts, fmax=max(max(f[t]) for t in ts) if ts else 0)
    coll = []     # actual y-sum equalities (distinct pairs) at some date
    pattern = 0   # H=+-3 pattern occurrences (f-sum difference divisible by 3, nonzero) anywhere
    pat_1114 = 0
    fails = []    # J_{i+1}=0, J_i != 0
    for i in range(k):
        sums = {}
        for pr in pairs:
            sums.setdefault(y[pr[0]][i] + y[pr[1]][i], []).append(pr)
        for sm, prs in sums.items():
            if len(prs) > 1:
                for a in range(len(prs)):
                    for b in range(a + 1, len(prs)):
                        coll.append((i, prs[a], prs[b]))
    # failures: coincidence at date i+1 but not at date i
    for (i1, P, Q) in coll:
        i0 = (i1 - 1) % k
        J0 = y[P[0]][i0] + y[P[1]][i0] - y[Q[0]][i0] - y[Q[1]][i0]
        H0 = f[P[0]][i0] + f[P[1]][i0] - f[Q[0]][i0] - f[Q[1]][i0]
        if J0 != 0:
            fails.append(dict(date=i1, P=P, Q=Q, J_prev=J0, H_prev=H0,
                              fP=(f[P[0]][i0], f[P[1]][i0]), fQ=(f[Q[0]][i0], f[Q[1]][i0])))
    # pattern occurrence: two distinct pairs whose f-sums differ by 3 (1+1 vs 1+4 etc.) at some date
    pat = []
    for i in range(k):
        fs = {}
        for pr in pairs:
            fs.setdefault((f[pr[0]][i], f[pr[1]][i]) if f[pr[0]][i] <= f[pr[1]][i] else (f[pr[1]][i], f[pr[0]][i]), []).append(pr)
        if (1, 1) in fs and (1, 4) in fs:
            pat.append(i)
    res.update(coll=coll, fails=fails, pat1114_dates=pat, f=f, y=y, jt=jt)
    return res

def show(res, c):
    d = res['d']
    print(f"c={c} k={d['k']} s={d['s']} rho={d['p']}/{d['q']} S={d['S_num']}/{d['k']} orbit={d['xs']} e={d['es']} N={res['N']} fmax={res['fmax']} "
          f"max/min={max(d['xs'])/min(d['xs']):.3f}")

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('--cmax', type=int, default=60)
    ap.add_argument('--X', type=int, default=20000)
    ap.add_argument('--neg', action='store_true')
    ap.add_argument('--verbose', action='store_true')
    ap.add_argument('--levels', type=int, default=3, help='2: paper lifts S+t/q<2 (only S<2 cycles have any); 3: third level S+t/q<3')
    a = ap.parse_args()
    cs = [c for c in range(1, a.cmax + 1, 2) if c % 3]
    if a.neg: cs += [-c for c in cs]
    for c in cs:
        for cyc in find_cycles(c, a.X):
            g = 0
            for x in cyc: g = gcd(g, x)
            d = cycle_data(cyc, c)
            S = d['S_num'] / d['k']
            if S >= a.levels: 
                if a.verbose: print(f"c={c} k={d['k']} S={S:.3f} (>=3) min={min(cyc)} gcd={g}")
                continue
            res = analyse(cyc, c, a.levels)
            tag = f"gcd={g} " + (f"pat1114@{res['pat1114_dates']} " if res['pat1114_dates'] else "") + f"coinc={len(res['coll'])} fails={len(res['fails'])}"
            if S >= 2 or res['coll'] or a.verbose:
                show(res, c); print("   ", tag)
