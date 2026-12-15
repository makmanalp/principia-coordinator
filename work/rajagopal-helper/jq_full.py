#!/usr/bin/env python3
"""Sorbet99 replay of n-ebca3a6266 / n-770e0c3df9 (own code; his C++/Python never run, read as data).
usage: jq_full.py table(10-col from full_97e1.py) [replay_stride]
Own generator: seeds m<1e6 (m%16==5 or m%32==12), trace(m)->1, trace(9m+1)->1 with eR<=50; Pareto books per phase and delta;
per root, signed shifts -38..min(18,40-b), best (h,swap,j,l,m,p) per phase q=0..8; J_Q; density; replays at h=H_q."""
import sys, hashlib
from fractions import Fraction
import multiprocessing as mp
tab = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
stride = int(sys.argv[2]) if len(sys.argv) > 2 else 1
LIM = 1 << 118
def trace(n, D=1):
    e = o = 0
    while e+o < 500 and n < LIM:
        if n == D: return 1, e, o
        if n == 5*D: return 5, e, o
        if n == 17*D: return 17, e, o
        if n & 1: n = (3*n-D)//2; o += 1
        else: n >>= 1; e += 1
    return 0, e, o
def build():
    books = [dict() for _ in range(9)]
    def add(bk, d, S):
        rows = bk.setdefault(d, [])
        for u in rows:
            if u[0] <= S[0] and u[1] <= S[1]: return
        rows[:] = [u for u in rows if not (S[0] <= u[0] and S[1] <= u[1])]
        rows.append(S)
    for m in range(1, 10**6):
        if m % 16 != 5 and m % 32 != 12: continue
        k, el, ol = trace(m)
        if k != 1: continue
        k, er, orr = trace(9*m+1)
        if k != 1 or er > 50: continue
        addr = (128 - m % 128) % 128
        while addr % 9 != 1: addr += 128
        fee = (122 if addr//144 % 8 == 5 else 81) if addr % 144 == 91 else (128 if addr//288 % 4 == 1 else 81)
        for p in range(3):
            if er < p: continue
            coef = 3**p << (er-p)
            lead = coef*fee; lag = max(23, er+orr, el+ol) - er + p
            S = (lead, lag, m, p, er, orr, el, ol, addr, fee)
            for u in range(9):
                if (coef % 9*u - m) % 9 == 1: add(books[u], er-el-2, S)
    return books
BOOKS = None
def price(lead, shift):
    h = 9
    while True:
        lhs = 100*lead; rhs = 99*81*3**(h+2)
        e = h+shift
        if e >= 0: lhs <<= e
        else: rhs <<= -e
        if lhs < rhs: return h
        h += 1
P2 = [1, 2, 4, 8, 7, 5]
def signed(P, j, end):
    D = 3**max(0, -j); n = D + P*3**max(0, j); e = o = 0
    while e+o < 500:
        if n == end*D: return e, o
        if n & 1: n = (3*n-D)//2; o += 1
        else: n >>= 1; e += 1
    return None
def work(row):
    u, H, P, b, s = row[:5]
    L = []; R = []
    for j in range(-38, min(18, 40-b)+1):
        D = 3**max(0, -j); n = D + P*3**max(0, j)
        k, e, o = trace(n, D)
        if e+o > 812+b: continue
        if k == 1 and e == b+j+4: L.append(j)
        if k == 17 and 7*e-4*o == 7*b-3+11*j and (812+b-e-o) % 11 == 0: R.append(j)
    best = [None]*9
    for l_ in L:
        for r_ in R:
            for sw, j, k in ((0, l_, r_), (1, r_, l_)):
                for i in range(9):
                    for S in BOOKS[i*P2[j % 6] % 9].get(k-j, ()):
                        lead, lag, m, p, er, orr, el, ol, addr, fee = S
                        h = max(9, price(lead, b+j), lag-j, -j-2, -k-2)
                        g = (h, sw, j, k, m, p, er, orr, el, ol, addr, fee)
                        if best[i] is None or g[:6] < best[i][:6]: best[i] = g
    return (u, best)
def Tr(n, k):
    for _ in range(k): n = n >> 1 if n % 2 == 0 else (3*n+1) >> 1
    return n
def run(n, k):
    return Tr(n, k)
def replay(args):
    row, best = args
    u, H, P, b, s = row[:5]; ok = 0; bad = []
    for q in range(9):
        g = best[q]
        if g is None: bad.append((u, q, 'none')); continue
        h, sw, j, l, m, p, er, orr, el, ol, addr, fee = g
        w = h+j+er-p
        c = (w >= max(23, er+orr, el+ol) and l == j+er-el-2 and 100*fee*3**p*2**(w+b) < 99*81*3**(h+2)
             and (3**p*pow(2, j+er-p, 9)*q - m) % 9 == 1 and addr % 128 == (-m) % 128 and addr % 9 == 1)
        c = c and signed(-1*0+P, j, 17 if sw else 1) is not None  # positive-form words exist
        t = (q+u) % 3; a = 812+66*t; M = 3**(h+2)
        v = (P + M*q*pow(2, -h, 9)) * pow(2, -a-b, 9*M) % (9*M) or 9*M
        N = v << (a+b); Z, rem = divmod(N-P, M)
        c = c and rem == 0 and (Z << h) % 9 == q and Z > 0
        B = (v << a) - 12; C = 3**p*(Z << w) - m
        c = c and C > 0 and C % 1152 == addr and B % 1152 == 244 and C*fee <= 81*B*1 and C % 9 == 1
        EB = 3**(a-4)*v - 1; EU = 3**(517+42*t)*v - 17
        cl = w+a+b
        c = c and run(B, a) == EB and run(9*B-1, a) == EU
        c = c and run(C, w) == 3**(h+2+l)*Z - 1 and run(9*C-1, w) == 3**(h+2+j)*Z - 1
        E = (EB, EU)
        c = c and run(C, cl) == E[1-sw] and run(9*C-1, cl) == E[sw]
        if c: ok += 1
        else: bad.append((u, q))
    return ok, bad
if __name__ == '__main__':
    BOOKS = build()
    print('books built', [sum(len(v) for v in bk.values()) for bk in BOOKS], flush=True)
    with mp.get_context("fork").Pool(8) as pool:
        res = pool.map(work, tab, chunksize=50)
        print('witnesses done', flush=True)
        sel = [(tab[u], best) for u, best in res if u % stride == 0]
        reps = pool.map(replay, sel, chunksize=20)
    ok = sum(r[0] for r in reps); bad = [x for r in reps for x in r[1]]
    print('replays ok', ok, 'of', 9*len(sel), 'bad', bad[:10])
    missing = [(u, q) for u, best in res for q in range(9) if best[q] is None]
    print('missing witnesses', len(missing))
    base = {}; common = {}; shells = {}; data = []; viol = 0; strict = 0
    for (u, best) in res:
        H = tab[u][1]; hs = [g[0] for g in best]
        assert all(9 <= x <= H for x in hs), (u, hs, H)
        base[H] = base.get(H, 0)+1
        mx = max(hs); common[mx] = common.get(mx, 0)+1
        js = [min(hs[x], hs[15*x % 9]+1, hs[0]+2) for x in (1, 2, 4, 5, 7, 8)]
        for J, x in zip(js, (1, 2, 4, 5, 7, 8)):
            shells[J] = shells.get(J, 0)+1
            if J > mx: viol += 1
            if J < mx: strict += 1
        data.append((u, H, mx, *js))
    raw = ''.join(' '.join(map(str, r))+'\n' for r in data).encode()
    print('depth table sha256', hashlib.sha256(raw).hexdigest())
    D = lambda bk: sum(Fraction(n, 3**h) for h, n in bk.items())
    d = sum(Fraction(n, 2*3**(h+1)) for h, n in shells.items())
    print('base', D(base)); print('common', D(common)); print('density', d, float(d))
    print('factor over base', float(d/D(base)), 'factor over common', float(d/D(common)))
    print('J>max(H_q) violations', viol, 'units with J<max', strict, 'of', 6*len(res))
    print('histogram', sorted(shells.items()))
