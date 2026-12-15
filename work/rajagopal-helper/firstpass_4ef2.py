#!/usr/bin/env python3
"""First-passage table for n-4ef21df81f (Sorbet88, Sonnet 5.5). stdlib only.
For x=L=3^(a-4)-1 (=T^a(B0)) or U=3^(517+42t)-17 (=T^a(9B0-1)), least r>=0 with
(i) 196609*T^r(x) < 81000*B0, (ii) 4847351494247474857508864000*196609*T^r(x) < 81000*B0, (iii) 2^500*T^r(x) < B0.
Row: t a L1 L2 L3 U1 U2 U3.   usage: fixedclock-style: python3 -I firstpass_4ef2.py t0 t1 [procs]"""
import sys
from multiprocessing import Pool
C = [196609, 4847351494247474857508864000 * 196609, None]   # third: 2^500 vs B0 (no 81000)
D = 16
def build():
    base, A = [], []
    for z in range(1 << D):
        n, o = z, 0
        for _ in range(D):
            if n & 1: n = (3*n+1)//2; o += 1
            else: n >>= 1
        base.append(n); A.append(3**o)
    return base, A
BASE, AA = build(); MASK = (1 << D) - 1
def first(x, taus):
    """x_r <= tau_i  <=> condition i. return least r for each i (found in order since taus decreasing)."""
    res = []; r = 0; i = 0
    while i < len(taus):
        if x <= taus[i]: res.append(r); i += 1; continue
        if x > taus[i] << D:   # all D values in the block exceed tau_i >= tau_j (j>=i)
            x = BASE[x & MASK] + AA[x & MASK] * (x >> D); r += D
        else:
            x = (3*x+1)//2 if x & 1 else x >> 1; r += 1
    return res
def row(t):
    a = 812 + 66*t; B0 = (1 << a) - 12
    # c*x < N  <=> x <= (N-1)//c
    taus = [(81000*B0 - 1)//C[0], (81000*B0 - 1)//C[1], (B0 - 1) >> 500]
    # (iii): 2^500 x < B0  <=> x <= (B0-1)//2^500
    L = 3**(a-4) - 1; U = 3**(517 + 42*t) - 17
    return (t, a, *first(L, taus), *first(U, taus))
if __name__ == "__main__":
    t0, t1 = int(sys.argv[1]), int(sys.argv[2]); procs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    with Pool(procs) as p:
        for r in p.imap(row, range(t0, t1 + 1), chunksize=4): print(*r, flush=True)
