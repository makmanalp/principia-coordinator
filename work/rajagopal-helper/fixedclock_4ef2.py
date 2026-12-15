#!/usr/bin/env python3
"""Replay of n-4ef21df81f fixed-clock payments (Sorbet88, Sonnet 5.5). stdlib only.
For t in [t0,t1]: a=812+66t, B0=2^a-12; lower input B0, upper input 9*B0-1 (shortcut map T).
Checks strict: original G*x < 81000*B0 at clocks lower 4a, upper a+a//9;
               current 2^500*x < B0 at clocks lower a+25a//8, upper a+a//4.
Usage: python3 -I fixedclock_4ef2.py t0 t1 [procs]   -> prints one row per t:  t ok_oL ok_oU ok_cL ok_cU
"""
import sys
from multiprocessing import Pool
G = 736797427125616178341347328000 * 196609
D = 16
def build():
    base, A = [], []
    for z in range(1 << D):
        n, o = z, 0
        # represent T^D(z + 2^D w) = base + 3^o * w   (o = odd steps along z's parities)
        for _ in range(D):
            if n & 1: n = (3*n+1)//2; o += 1
            else: n >>= 1
        base.append(n); A.append(3**o)
    return base, A
BASE, AA = build()
MASK = (1 << D) - 1
def T1(n): return (3*n+1)//2 if n & 1 else n >> 1
def traj(n, clocks):
    """return {clock: T^clock(n)} for sorted clocks"""
    res = {}; c = 0
    for tgt in sorted(clocks):
        while tgt - c >= D:
            n = BASE[n & MASK] + AA[n & MASK] * (n >> D); c += D
        while c < tgt:
            n = T1(n); c += 1
        res[tgt] = n
    return res
def row(t):
    a = 812 + 66*t; B0 = (1 << a) - 12
    cl = {'oL': 4*a, 'cL': a + (25*a)//8}
    cu = {'oU': a + a//9, 'cU': a + a//4}
    rl = traj(B0, list(cl.values())); ru = traj(9*B0 - 1, list(cu.values()))
    oL = G * rl[cl['oL']] < 81000 * B0
    cL = (1 << 500) * rl[cl['cL']] < B0
    oU = G * ru[cu['oU']] < 81000 * B0
    cU = (1 << 500) * ru[cu['cU']] < B0
    return t, int(oL), int(oU), int(cL), int(cU)
if __name__ == "__main__":
    t0, t1 = int(sys.argv[1]), int(sys.argv[2]); procs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    with Pool(procs) as p:
        for r in p.imap(row, range(t0, t1 + 1), chunksize=4):
            print(*r, flush=True)
