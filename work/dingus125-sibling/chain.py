#!/usr/bin/env python3
"""Sibling pair chain. Pair (y, z) with z = 3^d*y + c, y Haar-uniform in Z_2.
State (d,c), d>=0. One shortcut step T on both members:
  c even (same parity):  y even -> (d, c/2);  y odd -> (d, (3c+1-3^d)/2)
  c odd (opposite):      y even -> (d+1, (3c+1)/2)
                         y odd  -> (d-1, (c-3^(d-1))/2) if d>=1; d=0: roles swap -> (1, (1-3c)/2)
(0,0) = merged (absorbing).  Start for siblings x'=3^(E-delta)w-1, x=3^E w-1: (delta, 3^delta-1).
Exact integer path counts: after t steps there are 2^t equally likely words.
usage: chain.py BMAX [delta]"""
import sys
def step(d,c):
    if c % 2 == 0:
        return (d, c//2), (d, (3*c+1-3**d)//2)
    ev = (d+1, (3*c+1)//2)
    od = (d-1, (c-3**(d-1))//2) if d >= 1 else (1, (1-3*c)//2)
    return ev, od
def run(bmax, delta=1, forced_even=True, quiet=False):
    cur = {(delta, 3**delta-1): 1}
    absorbed = 0  # in units of 2^-t at time t
    out = []
    for t in range(1, bmax+1):
        nxt = {}
        absorbed *= 2
        for (d,c), n in cur.items():
            ev, od = step(d,c)
            targets = [ev] if (t == 1 and forced_even) else [ev, od]
            if t == 1 and forced_even: n2 = 2*n  # the forced step carries full mass
            else: n2 = n
            for s in targets:
                if s == (0,0): absorbed += n2
                else: nxt[s] = nxt.get(s,0) + n2
        cur = nxt
        out.append((t, absorbed, len(cur)))
        if not quiet and (t <= 30 or t % 10 == 0):
            dmax = max((d for d,_ in cur), default=0)
            print(f"b={t:4d} merged={absorbed/2**t:.6f} unmerged*sqrt(b)={(1-absorbed/2**t)*t**0.5:.4f} states={len(cur)} dmax={dmax}", flush=True)
    return out
if __name__ == "__main__":
    bmax = int(sys.argv[1]); delta = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    run(bmax, delta)
