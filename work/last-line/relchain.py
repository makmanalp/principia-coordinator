#!/usr/bin/env python3
"""Relation automaton of the pair (y, y+1) under the shortcut map T_D(x) = x/2 | (3x+D)/2.

State (Dl, g), Dl >= 0: the two arm values satisfy v = 3^Dl * u + g on the whole class.
One step, driven by the parity of u (a fair coin on the class):
  g even, u even : (Dl, g/2)
  g even, u odd  : (Dl, (3g + D(1-3^Dl))/2)
  g odd,  u even : (Dl+1, (3g+D)/2)
  g odd,  u odd  : (Dl-1, (g - D*3^(Dl-1))/2)      for Dl >= 1
                   roles swap, (1, (D-3g)/2)        for Dl = 0
Merged = (0,0).  Start = (0,1) (the pair y, y+1).  Exact integer counts of classes mod 2^k.
"""
import sys
from collections import defaultdict

def step(st, D=1):
    Dl, g = st
    if g % 2 == 0:
        return (canon(Dl, g // 2), canon(Dl, (3 * g + D * (1 - 3 ** Dl)) // 2))
    up = (Dl + 1, (3 * g + D) // 2)
    if Dl >= 1:
        dn = canon(Dl - 1, (g - D * 3 ** (Dl - 1)) // 2)
    else:
        dn = (1, (D - 3 * g) // 2)
    return (up, dn)          # (u even, u odd)

def canon(Dl, g):
    return (0, abs(g)) if Dl == 0 else (Dl, g)

def run(K, D=1, start=(0, 1), prune_pair=False, quiet=False):
    cur = {start: 1}
    merged = 0
    rows = []
    for k in range(1, K + 1):
        nxt = defaultdict(int)
        merged *= 2
        for st, c in cur.items():
            for ch in step(st, D):
                if ch == (0, 0):
                    merged += c
                else:
                    nxt[ch] += c
        cur = nxt
        tot = 2 ** k
        surv = tot - merged
        rows.append((k, merged, surv, len(cur)))
        if not quiet:
            mx = max(d for d, _ in cur) if cur else 0
            atpair = cur.get((0, 1), 0)
            print(f"k={k:3d} merged={merged} open={surv} open_share={surv/tot:.6f} states={len(cur)} maxDl={mx} at_pair={atpair/tot:.6f}", flush=True)
    return rows, cur

if __name__ == "__main__":
    K = int(sys.argv[1]); D = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    run(K, D)
