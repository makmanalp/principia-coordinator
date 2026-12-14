#!/usr/bin/env python3
"""Monte Carlo on the relation automaton (relchain.py), far beyond the exact range.
Sampling only (seeded); reports open share, and the share currently at Dl=0 / Dl<=1, at checkpoints."""
import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from relchain import step
N = int(sys.argv[1]); K = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
rng = random.Random(seed)
cps = sorted(set([8,16,24,32,48,64,96,128,192,256,384,512,768,1024,1536,2048,3072,4096,6144,8192]) )
cps = [c for c in cps if c <= K]
surv = {c: 0 for c in cps}; lvl0 = {c: 0 for c in cps}; maxdl = {c: 0 for c in cps}; neg = {c: 0 for c in cps}
for s in range(N):
    st = (0, 1)
    bits = rng.getrandbits(K)
    ci = 0
    for k in range(1, K + 1):
        st = step(st)[bits & 1]; bits >>= 1
        if st == (0, 0):
            break
        if k == cps[ci]:
            surv[k] += 1
            if st[0] == 0: lvl0[k] += 1
            if st[1] < 0: neg[k] += 1
            maxdl[k] = max(maxdl[k], st[0])
            ci += 1
            if ci == len(cps): break
for c in cps:
    print(f"k={c:5d} open={surv[c]/N:.4f} (+-{(surv[c]*(N-surv[c])/N**3)**0.5:.4f}) atDl0={lvl0[c]/N:.4f} neg_g={neg[c]/N:.4f} maxDl={maxdl[c]}", flush=True)
