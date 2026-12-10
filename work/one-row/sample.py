#!/usr/bin/env python3
"""sample.py TARGET ALLOWED N0 nsamp : solve probability of random cells k0 mod 2^a 3^b (seeded)."""
import sys, os, random, time
ns=int(sys.argv[4]); sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2],'/dev/null','1','0',sys.argv[3]]
import onerow
os.nice(10); random.seed(1)
print('target',sys.argv[1],'allowed',sys.argv[2],'N0',onerow.N0)
for b in (1,3,5,7):
    row=[]
    for a in (4,8,12,16,20):
        M=2**a*3**b; t=time.time(); s=0
        for _ in range(ns):
            c,r=onerow.search((random.randrange(M),M)); s+=r is not None
        row.append('a=%d: %d/%d (%.0fs)'%(a,s,ns,time.time()-t))
    print('b=%d  '%b+'  '.join(row),flush=True)
