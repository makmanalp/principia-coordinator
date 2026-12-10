#!/usr/bin/env python3
"""nscale.py TARGET ALLOWED : same random cells (seed 1) searched with growing node budgets N0."""
import sys, os, random, time
sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2],'/dev/null','1','0','1000']
import onerow
os.nice(10)
for a,b in ((4,1),(6,2),(8,3)):
    random.seed(7); M=2**a*3**b; cells=[(random.randrange(M),M) for _ in range(24)]; cells=list(dict.fromkeys(cells))
    solved=set(); row=[]
    for N in (3000,30000,300000,1500000):
        onerow.N0=N; t=time.time()
        for c in cells:
            if c not in solved and onerow.search(c)[1] is not None: solved.add(c)
        row.append('N=%d: %d/%d (%.0fs)'%(N,len(solved),len(cells),time.time()-t)); print(sys.argv[1],'a=%d b=%d'%(a,b),row[-1],flush=True)
