#!/usr/bin/env python3
"""mixpoint.py TARGET ALLOWED N0 a_list b : search every cell k = k* mod 2^a (k* the 2-adic point v=-1), all residues mod 3^b.
Prints solved count per a and the gate rows used by the solved cells."""
import sys, os
sys.argv=[sys.argv[0],sys.argv[1],sys.argv[2],'/dev/null','1','0',sys.argv[3]]+sys.argv[4:]
import onerow
from diag import kstar
from classify import gates
os.nice(10)
tgt=sys.argv[1]; k,kp=kstar(tgt); b=int(sys.argv[8])
for a in map(int,sys.argv[7].split(',')):
    M=2**a*3**b; sol=[]; 
    for j in range(3**b):
        # CRT: k = kp mod 2^a, k = j mod 3^b
        k0=next(x for x in range(kp%2**a,M,2**a) if x%3**b==j)
        c,r=onerow.search((k0,M))
        if r: sol.append((j,r))
    print('a=%d b=%d: solved %d of %d'%(a,b,len(sol),3**b),flush=True)
    for j,r in sol[:8]:
        k0=next(x for x in range(kp%2**a,M,2**a) if x%3**b==j)
        print('   k mod 3^b =',j,'words',r[0][:60],r[1][:60],'gates',sorted(gates(tgt,k0,M,r[0],r[1])),flush=True)
