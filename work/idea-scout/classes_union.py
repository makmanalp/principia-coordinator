#!/usr/bin/env python3
"""Union density of the j=1 ternary relay classes (a mod 3^k) for meeting clocks i<=I, with nested classes removed."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from j1 import classes, T
I=int(sys.argv[1]); allc=set(); out=[]
for i in range(8,I+1):
    new=0
    for (rho,o) in classes(i):
        y=rho+9*2**(i+5)*7; x=y
        for _ in range(i): x=T(x)
        B=(x+1)//6; a=(B-10)//144; k=o-1
        if any((a%3**kk,kk) in allc for kk in range(1,k+1)): continue
        allc.add((a%3**k,k)); new+=1; out.append((i,a%3**k,k,rho))
    d=sum(3.0**-k for _,k in allc)
    print(f"i<={i}: new classes {new}, total {len(allc)}, union density {d:.4e}",flush=True)
open("relay_classes.tsv","w").write("i\ta_mod\tk\ty_residue_mod_9*2^(i+5)\n"+"".join(f"{i}\t{a}\t{k}\t{r}\n" for i,a,k,r in out))
