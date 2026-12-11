#!/usr/bin/env python3
"""The 7 compare rows with no failing use at j=-1..-12: longer sample, parent class, and the positive side."""
import sys
sys.path.insert(0,'.')
from negflow import step, cyc, failing
from fractions import Fraction as Fr
J=int(sys.argv[2]); want=set(sys.argv[3:])
for line in open(sys.argv[1]):
    r,h,w=line.split()
    if r not in want: continue
    r=int(r);h=int(h); nf=0; first=None; pars=[]
    for j in range(-1,-J-1,-1):
        x=4*(r+h*j)+3
        for ch in w:
            y,g,par=step(x,ch); assert g
            if par is not None:
                if j>=-2: pars.append(par)
                if failing(par):
                    nf+=1
                    if first is None: first=(j,par)
            x=y
    # parent as affine in j: from two samples
    k1=(pars[0]-10)//144; k2=(pars[1]-10)//144
    print(r,h,'failing uses in',J,'members:',nf,'first',first,'| parent k = %d + %d*j (j=-1 -> %d)'%(k1+(k1-k2),k1-k2,k1))
# descent path of -17
