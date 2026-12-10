#!/usr/bin/env python3
"""diag.py TARGET OUT.tsv.open : for the last level's open cells, how many contain the 2-adic point k* (v=-1)."""
import sys
from fractions import Fraction as Fr
from classify import CL, PR
def val(M,p):
    a=0
    while M%p==0: M//=p; a+=1
    return a
def kstar(tgt,vstar=-1,P=1<<60):
    g,d,D=PR[tgt]; r,m=CL[tgt]
    u=Fr(1+2**g*vstar,3**D); k=(2**d*u-r)/m
    assert k.denominator%2==1,(k)
    return k, k.numerator*pow(k.denominator,-1,P)%P
if __name__=='__main__':
    tgt=sys.argv[1]; k,kp=kstar(tgt); print('k* =',k)
    levels={}; cur=None
    for l in open(sys.argv[2]):
        if l.startswith('LEVEL'): cur=int(l.split()[1]); levels[cur]=[]
        elif l.strip(): levels[cur].append(tuple(map(int,l.split())))
    for lev in sorted(levels):
        cells=levels[lev]; inn=[c for c in cells if (c[0]-kp)%(1<<val(c[1],2))==0]
        d_in=sum(1/M for _,M in inn); d_all=sum(1/M for _,M in cells)
        print('level',lev,'open',len(cells),'dens %.5f'%d_all,'| contain k*:',len(inn),'dens %.5f'%d_in,'| others',len(cells)-len(inn),'dens %.5f'%(d_all-d_in))
