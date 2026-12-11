# Exact survey of the 18,822 paper request rays (rays.json decoded from TriplingMersenneSupport.paperRequests)
import json, sys
from fractions import Fraction as Fr
from collections import Counter
rays=json.load(open('../think-87a472c3645e/rays.json'))
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def forms(a,s,maxsteps=200):
    """affine iterates T^i(a+s t), valid for all t>=0 while slope is even (parity forced)"""
    out=[(a,s)]
    while len(out)<=maxsteps and s%2==0:
        if a%2==0: a,s=a//2,s//2
        else: a,s=(3*a+1)//2,3*s//2
        out.append((a,s))
    return out
three=0; tieU=tieL=tieBoth=none=0; bounds_bad=0
tie_examples=[]; cnt=Counter(); maxratio=0
src3_tied=0
for idx,(a,s,b,p) in enumerate(rays):
    if a%3==0 and s%3==0: three+=1
    # bounds identically: n<=4C-1 and C<196609 n
    if not (a<=4*b-1 and s<=4*p and b<196609*a and p<=196609*s): bounds_bad+=1
    maxratio=max(maxratio, Fr(b,a), Fr(p,s))
    fn=forms(a,s); fL=forms(b,p); fU=forms(9*b-1,9*p)
    dn={f:i for i,f in reversed(list(enumerate(fn)))}
    def tie(fx):
        best=None
        for j,f in enumerate(fx):
            if f in dn:
                return (dn[f],j)
        return None
    tL=tie(fL); tU=tie(fU)
    if tL and tU: tieBoth+=1
    elif tL: tieL+=1
    elif tU: tieU+=1
    else: none+=1
    if (tL or tU) and a%3==0 and s%3==0: src3_tied+=1
    if (tL or tU) and len(tie_examples)<8: tie_examples.append((idx,(a,s,b,p),tL,tU))
print('rays',len(rays))
print('3 | source identically:',three)
print('bounds n<=4C-1, C<196609n fail identically on',bounds_bad,' max C/n ratio ~',float(maxratio))
print('affine tie to lower only',tieL,'upper only',tieU,'both',tieBoth,'none (within forced prefix)',none)
print('tied and 3|source',src3_tied)
for e in tie_examples: print(e)
