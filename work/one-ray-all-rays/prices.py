#!/usr/bin/env python3
"""Steer test old(C) < old(B) per partner class, from the landed price table (read as text, see note).
Exact integers.  Reads partners.txt.  Prints the row/fee class of C(t) and the comparison of fee exponents."""
import sys
from fractions import Fraction as Fr
from collections import Counter
rows=[l.split() for l in open(sys.argv[1]) if not l.startswith('#')]
tab=Counter(); lo=None; hi=None
for r,d,o,j,a,i in rows:
    r,d,j,a,i=int(r),int(d),int(j),int(a),int(i); s=2**j*3**i
    B0,Bs=82+576*r,576*3**d
    # C(t)/B(t) lies between a/B0 and s/Bs for all t >= 0
    q1,q2=Fr(a,B0),Fr(s,Bs); lo=min(q1,q2) if lo is None else min(lo,q1,q2); hi=max(q1,q2) if hi is None else max(hi,q1,q2)
    assert s%4608==0 or j<9
    res={(a+s*t)%288 for t in range(32)}
    assert len(res)==1                      # the row of C does not depend on t
    x=res.pop()
    if x==244: kind='row224'
    elif x==82:
        assert s%9216==0                    # so C mod 9216 is constant
        c=a%9216; h=(a-82)//288
        if c%4608==946: kind='row314 six (946 mod 4608): fee 2^600, or 2^94 if CheapSix'
        elif c%4608==370: kind='row314 Raised (370 mod 4608): fee >= 2^640'
        elif (46+162*h)%64==0: kind='row314 residue, Guard fails (64 | 46+162h): not Open'
        else: kind='row314 other %d'%c
        print('#',r,d,o,j,a,i,kind,'C/B in',float(min(q1,q2)),float(max(q1,q2)))
    else: kind='outside rows 314 and 224'
    tab[kind]+=1
for k,v in sorted(tab.items()): print(v,k)
print('ratio C/B over all classes and t: min',lo,'=',float(lo),' max',hi,'=',float(hi))
assert lo>2 and hi<2**18
