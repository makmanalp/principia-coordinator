# rational cycles with large minimum: balanced (Sturmian) words at upper convergents k/j of log2(3)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from models import cword
from fractions import Fraction
from math import gcd
for k,j in ((2,1),(8,5),(65,41),(485,306),(24727,15601)):
    assert 2**k>3**j
    best=None
    # balanced word: bit i = floor((i+1)j/k)-floor(i j/k); take all rotations, min x
    w=[((i+1)*j)//k-(i*j)//k for i in range(k)]
    d=2**k-3**j
    rots = range(k) if k<1000 else range(0)
    xs=[]
    for r in rots:
        ww=w[r:]+w[:r]
        if ww[0]==0 and k>2: pass
        kk,jj,c=cword(ww); xs.append(Fraction(c,d))
    if xs:
        xm=min(xs); print(k,j,"q=D(w)=",xm.denominator if xm.denominator<10**30 else "~2^%d"%xm.denominator.bit_length(),"min x = %.4f"%float(xm),"bound %.4f"%(1/(2**(k/j)-3)))
    else:
        print(k,j,"bound 1/(2^(k/j)-3) = %.4e"%(1/(2**(k/j)-3)))
