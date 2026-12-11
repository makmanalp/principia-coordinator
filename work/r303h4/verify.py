"""Exact-integer replay of every certificate path found by ub.search.
A path is a list of (label, form). For t' in 0..N-1 evaluate every form and check each step on integers."""
import sys
sys.path.insert(0,'.')
from fractions import Fraction as F
from ub import search,helpers
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def isbottom(c): return c%9==1 and (c%288==244 or c%144==91 or c%288==82)
def replay(A0,info,N=300):
    for tp in range(N):
        ev=lambda f: f[0]+f[1]*tp
        x=ev(A0); Bv=x
        for lab,y in info:
            yv=ev(y)
            if lab[0]=='f': assert T(x)==yv
            elif lab[0]=='d': assert yv==2*x
            elif lab[0]=='o': assert yv%2==1 and T(yv)==x
            elif lab[0]=='B':
                c=lab[2]+lab[3]*tp
                assert isbottom(c) and c!=Bv and c>0
                assert (x==c and yv==9*c-1) or (yv==c and x==9*c-1)
            else: raise Exception(lab)
            x=yv
        assert x==9*Bv-1 and Bv%288==91
    return True
if __name__=='__main__':
    cases=[(5,2,r3,64) for r3 in (2,)]+[(5,3,r3,4096) for r3 in (1,2,6,9,10,11,14,15,20)]
    for s,q,r3,thr in cases:
        M2=2**s; r2=(-26*pow(81,-1,M2))%M2; M=M2*3**q
        r=next(x for x in range(r2,M,M2) if x%3**q==r3)
        A0=(91+288*r,288*M)
        for th in (64,thr):
            ok,info=search(A0,None,F(th),10**9,max(64,th*4),maxnodes=60000)
            if ok: break
        assert ok
        replay(A0,info)
        hs=helpers(info,A0)
        print('t = %d mod %d  B=%d+%d t\'  REPLAY OK (300 values)'%(r,M,A0[0],A0[1]))
        for h in hs: print('     helper row %d height %s ratio %s : c = %d + %d t\''%(h[0],h[1][1],h[2],h[3],h[4]))
