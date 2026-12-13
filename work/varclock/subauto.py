"""Exact share of the regular family accepted by a finite sub-automaton:
states with m<=Mmax, |d|<=Dmax reachable from the start; leaving the set = reject.
Hitting probability of MERGE solved exactly over Fractions."""
import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from fractions import Fraction
def sub(start,Mmax,Dmax):
    ok=lambda s: s[0]<=Mmax and abs(s[1])<=Dmax
    seen={start:0}; order=[start]; i=0
    while i<len(order):
        s=order[i]; i+=1
        for b in (0,1):
            t=step(s,b)
            if t!=MERGE and ok(t) and t not in seen:
                seen[t]=len(order); order.append(t)
    n=len(order)
    # x_i = 1/2 sum x_succ ; solve (I - P) x = c
    A=[dict() for _ in range(n)]; c=[Fraction(0)]*n
    for i,s in enumerate(order):
        A[i][i]=Fraction(1)
        for b in (0,1):
            t=step(s,b)
            if t==MERGE: c[i]+=Fraction(1,2)
            elif t in seen:
                j=seen[t]; A[i][j]=A[i].get(j,Fraction(0))-Fraction(1,2)
    # gaussian elimination (sparse dict rows)
    for col in range(n):
        piv=None
        for r in range(col,n):
            if A[r].get(col,0)!=0: piv=r;break
        if piv is None: raise SystemExit("singular (closed loop without exit)")
        A[col],A[piv]=A[piv],A[col]; c[col],c[piv]=c[piv],c[col]
        pv=A[col][col]
        for r in range(n):
            if r!=col and A[r].get(col,0)!=0:
                f=A[r][col]/pv
                for k,v in A[col].items():
                    nv=A[r].get(k,Fraction(0))-f*v
                    if nv==0: A[r].pop(k,None)
                    else: A[r][k]=nv
                c[r]-=f*c[col]
    x=[c[i]/A[i][i] for i in range(n)]
    return n,x[0]
if __name__=="__main__":
    cell=step(step(START,0),1)
    for name,st in (("node 87/97 cell, state (1,2,1): y7=3z7+2",(1,2,1)),("#77 cell y=6 mod 8, state (2,-5,0)",cell)):
        print(name)
        for Mmax,Dmax in ((1,2),(2,2),(2,8),(3,32),(4,128),(5,512),(6,2048)):
            n,p=sub(st,Mmax,Dmax)
            print(f"  m<={Mmax} |d|<={Dmax}: states {n:4d}  share = {p} ~ {float(p):.6f}" if len(str(p))<60 else f"  m<={Mmax} |d|<={Dmax}: states {n:4d}  share ~ {float(p):.6f}")
