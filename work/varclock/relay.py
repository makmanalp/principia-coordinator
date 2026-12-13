"""Exact checks for the relay structure and the small exact shares (stdlib, Fractions)."""
import sys
sys.path.insert(0,'<repo>/work/varclock')
from relauto import *
from fractions import Fraction
def walk(st,word):
    for ch in word: st=step(st,'EO'.index(ch))
    return st
print("from J- =(2,2,1) [y=9z+2], y-word EEEE ->",walk((2,2,1),"EEEE"))
print("from J+ =(2,2,0) [z=9y+2], y-word EOOO ->",walk((2,2,0),"EOOO"))
for n in range(0,4):
    print(" L+ O^%d E O ->"%n,walk((1,2,0),"O"*n+"EO")," L+ O^%d E E ->"%n,walk((1,2,0),"O"*n+"EE"),
          "| L- O^%d E E ->"%n,walk((1,2,1),"O"*n+"EE")," L- O^%d E O ->"%n,walk((1,2,1),"O"*n+"EO"))
# exact share by solving the small confined systems
def exact(st,Mmax,Dmax):
    ok=lambda s: s[0]<=Mmax and abs(s[1])<=Dmax
    idx={st:0}; order=[st]; i=0
    while i<len(order):
        s=order[i]; i+=1
        for b in (0,1):
            t=step(s,b)
            if t!=MERGE and ok(t) and t not in idx: idx[t]=len(order); order.append(t)
    n=len(order)
    A=[[Fraction(0)]*(n+1) for _ in range(n)]
    for i,s in enumerate(order):
        A[i][i]+=1
        for b in (0,1):
            t=step(s,b)
            if t==MERGE: A[i][n]+=Fraction(1,2)
            elif t in idx: A[i][idx[t]]-=Fraction(1,2)
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0)
        A[c],A[p]=A[p],A[c]
        pv=A[c][c]; A[c]=[v/pv for v in A[c]]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[a-f*b for a,b in zip(A[r],A[c])]
    return n,A[0][n]
cell=walk(START,"EOO")
print("cell start state",cell)
for nm,st in (("node",(1,2,1)),("cell",cell)):
    for M,D in ((1,2),(2,2),(2,8)):
        print(nm,"m<=%d |d|<=%d:"%(M,D),exact(st,M,D))
