#!/usr/bin/env python3
"""Row (3;1,3) u side at rational point pairs (u2 in Z_2, u3 in Z_3): cell k = k2 mod 2^n, k = k3 mod 3^m.
usage: points.py WORKDIR n m smax limit  ; scans u2=-13/9, u3 = P/Q small"""
import sys
from fractions import Fraction as F
sys.path.insert(0,sys.argv[1])
from fork import moves
from collections import deque
def closes(u0,M,smax,limit):
    seen={(u0,M)}; dq=deque([(u0,M,"")])
    while dq:
        x0,s,w=dq.popleft()
        if x0>0 and 19*x0<u0 and 19*s<=M: return w,True,len(seen)
        for y0,t,l in moves(x0,s,u0,M):
            if t>smax*M or (y0,t) in seen: continue
            seen.add((y0,t)); dq.append((y0,t,w+l))
            if len(seen)>limit: return None,False,len(seen)
    return None,True,len(seen)
def cell(u2,u3,n,m):
    A=1<<n; B=3**m
    k2=((u2.numerator-59*u2.denominator)*pow(u2.denominator*144//16,-1,A)//16)%A if (u2.numerator-59*u2.denominator)%16==0 else None
    num=u3.numerator-59*u3.denominator
    if num%9 or k2 is None: return None
    k3=(num//9*pow(u3.denominator*16,-1,B))%B
    k=(k2*B*pow(B,-1,A)+k3*A*pow(A,-1,B))%(A*B)
    return 59+144*k,144*A*B
if __name__=="__main__":
    n,m,smax,limit=map(int,sys.argv[2:6]); u2=F(-13,9)
    res=[]
    for Q in (1,2,4,5,7,8):
        for P in range(-80,81):
            if P%Q==0 and Q>1 and F(P,Q).denominator!=Q: continue
            u3=F(P,Q)
            if u3.denominator!=Q: continue
            c=cell(u2,u3,n,m)
            if c is None: continue
            w,exh,sz=closes(c[0],c[1],smax,limit)
            res.append((u3,w,exh,sz))
            if w is None: print("OPEN",u3,"k3 mod 3:",((u3.numerator-59*u3.denominator)//9*pow(u3.denominator*16,-1,27))%27,"exhausted",exh,"reach",sz,flush=True)
    print("tested",len(res),"open",sum(1 for r in res if r[1] is None))
    lens=sorted(len(r[1]) for r in res if r[1]); print("closing word lengths: median",lens[len(lens)//2],"max",lens[-1])
