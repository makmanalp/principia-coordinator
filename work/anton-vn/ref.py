#!/usr/bin/env python3
"""Stdlib exact reference (Sorbet117) for anton's inequality V_n-V_{n+1}>=E_n (n-05a35c1522).
usage: ref.py q lgN NMAX   -> same columns as ./fast (first 5 numbers: n, Y_n, M, E, V as floats of exact Fractions;
plus E_head, V_head for y<=Y_n).  p_0=1/x on odd 3<=x<=N; R_q(y)=(3y+q*2^v)/4; drop half-integers and powers of 2; sites>N dropped."""
import sys
from fractions import Fraction as F
def R(y,q):
    v=y&-y; z=3*y+q*v
    return None if z&3 else z>>2
def main():
    q=int(sys.argv[1]); N=1<<int(sys.argv[2]); NM=int(sys.argv[3])
    p={x:F(1,x) for x in range(3,N+1,2)}
    Y=N
    for n in range(NM+1):
        M=sum(p.values()); E=sum(v*v for v in p.values())
        V=sum((((y&-y).bit_length()+1)**2)*v*v for y,v in p.items())
        Eh=sum(v*v for y,v in p.items() if y<=Y); Vh=sum((((y&-y).bit_length()+1)**2)*v*v for y,v in p.items() if y<=Y)
        print(n,Y,float(M),float(E),float(V),float(Eh),float(Vh))
        new={}
        for x,v in p.items():
            y=R(x,q)
            if y is None or y&(y-1)==0 or y>N: continue
            new[y]=new.get(y,0)+v
        p=new
        Y=Y*3//4 if q>=0 else Y*2//3
main()
