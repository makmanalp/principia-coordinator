#!/usr/bin/env python3
"""Extras for the two critique notes (stdlib). Dingus52.
(a) flat-E limit of the two-weight design of n-a39c4aa8e8 (E replaced by its Cauchy-Schwarz floor (1+z)^32/256).
(b) threshold L where L^13 <= 2^(3(d-d_*)L) for several quoted d.
(c) n-aae3c232f0 section 7 with other deadlines c*j (c=5,6,8,12): loss counts at j=12,14,16."""
import math
l2=math.log2; l3=lambda z: math.log(z)/math.log(3)
best=(9,0)
for i in range(120000,180000):
    x=i/100000; y=3**0.25*x
    M=max(4*l2(1+x), 4*l2(1+y)-1)
    d=(M-4*l3(x)-1)/3
    if d<best[0]: best=(d,x)
print("(a) flat-E two-weight floor: d=%.6f at x=%.5f, y=3^(1/4)x=%.5f ; note's d_*=0.938484 ; ideal (4H-1)/3=0.933274"%(best[0],best[1],3**0.25*best[1]))
dstar=0.938484341671
for d in (0.93849,0.9390,0.9400,0.9450,0.9500):
    g=3*(d-dstar); L=10.0
    for _ in range(200): L=13*l2(L)/g
    print("(b) d=%.5f: L^13 <= 2^(3(d-d_*)L) from L ~ %.3g, i.e. m=2^(3L) ~ 2^%.3g"%(d,L,3*L))
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def tau1(n,cap):
    t=0
    while n!=1 and t<=cap: n=T(n); t+=1
    return t if n==1 else 10**9
for j in (12,14,16):
    Nn=2**j; row=[]
    for c in (5,6,8,12):
        losses=late_par=0
        for n in range(Nn+1,2*Nn+1):
            tp=tau1(n,c*j)
            if tp>c*j: late_par+=1
            elif tau1(2*n-1,c*j+1)>c*j+1: losses+=1
        row.append("c=%d: losses %d (sqrt(j)*losses/N=%.4f), parents past deadline %d"%(c,losses,math.sqrt(j)*losses/Nn,late_par))
    print("(c) j=%d N=%d | "%(j,Nn)+" | ".join(row))
