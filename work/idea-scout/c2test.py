#!/usr/bin/env python3
"""Does the cylinder C_2 (B = 1370 mod 4096, B = 4420194274843909107949 mod 3^46) lie in a j=1 relay class?
Backward tree from 6B-1 to depth D on members of C_2; a relay is a row-0 source y=4c-1 < 4B-1 that is
prefix-live through its meeting clock.  Also lists the ternary relay classes a mod 3^k for i<=I (from j1.classes)."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from j1 import classes, preds, T
D=int(sys.argv[1]); I=int(sys.argv[2])
m3=3**46; r3=4420194274843909107949
# CRT
B0=next(r3+m3*k for k in range(4096) if (r3+m3*k)%4096==1370)
M=4096*m3
print("C2 base B0 % 144 =",B0%144, "a mod 3^9 =",((B0-10)//144)%3**9)
for s in (0,1,12345):
    B=B0+M*s; n=4*B-1; x=6*B-1
    fr=[z for z in preds(x) if z!=n]; found=[]
    for i in range(2,D+1):
        nf=[]
        for z in fr:
            if z<n and z%576==39:
                w=z; ok=True
                for _ in range(i):
                    w=T(w)
                    if w<z: ok=False;break
                if ok: found.append((i,z))
            if z<(n<<5): nf.extend(preds(z))
        fr=nf
    print("s=",s,"relays to depth",D,":",[(i,) for i,z in found])
tot=0
for i in range(8,I+1):
    res=classes(i)
    cl=set()
    for (rho,o) in res:
        y=rho+9*2**(i+5)*7; x=y
        for _ in range(i): x=T(x)
        B=(x+1)//6; a=(B-10)//144
        cl.add((a%3**(o-1),o-1))
    if cl:
        tot+=sum(3.0**-k for _,k in cl)
        print("i=",i,"classes (a mod 3^k, k):",sorted(cl)[:8],"count",len(cl),"cumulative ternary density %.3e"%tot)
