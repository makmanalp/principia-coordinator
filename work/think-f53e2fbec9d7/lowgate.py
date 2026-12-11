#!/usr/bin/env python3
"""Lower-arm gate test on S ∩ C_2 ∩ Residual4 members (exact integers).
For B in C_2 with L bits, row-0 live, test4 false: search the inverse tree of the lower orbit T^j(B), j<=J,
for a row-0 source z = 4c-1 (z = 39 mod 576, z < 4B, B/K < z) with c row-0 live; report whether c is funded
(c <= B/K, or its orbit reaches <= B/K within 20L steps).   usage: lowgate.py L J D [maxmembers]"""
import sys
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
sys.path.insert(0,"<repo>/work/think-f53e2fbec9d7")
from c2 import B0, M, T
import t4
K=196609
def live0(c):
    n=4*c-1; x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def funded(c,B,steps):
    x=c
    for _ in range(steps):
        if K*x<=B: return True
        x=T(x)
    return False
L=int(sys.argv[1]); J=int(sys.argv[2]); D=int(sys.argv[3]); mx=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
lo=(2**L-B0)//M+1; hi=(2**(L+1)-B0)//M
st=dict(C2=0,S=0,R4=0,gate=0,gate_funded=0,gate_strip=0)
for s in range(lo,hi+1):
    B=B0+M*s; st['C2']+=1
    if not live0(B): continue
    st['S']+=1
    if t4.test4(B)[0]: continue
    st['R4']+=1
    if st['R4']>mx: break
    lim=B//K; found=[]; x=B; seen=set()
    orbit=[]
    for j in range(J+1): orbit.append(x); x=T(x)
    oset=set(orbit)
    for j,x0 in enumerate(orbit):
        fr=[x0]
        for d in range(D):
            nf=[]
            for z in fr:
                for p in ((2*z,)+(((2*z-1)//3,) if z%3==2 else ())):
                    if p in oset or p in seen or p<=lim or p>(B<<6): continue
                    seen.add(p)
                    if p%576==39 and p<4*B and live0((p+1)//4): found.append((j,d+1,p))
                    nf.append(p)
            fr=nf
    if found:
        st['gate']+=1
        cs=[(p+1)//4 for _,_,p in found]
        if any(K*c<=B for c in cs): st['gate_strip']+=1
        if any(funded(c,B,20*L) for c in cs): st['gate_funded']+=1
        print("B bits",B.bit_length(),"s",s,"gates",[(j,d,"c/B=%.2e"%(((p+1)//4)/B)) for j,d,p in found][:4],flush=True)
print(L,J,D,st)
