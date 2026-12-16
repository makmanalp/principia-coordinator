# TC "a first violation": sup over ternary roots z of sum of A_i over prefixes first violating d_i>=7i/4 at i,
# legal at z (V_i = z mod 3^i). Exact integers: key = 2^{d_i} V_i * 2^{-d_i} mod 3^i.
import sys
from collections import defaultdict
IM=int(sys.argv[1]) if len(sys.argv)>1 else 28
def run():
    # state: list of (d, P) with P = 2^d V (integer), cone through current length
    layer=[(0,0)]
    for i in range(1,IM+1):
        mod=3**i; nl=[]; mass=defaultdict(int); tot=0  # mass in units of 2^-dmax handled via fractions of 3^i 2^-d
        from fractions import Fraction as Fr
        byz=defaultdict(Fr)
        for d,P in layer:
            # need d_i < 7i/4 at a first violation; cone continuation d_i >= 7i/4; keep only d_i <= 7*IM/4
            for e in range(1,(7*IM)//4-d+1):
                dn=d+e; Pn=P*2**e+3**(i-1)   # 2^{dn} V_i = 2^e (2^d V_{i-1}) + 3^{i-1}
                if 4*dn>=7*i: nl.append((dn,Pn))
                else:
                    z=(Pn*pow(2,-dn,mod))%mod
                    byz[z]+=Fr(3**i,2**dn)
        layer=nl
        if byz:
            mx=max(byz.values()); tot=sum(byz.values())/mod
            print(i, "roots hit",len(byz),"sup_z A-mass %.3e"%float(mx),"Haar mean %.3e"%float(tot), "layer",len(layer))
        else: print(i,"none","layer",len(layer))
run()
