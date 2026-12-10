# joint parity extensions: y2 = alpha*y1 + kappa (alpha 2-adic unit). advantage = o1(r)-o2(r).
# For each r report max/min advantage over y1 mod 2^r, and whether max-attaining cylinders are merged.
from fractions import Fraction
import sys
def run(al_n, al_d, ka_n, ka_d, R=20):
    MOD = 1 << (R+2)
    inv = lambda d: pow(d, -1, MOD)
    out=[]
    best=(0,0)
    mx=[-99]*(R+1); mn=[99]*(R+1)
    for u in range(1<<R):
        a=u; b=(al_n*inv(al_d)*u + ka_n*inv(ka_d))%MOD
        adv=0
        for j in range(1,R+1):
            pa=a&1; pb=b&1
            a=((3*a+1)>>1) if pa else a>>1
            b=(((3*b+1)%(MOD<<1))>>1) if pb else b>>1   # b mod shrinking precision: fine for parities up to R
            adv+=pa-pb
            if adv>mx[j]: mx[j]=adv
            if adv<mn[j]: mn[j]=adv
    return mx[1:],mn[1:]
for (an,ad,kn,kd) in [(3,1,1,1),(1,1,1,1),(1,1,2,1),(9,1,4,1),(3,1,5,1),(5,1,0,1),(1,3,1,3),(-1,1,0,1),(3,1,-1,1),(1,1,0,1),(9,1,5,1),(3,2+1,0,1)]:
    mx,mn=run(an,ad,kn,kd,int(sys.argv[1]) if len(sys.argv)>1 else 18)
    print((an,ad,kn,kd),'max',mx[-1],'min',mn[-1],'| max by r',mx[::3])
