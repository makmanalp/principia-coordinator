import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
from fractions import Fraction as Fr
from g import *
from germ import kstar
def cell(u2,u3,n,m):
    k2=kstar(u2,n); M3=3**m
    k3=((u3-59)//9*pow(16,-1,M3))%M3 if m>0 else 0
    assert (u3-59)%9==0
    # CRT
    k=(k2+ (1<<n)*(((k3-k2)*pow(1<<n,-1,M3))%M3)) if m>0 else k2
    a=59+144*k; s=(144<<n)*M3
    assert (a*u2.denominator-u2.numerator)%(1<<(n+4))==0 and (a-u3)%(9*M3)==0
    return a,s
for (u2,u3,name) in [(Fr(-13,9),5,"u2=-13/9,u3=5 (c->1)"),(Fr(-13,9),-103,"u2=-13/9,u3=-103 (c->-17)"),(Fr(-13,9),59,"u2=-13/9,u3=59"),(Fr(-13,9),-13-9*10**6,"u2=-13/9,u3 arbitrary")]:
    out=[]
    for n in (20,40):
        for m in (2,4,6,8,10,12,14,16):
            a,s=cell(u2,u3,n,m)
            r=leaf(a,s,3000,2)
            out.append(f"n{n}m{m}:{'OPEN' if r is None else r[0]+':'+'/'.join(r[1:])[:40]}")
    print(name); print("   "," ".join(out),flush=True)
