import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
K=196609
def orb(x):
    s=[x]
    while x!=1: x=T(x); s.append(x)
    return s
def live0(B):
    n=4*B-1;x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
nS=n0=small=0; bad=0
for k in range(20000):
    B=10+144*k
    if not any(r[1] is None for r in live_rows(B)): continue
    nS+=1; n0+=live0(B)
    n=4*B-1
    assert T(T(n))==9*B-1 and T(B)==(n+1)//8
    if B<K:
        small+=1; a=orb(B); b=orb(9*B-1)   # both reach 1 => meet
print("S members k<20000:",nS,"of which via ray 0 (4B-1 survives):",n0,"S members below K:",small,"all reach 1 on both arms")
