import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from inst import live0
from nat2 import *
sb,ss,pb,ps=rays[3447]
q=25;j0=12461479;a0=15986735
n=0;r4=0;bad=[];flags={}
for u in range(60000):
    s=2+3**9*u; a=a0+3**16*s; B=10+144*a
    if not live0(B): continue
    n+=1
    j=j0+2**q*s; c=10+144*j
    # literal liveness of c on ray 3447
    assert (c-pb)%ps==0
    sig=sb+ss*((c-pb)//ps); x=sig; ok=True
    for f in range(sig.bit_length()+1):
        if 0<x<sig: ok=False;break
        x=T(x)
    assert ok and c<B and it(c,29)==152+2187*a and it(9*c-1,29)==2+27*a
    t,d=test4(B)
    if not t: r4+=1
    else: bad.append((u,d))
    for k,v in d.items(): flags[k]=flags.get(k,0)+v
print('live members',n,'Residual4:',r4,'not R4:',bad[:5],'flag counts',flags,'max B bits',B.bit_length())
