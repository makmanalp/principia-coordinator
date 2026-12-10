import sys,time
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *
sys.setrecursionlimit(10000)
q=25;j0=12461479;a0=15986735
def live0(B):
    n=4*B-1;x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
hits=[];tot=0
for u in range(0,60000):
    s=2+3**9*u; a=a0+3**16*s; B=10+144*a
    tot+=1
    if live0(B): hits.append(u)
print('request-0 live among u<60000:',len(hits),hits[:12])
for u in hits[:6]:
    s=2+3**9*u; a=a0+3**16*s; j=j0+2**q*s; B=10+144*a; c=10+144*j
    t0=time.time()
    rc=[r for r in live_rows(c) if r[1] is None]; rb=[r for r in live_rows(B) if r[1] is None]
    assert it(c,29)==152+2187*a and it(9*c-1,29)==2+27*a and c<B
    t,d=test4(B)
    print('u',u,'a',a,'B',B,'bits',B.bit_length(),'c',c,'c live rows',[r[0] for r in rc],'B live rows',[r[0] for r in rb],'test4',t,d,'%.0fs'%(time.time()-t0),flush=True)
