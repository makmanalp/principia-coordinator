import sys,random
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat import rays,T
random.seed(7)
rs=[(sb,ss,pb,ps) for (sb,ss,pb,ps) in rays if ps>0]
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
for L in map(int,sys.argv[2:]):
    s0=sany=only=0; N=int(sys.argv[1])
    for _ in range(N):
        B=random.randrange(1<<L,1<<(L+1)); B+= (10-B)%144
        l0=live(4*B-1) if B>=154 else False
        other=False
        if not l0:
            for sb,ss,pb,ps in rs[1:]:
                if pb<=B and (B-pb)%ps==0 and live(sb+ss*((B-pb)//ps)): other=True; break
        s0+=l0; only+=other
    print('L',L,'samples',N,'row0-live',s0,'in S only via other rows',only,flush=True)
