# General height-two game: caller B = 946+1152 q, q = seed + period*k, period = 3^t 2^m.
# Ternary splitting to 3^tmax first, then dyadic splitting to 2^mmax.  Tree lines: CLOSED seed period | wB | w9 ; OPEN seed period
# usage: h2g.py tmax mmax maxnodes slack cap outfile part nparts [seed:period ...]
import sys, time, random
sys.path.insert(0,'<repo>/work/think-6e216d6dc7b2')
from h2 import H2, word, concrete, rl, T
def fac(period):
    t=m=0
    while period%3==0: period//=3; t+=1
    while period%2==0: period//=2; m+=1
    assert period==1
    return t,m
class H2G(H2):
    def __init__(self,seed,period,extra=19):
        t,m=fac(period)
        self.a=7+m; self.c0=2+t; self.r0=946+1152*seed; self.M=1152*period
        self.use_wallet=False; self.imax=self.a+extra
def concrete_g(seed,period,wB,w9,ks):
    for k in ks:
        B=946+1152*(seed+period*k); ends=[]
        for x,w in ((B,wB),(9*B-1,w9)):
            for mv in w:
                if mv=='F': x=T(x)
                elif mv=='E': x=2*x
                elif mv=='O':
                    assert x%3==2; x=(2*x-1)//3; assert x%2==1
                else:
                    if mv=='N':
                        assert x%9==8; x=(x+1)//9
                    n=x
                    assert n>0 and ((n%144==91 and n%128!=43) or n%576==244),(mv,n)
                    assert 81000*n<16384000*B
                    if mv=='U': x=9*x-1
                assert x>0
            ends.append(x)
        assert ends[0]==ends[1]
def attempt(seed,period,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,80000),(slack,maxn)):
        mn=min(mn,maxn)
        g=H2G(seed,period); res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    concrete_g(seed,period,wB,w9,list(range(40))+[random.getrandbits(b) for b in (20,64,300) for _ in range(4)])
    return rl(res[1]),rl(res[2])
if __name__=="__main__":
    tmax,mmax,maxn=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); slack=float(sys.argv[4]); cap=float(sys.argv[5]); out=open(sys.argv[6],'a')
    part,nparts=int(sys.argv[7]),int(sys.argv[8])
    stack=[tuple(map(int,x.split(':'))) for x in sys.argv[9:]] or [(0,1)]
    t0=time.time(); nclosed=0; nopen=0; ntry=0
    while stack:
        seed,period=stack.pop()
        if time.time()-t0>cap:
            print("OPEN",seed,period,"(cap)",file=out,flush=True); nopen+=1; continue
        t,m=fac(period)
        # work split across processes at level 3^2: only handle classes with seed%9 %nparts == part once period>=9
        if period>=9 and (seed%9)%nparts!=part: continue
        w=None
        if period>=9 or nparts==1:
            ntry+=1; w=attempt(seed,period,maxn,slack)
        if w is not None:
            nclosed+=1; print("CLOSED",seed,period,"|",w[0],"|",w[1],file=out,flush=True)
        elif m==0 and t<tmax: stack.extend((seed+i*period,3*period) for i in (2,1,0))
        elif m<mmax: stack.extend((seed+i*period,2*period) for i in (1,0))
        else: print("OPEN",seed,period,file=out,flush=True); nopen+=1
        if ntry%200==0: print(f"# tried {ntry} closed {nclosed} open {nopen} stack {len(stack)} t={time.time()-t0:.0f}s",file=out,flush=True)
    print(f"END tried {ntry} closed {nclosed} open {nopen} t={time.time()-t0:.0f}s",file=out,flush=True)
