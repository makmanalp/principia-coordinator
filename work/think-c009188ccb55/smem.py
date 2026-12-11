# gap-three inputs: S / Residual4 membership vs equal-clock meeting
import sys; sys.path.insert(0,'<repo>/work/think-c009188ccb55')
import sys,random
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat2 import *   # rays, T, it, live_rows, test4
from chain import child, run
sys.setrecursionlimit(100000)
def sigma(x):
    n=0
    while x!=1: x=T(x); n+=1
    return n
def live0(B):
    n=4*B-1;x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
mode=sys.argv[1]
k0=(-4*pow(27,-1,512))%512
def stats(B):
    sa,sb=sigma(B),sigma(9*B-1)
    hit,meet=run(9*B-1,B,2,-1,max(sa,sb)+3)
    return sa,sb,hit,meet
def h_of(B):
    m=4+27*((B-10)//144); h=0
    while m%2==0: m//=2; h+=1
    return h-9
acc={}
def add(key,B,full):
    sa,sb,hit,meet=stats(B)
    a=acc.setdefault(key,dict(n=0,meet=0,hit=0,inwin=0,ex=[]))
    a['n']+=1; a['meet']+=meet is not None; a['hit']+=hit is not None
    W=(4*B-1).bit_length()+1
    a['inwin']+= (meet is not None and meet<=W)
    if meet is None and len(a['ex'])<4: a['ex'].append((B,h_of(B),sa,sb))
if mode=='small':
    TT=int(sys.argv[2])
    for t in range(TT):
        k=k0+512*t; B=10+144*k
        rows=[r for r in live_rows(B) if r[1] is None]
        inS=bool(rows)
        if inS:
            r4=not test4(B)[0]
            add('S',B,1); add('S&R4' if r4 else 'S\\R4',B,1)
            if live0(B): add('S0',B,1)
        elif t%50==0: add('all(sample)',B,1)
else:
    bits=int(sys.argv[2]); cand=int(sys.argv[3]); random.seed(bits)
    for i in range(cand):
        t=random.getrandbits(bits-17); k=k0+512*t; B=10+144*k
        if any(r[1] is None for r in live_rows(B)):
            r4=not test4(B)[0]
            add('S',B,0); add('S&R4' if r4 else 'S\\R4',B,0)
        else: add("notS",B,0)
for k,a in acc.items():
    n=a['n']; print(mode,sys.argv[2],k,'n',n,'equal-clock meet',a['meet'],'(%.3f)'%(a['meet']/n),'chain (0,0) hit',a['hit'],'meet within window',a['inwin'],'non-meeting ex (B,h,sigB,sig9B-1)',a['ex'][:3],flush=True)
