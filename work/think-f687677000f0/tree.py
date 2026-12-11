# Exact dyadic split tree for row 224 at one height h, with Dimwit2's exact-priced meet game.
# Node = (a, r) : B = r mod 2^a*27 (r < 2^a*27), all B = 2^a*27*z + r, z>=0.  Closed iff a meet word verifies (affine + concrete).
# usage: tree.py h amax maxnodes capsec out [slack]
import sys, os, time, random
sys.path.insert(0,'<repo>/work/think-046038e8269f')
from meet import *
import verify
verify.C0=3
h=int(sys.argv[1]); amax=int(sys.argv[2]); maxn=int(sys.argv[3]); cap=float(sys.argv[4]); out=open(sys.argv[5],'a')
slack=float(sys.argv[6]) if len(sys.argv)>6 else 4.0
# height h: B=244+288k, v2(56+72k)=h  <=> B-20 = 2^(h+2)*odd  <=> B = 20+2^(h+2) mod 2^(h+3)
a0=h+3
roots=[]
for res in (1,10,19):
    r=(20+(1<<(h+2)))%(1<<a0)
    while r%27!=res: r+=1<<a0
    roots.append((a0,r))
def word(p): return ''.join(m for m,_,_ in p)
def attempt(a,r):
    try: g=Game(-r,a,r%27,False,None,3)
    except AssertionError: return None,'price'
    assert g.r0==r,(g.r0,r)
    res=g.search(slack,maxn)
    if res[0]!='meet': return None,res[3]
    wB,w9=word(res[1]),word(res[2])
    verify.affine(-r,a,wB,w9,'meet',r%27)
    for z in list(range(40))+[random.getrandbits(k) for k in (20,64,300)]: verify.concrete(-r,a,wB,w9,z,'meet',r%27)
    return (rl(res[1]),rl(res[2])),res[3]
t0=time.time(); openl=roots; closedm=0.0
from fractions import Fraction
closedm=Fraction(0)
for a in range(a0,amax+1):
    nxt=[]; nc=0
    for (aa,r) in openl:
        if time.time()-t0>cap: nxt.append((aa,r)); continue
        w,n=attempt(aa,r)
        if w is None: nxt.append((aa,r))
        else:
            nc+=1; closedm+=Fraction(1,3*2**(aa-a0))
            print("CLOSED",aa,r,"|",w[0],"|",w[1],file=out,flush=True)
    print(f"DEPTH a={a}: tried {len(openl)} closed {nc} open {len(nxt)} closed-share {float(closedm):.6f} t={time.time()-t0:.0f}s",file=out,flush=True)
    if not nxt: print("WHOLE HEIGHT CLOSED",file=out,flush=True); break
    if time.time()-t0>cap or a==amax:
        for (aa,r) in nxt: print("OPEN",aa,r,file=out,flush=True)
        break
    M=(1<<a)*27
    openl=[(a+1,x) for (aa,r) in nxt for x in (r,r+M)]
    # r+M changes residue mod 27; renormalise: child classes are B mod 2^(a+1) in {r, r+2^a} with same res27
    openl=[]
    for (aa,r) in nxt:
        for b in (r%(1<<a), r%(1<<a)+(1<<a)):
            x=b
            while x%27!=r%27: x+=1<<(a+1)
            openl.append((a+1,x))
print("END",file=out,flush=True)
