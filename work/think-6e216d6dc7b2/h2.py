# Height-two (row 314) coverage game for q = 625 mod 2187, mirror of HeightTwoChainKernel.valid.
# Caller B = 946+1152 q, q = seed + period*k, period = 2187*2^m  =>  B = r0 + 2^a 3^9 k, a = 7+m.
# Sites (gates) c = e + 2^i 3^c k must be `ordinary` and 81000 c < 16384000 B termwise.
# usage: h2.py mmax maxnodes slack cap outfile [j0:m ...]
import sys, time, math, random
from fractions import Fraction
sys.path.insert(0,'<repo>/work/think-046038e8269f')
import meet
from meet import Game, rl
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def avoids(a,b,m,r):
    g=math.gcd(b,m); return a%g!=r%g
def ordinary(c,s):
    if c%144==91 and s%144==0 and avoids(c,s,128,43): return True
    if c%576==244 and s%576==0: return True
    return False
class H2(Game):
    def __init__(self,a,r,extra=19):
        self.a=a; self.c0=9; self.r0=r; self.M=(1<<a)*3**9
        self.use_wallet=False; self.imax=a+extra
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        be=(1<<i)*3**c
        return ordinary(e,be) and 81000*e<16384000*self.r0 and 81000*be<=16384000*self.M
def word(p): return ''.join(m for m,_,_ in p)
def concrete(a,r,wB,w9,ks):
    for k in ks:
        B=r+(1<<a)*3**9*k
        assert B%1152==946
        ends=[]
        for x,w in ((B,wB),(9*B-1,w9)):
            for m in w:
                if m=='F': x=T(x)
                elif m=='E': x=2*x
                elif m=='O':
                    assert x%3==2; x=(2*x-1)//3; assert x%2==1
                else:
                    if m=='N':
                        assert x%9==8; x=(x+1)//9
                    n=x
                    assert n>0 and ((n%144==91 and n%128!=43) or n%576==244),(m,n)
                    assert 81000*n<16384000*B
                    if m=='U': x=9*x-1
                assert x>0
            ends.append(x)
        assert ends[0]==ends[1]
def attempt(a,r,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,80000),(slack,maxn)):
        if mn>maxn: mn=maxn
        g=H2(a,r)
        res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    ks=list(range(64))+[random.getrandbits(b) for b in (20,64,300) for _ in range(5)]
    concrete(a,r,wB,w9,ks)
    return rl(res[1]),rl(res[2])
def root_classes():
    return [(j,8) for j in range(256) if j%8==2 and j%128!=34 and j!=194]
if __name__=="__main__":
    mmax=int(sys.argv[1]); maxn=int(sys.argv[2]); slack=float(sys.argv[3]); cap=float(sys.argv[4]); out=open(sys.argv[5],'a')
    openl=[tuple(map(int,t.split(':'))) for t in sys.argv[6:]] or root_classes()
    t0=time.time(); cm=Fraction(0); tot=sum(Fraction(1,1<<m) for _,m in openl)
    m=min(mm for _,mm in openl)
    while True:
        nxt=[]; nc=0
        for (j0,mm) in openl:
            if mm>m or time.time()-t0>cap: nxt.append((j0,mm)); continue
            r=946+1152*(625+2187*j0); a=7+mm
            w=attempt(a,r,maxn,slack)
            if w is None: nxt.append((j0,mm))
            else:
                nc+=1; cm+=Fraction(1,1<<mm)
                print("CLOSED",mm,j0,"|",w[0],"|",w[1],file=out,flush=True)
        print(f"DEPTH m={m}: tried {len(openl)} closed {nc} open {len(nxt)} closed-share {float(cm/tot):.6f} t={time.time()-t0:.0f}s",file=out,flush=True)
        if not nxt: print("ALL CLOSED",file=out,flush=True); break
        if time.time()-t0>cap or m>=mmax:
            for (j0,mm) in nxt: print("OPEN",mm,j0,file=out,flush=True)
            break
        openl=[x for (j0,mm) in nxt for x in ([(j0,mm+1),(j0+(1<<mm),mm+1)] if mm==m else [(j0,mm)])]
        m+=1
    print("END",file=out,flush=True)
