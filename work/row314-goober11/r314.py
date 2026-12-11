# Row-314 internal gate-book game (Goober11). Exact integers.
# Caller B = 82+288h, h = seed+period*k, period = 3^t 2^m.  Gates n = e+2^i3^c k must be uniformly Cheap7 row 314 with
#   own height in BELOW (then n <= 2^R * B termwise), or own height in SAME (then n < B termwise: e<r0, slope<=M).
# Optional EXTRA row-224 heights allowed at ratio 2^R (off by default).
# usage: r314.py own BELOW SAME R tmax mmax maxnodes slack cap outfile   (BELOW/SAME like 1,3 or -)
import sys, time, random
sys.path.insert(0,'<repo>/work/think-046038e8269f')
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
import meet
from meet import Game, rl
from split import classify
from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x): return (x & -x).bit_length()-1
def cheap314(b):
    if b%288==82:
        h=b//288
        if (46+162*h)%64!=0 and (56+216*h)%128!=0 and (3*b-278)%2**22!=0: return v2(46+162*h)
    return None
ROOT={1:(0,2),2:(3,4),3:(5,8),4:(1,16),5:(9,32)}
def fac(period):
    t=m=0
    while period%3==0: period//=3; t+=1
    while period%2==0: period//=2; m+=1
    assert period==1
    return t,m
class G(Game):
    def __init__(self,seed,period,BELOW,SAME,R,extra=int(__import__("os").environ.get("EXTRA","19"))):
        t,m=fac(period)
        self.a=5+m; self.c0=2+t; self.r0=82+288*seed; self.M=288*period
        self.use_wallet=False; self.imax=self.a+extra; self.BELOW=BELOW; self.SAME=SAME; self.R=R
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        be=(1<<i)*3**c
        cl=classify(e,be)
        if cl is None or cl[0]!='314': return False
        if cl[1] in self.BELOW: return be<=(self.M<<self.R) and e<=(self.r0<<self.R)
        if cl[1] in self.SAME: return be<=self.M and e<self.r0
        return False
def word(p): return ''.join(m for m,_,_ in p)
def replay(seed,period,wB,w9,ks,BELOW,SAME,R):
    mx=Fraction(0); seen={}
    for k in ks:
        B=82+288*(seed+period*k); ends=[]
        for x,w in ((B,wB),(9*B-1,w9)):
            for mv in w:
                if mv=='F': x=T(x)
                elif mv=='E': x=2*x
                elif mv=='O':
                    assert x%3==2; x=(2*x-1)//3; assert x%2==1
                else:
                    if mv=='N':
                        assert x%9==8; x=(x+1)//9
                    n=x; o=cheap314(n)
                    assert n>0 and n%9==1 and o is not None,(mv,n)
                    if o in BELOW: assert n<=(B<<R)
                    else:
                        assert o in SAME and n<B
                    mx=max(mx,Fraction(n,B)); seen[o]=seen.get(o,0)+(k==ks[0])
                    if mv=='U': x=9*x-1
                assert x>0
            ends.append(x)
        assert ends[0]==ends[1]
    return mx,seen
def attempt(seed,period,BELOW,SAME,R,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,80000),(slack,maxn)):
        mn=min(mn,maxn)
        g=G(seed,period,BELOW,SAME,R); res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    mx,seen=replay(seed,period,wB,w9,list(range(40))+[random.getrandbits(b) for b in (20,64,300) for _ in range(4)],BELOW,SAME,R)
    return rl(res[1]),rl(res[2]),mx,seen
def ps(x): return set() if x=='-' else set(map(int,x.split(',')))
if __name__=="__main__":
    own=int(sys.argv[1]); BELOW=ps(sys.argv[2]); SAME=ps(sys.argv[3]); R=int(sys.argv[4])
    tmax,mmax,maxn=int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7]); slack=float(sys.argv[8]); cap=float(sys.argv[9]); out=open(sys.argv[10],'a')
    random.seed(7)
    s0,p0=ROOT[own]; m0=fac(p0)[1]
    stack=[(s0,p0)]; t0=time.time(); cm=Fraction(0); op=Fraction(0); nc=nt=0; gates={}; mxall=Fraction(0)
    # breadth-first by level so the cap cuts evenly
    while stack:
        nxt=[]
        for seed,period in stack:
            share=Fraction(p0,period)
            if time.time()-t0>cap:
                print("OPEN",seed,period,"(cap)",file=out,flush=True); op+=share; continue
            nt+=1; w=attempt(seed,period,BELOW,SAME,R,maxn,slack)
            t,m=fac(period)
            if w is not None:
                nc+=1; cm+=share; mxall=max(mxall,w[2])
                for o,c in w[3].items(): gates[o]=gates.get(o,0)+c
                print("CLOSED",seed,period,"|",w[0],"|",w[1],"| ratio %.3f"%float(w[2]),sorted(w[3].items()),file=out,flush=True)
            elif m==m0 and t<tmax: nxt.extend((seed+i*period,3*period) for i in range(3))
            elif m<mmax: nxt.extend((seed+i*period,2*period) for i in range(2))
            else: print("OPEN",seed,period,file=out,flush=True); op+=share
        print(f"# level done: tried {nt} closed {nc} share {float(cm):.5f} open-final {float(op):.5f} pending {len(nxt)} gates {sorted(gates.items())} maxratio {float(mxall):.1f} t={time.time()-t0:.0f}s",file=out,flush=True)
        stack=nxt
    print(f"END own={own} BELOW={sorted(BELOW)} SAME={sorted(SAME)} R={R} tried {nt} closed {nc} share {float(cm):.6f} ({cm}) t={time.time()-t0:.0f}s",file=out,flush=True)
