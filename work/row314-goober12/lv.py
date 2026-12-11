# Level game on row 314 own 1 / own 2 (Goober12). Exact integers.
# Rank: W(b) = C^level(cell(b)) * b on live row 314 (ThreeRow314Price.weight with a bounded price).
# Level 0 = gate-free cells (no helper). A cell closes at level 1+max(levels of its gates) when a meet word exists
# whose gates all lie UNIFORMLY in already closed cells (dyadic cells h mod 2^p) of classes o1/o25/o26, off the special class.
# Gate offset capped e <= r0<<E and slope be <= M<<E, so C = 2^(E+1) works (finite number of levels).
# usage: lv.py cls E mmax maxnodes slack cap outfile closedfile...
import sys, time, random, os, json
sys.path.insert(0,'<repo>/work/think-046038e8269f')
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
sys.path.insert(0,'<repo>/work/price-game-dunce4')
from meet import Game, rl
from split import classify
from pg import cname, run, word, fac
from fractions import Fraction
OPENCL=('o1','o25','o26')
ROOT={'o1':(0,2),'o26':(3,16),'o25':(7,8)}
closed={}   # (p, res) -> level ; cell h = res mod 2^p
PS=set()
def load(fn):
    if not os.path.exists(fn): return
    for ln in open(fn):
        if ln.startswith('C '):
            _,p,res,lv=ln.split()[:4]; closed[(int(p),int(res))]=int(lv); PS.add(int(p))
def lookup(e,be):
    # family n=e+be*k, be=2^i 3^c. returns level or None
    if e%288!=82 or be%288: return None
    h0=(e-82)//288; sb=be//288; v=(sb&-sb).bit_length()-1
    for p in PS:
        if p<=v:
            l=closed.get((p,h0%(1<<p)))
            if l is not None: return l
    return None
def gate_ok(e,be,r0,M,E):
    if e>(r0<<E) or be>(M<<E): return None
    cj=cname(classify(e,be))
    if cj not in OPENCL: return None
    h0=(e-82)//288; sb=be//288
    from math import gcd
    g=gcd(sb,32768)
    if h0%g==20871%g: return None      # may meet the special class
    return lookup(e,be)
class G(Game):
    def __init__(self,seed,period,E,extra=19):
        t,m=fac(period)
        self.a=5+m; self.c0=2+t; self.r0=82+288*seed; self.M=288*period
        self.use_wallet=False; self.imax=self.a+extra; self.E=E
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        return gate_ok(e,(1<<i)*3**c,self.r0,self.M,self.E) is not None
def replay(seed,period,wB,w9,E):
    r0=82+288*seed; M=288*period
    g0=run(r0,wB,w9); g1=run(r0+M,wB,w9); info=[]; lv=0
    for e,n1 in zip(g0,g1):
        be=n1-e; l=gate_ok(e,be,r0,M,E); assert l is not None,(e,be)
        lv=max(lv,l+1); info.append((e,be,l))
    for k in list(range(2,12))+[random.getrandbits(bb) for bb in (20,64,300) for _ in range(2)]:
        gs=run(r0+M*k,wB,w9)
        for (e,be,l),n in zip(info,gs): assert n==e+be*k
    return info,lv
def attempt(seed,period,E,maxn,slack):
    for sl,mn in ((6.0,20000),(slack,maxn)):
        g=G(seed,period,E); res=g.search(sl,min(mn,maxn))
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    info,lv=replay(seed,period,wB,w9,E)
    return rl(res[1]),rl(res[2]),info,lv
if __name__=="__main__":
    ci=sys.argv[1]; E=int(sys.argv[2]); mmax=int(sys.argv[3]); maxn=int(sys.argv[4]); slack=float(sys.argv[5]); cap=float(sys.argv[6])
    outfn=sys.argv[7]
    for fn in sys.argv[8:]: load(fn)
    prev=dict(closed)
    out=open(outfn,'a'); random.seed(7)
    s0,p0=ROOT[ci]; stack=[(s0,p0)]; t0=time.time(); cm=Fraction(0); op=Fraction(0); nc=nt=0; hist={}
    while stack:
        nxt=[]
        for seed,period in stack:
            share=Fraction(p0,period); m=fac(period)[1]
            if (m,seed) in prev:
                cm+=share; nc+=1; hist[prev[(m,seed)]]=hist.get(prev[(m,seed)],Fraction(0))+share; continue
            if time.time()-t0>cap:
                print("OPEN",seed,period,"(cap)",file=out,flush=True); op+=share; continue
            nt+=1; w=attempt(seed,period,E,maxn,slack)
            if w is not None:
                nc+=1; cm+=share; lv=w[3]; hist[lv]=hist.get(lv,Fraction(0))+share
                closed[(m,seed)]=lv; PS.add(m)
                print("C",m,seed,lv,ci,"|",w[0],"|",w[1],"| gates",w[2],file=out,flush=True)
            elif m<mmax: nxt.extend((seed+i*period,2*period) for i in range(2))
            else: print("OPEN",seed,period,file=out,flush=True); op+=share
        print(f"# level done: tried {nt} closed {nc} share {float(cm):.5f} open-final {float(op):.5f} pending {len(nxt)} levels {[(k,float(v)) for k,v in sorted(hist.items())]} t={time.time()-t0:.0f}s",file=out,flush=True)
        stack=nxt
    print(f"END cls={ci} E={E} mmax={mmax} tried {nt} closed {nc} share {float(cm):.6f} ({cm}) levels {[(k,str(v)) for k,v in sorted(hist.items())]} t={time.time()-t0:.0f}s",file=out,flush=True)
