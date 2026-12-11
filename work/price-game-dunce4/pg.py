# Price-assignment coverage game inside row 314 (Dunce4). Exact integers.
# Caller B = 82+288h, h = seed+period*k (k>=0), slope M = 288*period.  Gates n = e+be*k must be uniformly Cheap7 row 314.
# Classes: o1,o3,o4,o5,o26 (own2/comp6),o25 (own2/comp5).  Prices p_j = 2^d_j.
# Rule (EVENTUAL): gate of class j allowed for caller class i iff 2^d_j*be < 2^d_i*M  (then p_j n < p_i B for all k >= seeds),
#   or 2^d_j*be == 2^d_i*M and 2^d_j*e < 2^d_i*r0.   Offsets capped: e <= r0<<E.  Finitely many k < seeds are seeds (single integers).
# Rule (TERMWISE, env TERMWISE=1): additionally 2^d_j*e < 2^d_i*r0.
# usage: pg.py cls "d_o1,d_o3,d_o4,d_o5,d_o26,d_o25" E tmax mmax maxnodes slack cap outfile
import sys, time, random, os
sys.path.insert(0,'<repo>/work/think-046038e8269f')
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
from meet import Game, rl
from split import classify
from fractions import Fraction
CL=['o1','o3','o4','o5','o26','o25']
ROOT={'o1':(0,2),'o3':(5,8),'o4':(1,16),'o5':(9,32),'o26':(3,16),'o25':(7,8)}
TERM=os.environ.get('TERMWISE')=='1'
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def cname(cl):
    if cl is None or cl[0]!='314': return None
    own,comp=cl[1],cl[2]
    if own==2: return 'o26' if comp==6 else ('o25' if comp==5 else None)
    return 'o%d'%own if own in (1,3,4,5) else None
def fac(period):
    t=m=0
    while period%3==0: period//=3; t+=1
    while period%2==0: period//=2; m+=1
    assert period==1
    return t,m
def allowed(d,ci,r0,M,cj,e,be,E):
    if cj is None or d[cj] is None: return False
    a=be<<d[cj]; b=M<<d[ci]
    if e>(r0<<E): return False
    small=(e<<d[cj])<(r0<<d[ci])
    if TERM: return a<=b and small
    return a<b or (a==b and small)
class G(Game):
    def __init__(self,ci,seed,period,d,E,extra=19):
        t,m=fac(period)
        self.a=5+m; self.c0=2+t; self.r0=82+288*seed; self.M=288*period
        self.use_wallet=False; self.imax=self.a+extra; self.ci=ci; self.d=d; self.E=E
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        be=(1<<i)*3**c
        return allowed(self.d,self.ci,self.r0,self.M,cname(classify(e,be)),e,be,self.E)
def word(p): return ''.join(m for m,_,_ in p)
def run(B,wB,w9):
    gates=[]; ends=[]
    for x,w in ((B,wB),(9*B-1,w9)):
        for mv in w:
            if mv=='F': x=T(x)
            elif mv=='E': x=2*x
            elif mv=='O':
                assert x%3==2; x=(2*x-1)//3; assert x%2==1
            else:
                if mv=='N':
                    assert x%9==8; x=(x+1)//9
                assert x>0 and x%9==1
                gates.append(x)
                if mv=='U': x=9*x-1
            assert x>0
        ends.append(x)
    assert ends[0]==ends[1]
    return gates
def replay(ci,seed,period,wB,w9,d,E):
    r0=82+288*seed; M=288*period
    g0=run(r0,wB,w9); g1=run(r0+M,wB,w9)
    info=[]; seeds=0
    for e,n1 in zip(g0,g1):
        be=n1-e; cj=cname(classify(e,be))
        assert allowed(d,ci,r0,M,cj,e,be,E),(e,be,cj)
        # seeds: least k0 with 2^dj (e+be k) < 2^di (r0+M k) for all k>=k0
        a=be<<d[cj]; b=M<<d[ci]; x=(e<<d[cj])-(r0<<d[ci])
        k0=0 if x<0 else x//(b-a)+1
        seeds=max(seeds,k0); info.append((cj,e,be,k0))
    for k in list(range(2,30))+[seeds,seeds+1,seeds+7]+[seeds+random.getrandbits(bb) for bb in (20,64,300) for _ in range(3)]:
        B=r0+M*k; gs=run(B,wB,w9)
        for (cj,e,be,k0),n in zip(info,gs):
            assert n==e+be*k
            c=classify(n,288*2**40*3**20); assert cname(c)==cj,(n,c,cj)
            if k>=seeds: assert (n<<d[cj])<(B<<d[ci])
    return info,seeds
def attempt(ci,seed,period,d,E,maxn,slack):
    for sl,mn in ((6.0,20000),(14.0,80000),(slack,maxn)):
        mn=min(mn,maxn)
        g=G(ci,seed,period,d,E); res=g.search(sl,mn)
        if res[0]=='meet': break
    else: return None
    wB,w9=word(res[1]),word(res[2])
    info,seeds=replay(ci,seed,period,wB,w9,d,E)
    return rl(res[1]),rl(res[2]),info,seeds
if __name__=="__main__":
    ci=sys.argv[1]; dv=[None if x=='-' else int(x) for x in sys.argv[2].split(',')]; d=dict(zip(CL,dv)); E=int(sys.argv[3])
    tmax,mmax,maxn=int(sys.argv[4]),int(sys.argv[5]),int(sys.argv[6]); slack=float(sys.argv[7]); cap=float(sys.argv[8]); out=open(sys.argv[9],'a')
    random.seed(7)
    s0,p0=ROOT[ci]; m0=fac(p0)[1]
    stack=[(s0,p0)]; t0=time.time(); cm=Fraction(0); op=Fraction(0); nc=nt=0; mxs=0; used={}
    while stack:
        nxt=[]
        for seed,period in stack:
            share=Fraction(p0,period)
            if time.time()-t0>cap:
                print("OPEN",seed,period,"(cap)",file=out,flush=True); op+=share; continue
            nt+=1; w=attempt(ci,seed,period,d,E,maxn,slack)
            t,m=fac(period)
            if w is not None:
                nc+=1; cm+=share; mxs=max(mxs,w[3])
                for g in w[2]: used[g[0]]=used.get(g[0],0)+1
                print("CLOSED",seed,period,"|",w[0],"|",w[1],"| seeds",w[3],"| gates",w[2],file=out,flush=True)
            elif m==m0 and t<tmax: nxt.extend((seed+i*period,3*period) for i in range(3))
            elif m<mmax: nxt.extend((seed+i*period,2*period) for i in range(2))
            else: print("OPEN",seed,period,file=out,flush=True); op+=share
        print(f"# level done: tried {nt} closed {nc} share {float(cm):.5f} open-final {float(op):.5f} pending {len(nxt)} used {sorted(used.items())} maxseeds {mxs} t={time.time()-t0:.0f}s",file=out,flush=True)
        stack=nxt
    print(f"END cls={ci} d={sys.argv[2]} E={E} TERM={TERM} tried {nt} closed {nc} share {float(cm):.6f} ({cm}) maxseeds {mxs} used {sorted(used.items())} t={time.time()-t0:.0f}s",file=out,flush=True)
