# Bidirectional search joining B and 9B-1 on a cylinder B = 2^a*9*z + r0 (z>=0) by z-uniform moves on
# forms x = 2^i 3^c z + e (e>=1).  Moves (each an exact equivalence P(x)<->P(x') for T-invariant P + Below):
#  F forward T; E x'=2x; O x'=(2x-1)/3 odd preimage; N x=9n-1 -> n (site n); U x -> 9x-1 (site x);
#  wallet: FEE*x <= W(B) joins x to the node ONE.
import heapq, sys, time, itertools, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from math import log2
from price import *
L3=log2(3)
def Lf(s): return s[0]+s[1]*L3
class Game:
    def __init__(self,D,a,res9=1,use_wallet=True,imax=None,c0=2):
        self.a=a; self.c0=c0; M=(1<<a)*3**c0
        r=(-D)%(1<<a)
        while r%(3**c0)!=res9: r+=1<<a
        self.r0=r; self.M=M
        K,ex=coef_form(a,c0,r)
        assert ex, "caller price not uniform"
        self.tar=K; self.use_wallet=use_wallet; self.imax=imax if imax else a+12
    def site_ok(self,s):
        i,c,e=s
        if c<2 or e%9!=1: return False
        K,_=coef_form(i,c,e)
        return K*(1<<i)*3**c<=self.tar*self.M and K*e<self.tar*self.r0
    def wallet_ok(self,s):
        i,c,e=s
        return FEE*(1<<i)*3**c<=self.tar*self.M and FEE*e<=self.tar*self.r0
    def moves(self,s):
        i,c,e=s
        if i>=1:
            yield ('F',(i-1,c,e//2) if e%2==0 else (i-1,c+1,(3*e+1)//2))
        if i<self.imax:
            yield ('E',(i+1,c,2*e))
            if c>=1 and e%3==2: yield ('O',(i+1,c-1,(2*e-1)//3))
        if c>=4 and e%81==8:
            n=(i,c-2,(e+1)//9)
            if self.site_ok(n): yield ('N',n)
        if self.site_ok(s): yield ('U',(i,c+2,9*e-1))
    def search(self,cap_slack=4.0,maxnodes=300000,log=None):
        sB=(self.a,self.c0,self.r0); s9=(self.a,self.c0+2,9*self.r0-1)
        cap=Lf(s9)+cap_slack
        par=[{sB:None},{s9:None}]; pq=[[(Lf(sB),sB)],[(Lf(s9),s9)]]
        wal=[None,None]; n=0; t0=time.time()
        def path(side,s):
            p=[]
            while par[side][s] is not None:
                q,m=par[side][s]; p.append((m,q,s)); s=q
            return p[::-1]
        while (pq[0] or pq[1]) and n<maxnodes:
            for side in (0,1):
                if not pq[side]: continue
                l,s=heapq.heappop(pq[side]); n+=1
                if s in par[1-side]:
                    return ('meet',path(0,s),path(1,s),n)
                if self.use_wallet and wal[side] is None and self.wallet_ok(s):
                    wal[side]=s
                    if wal[1-side] is not None:
                        return ('wallet',path(0,wal[0]),path(1,wal[1]),n)
                for m,t in self.moves(s):
                    if t in par[side] or t[2]<1: continue
                    lt=Lf(t)
                    if lt>cap: continue
                    par[side][t]=(s,m); heapq.heappush(pq[side],(lt,t))
                    if t in par[1-side]:
                        return ('meet',path(0,t),path(1,t),n)
            if log and n%100000<2: print("  nodes",n,"t",round(time.time()-t0),file=log,flush=True)
        return ('none',wal,(min(Lf(s) for s in par[0]),min(Lf(s) for s in par[1])),n)
def rl(p): return ' '.join(f"{k}{len(list(v))}" for k,v in itertools.groupby(m for m,_,_ in p))
if __name__=="__main__":
    row=sys.argv[1]; D={'303':D303,'314':D314,'224':D224}[row]
    lo,hi=int(sys.argv[2]),int(sys.argv[3]); step=int(sys.argv[4]) if len(sys.argv)>4 else 1
    maxn=int(sys.argv[5]) if len(sys.argv)>5 else 300000
    slack=float(sys.argv[6]) if len(sys.argv)>6 else 4.0
    wallet=(sys.argv[7]!='nowallet') if len(sys.argv)>7 else True
    for a in range(hi,lo-1,-step):
        for c0,res9 in ([(2,1)] if row!='224' else [(3,1),(3,10),(3,19)]):
            try: g=Game(D,a,res9,wallet,None,c0)
            except AssertionError as ex: print(a,"skip",ex,flush=True); continue
            r=g.search(slack,maxn)
            if r[0]=='none': print(a,res9,"tar",g.tar,"NONE nodes",r[3],"minL",[round(x,2) for x in r[2]],"wallet",[w is not None for w in r[1]],flush=True)
            else: print(a,res9,"tar",g.tar,r[0],"nodes",r[3],"| B:",rl(r[1]),"| 9B-1:",rl(r[2]),flush=True)
