# exact-integer sampling of the full sparse set S (all rows of TriplingMersenneSupport, decoded by work/audit-R3/decode.py)
# python3 -I meetS.py <N members> <L> [seed]; measures first equal-clock meeting T^j B = T^j(9B-1) and first meeting at any clocks.
import sys,random,collections
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/audit-R3/lean/TriplingMersenneSupport.lean')
random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 5)
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
byP=collections.defaultdict(lambda: collections.defaultdict(list))
for i,(n0,s,p0,P) in enumerate(rays):
    if P>0: byP[P][p0%P].append((i,n0,s,p0))
print('rows',len(rays),'distinct P',len(byP),file=sys.stderr)
def liverows(c):
    out=[]
    for P,d in byP.items():
        for (i,n0,s,p0) in d.get(c%P,()):
            if p0<=c and live(n0+s*((c-p0)//P)): out.append(i)
    return out
N=int(sys.argv[1]); L=int(sys.argv[2]); CAP=8*L+400
got=0; cand=0; eq=[]; anyc=[]; row0=0; rowcnt=collections.Counter(); early=[]
while got<N:
    B=random.randrange(1<<L,1<<(L+1)); B+=(10-B)%144
    if B.bit_length()!=L+1: continue
    cand+=1
    lr=liverows(B)
    if not lr: continue
    got+=1; row0+=(0 in lr)
    lo=B; up=9*B-1; je=None; seen={}; best=None
    los=[lo]; ups=[up]
    for k in range(CAP):
        if lo==up: je=k; break
        lo=T(lo); up=T(up); los.append(lo); ups.append(up)
    pos={}
    for i,v in enumerate(los):
        pos.setdefault(v,i)
    for j,v in enumerate(ups):
        if v in pos: best=max(pos[v],j); break
    eq.append(je if je is not None else 10**9); anyc.append(best if best is not None else 10**9)
    if je is not None and je<=L:
        early.append((je,B,lr[:3]))
        for r in lr: rowcnt[r]+=1
print('L',L,'candidates(10 mod 144)',cand,'members of S',got,'live on row 0',row0)
for K in (20,30,40,L,int(1.5*L),2*L,3*L,4*L,6*L):
    print('  equal-clock meet by j<=%d: %d (%.4f)   any clocks, max<=%d: %d'%(K,sum(e<=K for e in eq),sum(e<=K for e in eq)/got,K,sum(a<=K for a in anyc)))
print('  equal-clock meets with j<=L:',sorted(early)[:12]); print('  rows of those:',rowcnt.most_common(8))
un=[a for a,e in zip(anyc,eq) if a<e]
print('  first meeting has unequal clocks:',len(un),'min max(i,j)=',min(un) if un else None,' log_3 2^L=',round(0.6309*L,1))
