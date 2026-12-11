# Exact-integer replay for think-cefe6de5b4bd. O = forced-merge classes (arms of B=10+144k coalesce by a
# forced-word identity on k mod 2^a); F on negative integers; S from the landed paperRequests.
import sys, random
sys.path.insert(0,'../audit-R3')
from decode import load
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def merge_depth(k0,a,extra=0):
    """least u with T^u(B)=T^u(9B-1) as affine forms on k=k0+2^a m (forced steps only), else None"""
    sl,cl=144<<a,10+144*k0; su,cu=9*sl,9*cl-1
    u=0
    while sl%2==0 and su%2==0:
        if cl%2==0: sl//=2; cl//=2
        else: sl=3*sl//2; cl=(3*cl+1)//2
        if cu%2==0: su//=2; cu//=2
        else: su=3*su//2; cu=(3*cu+1)//2
        u+=1
        if sl==su and cl==cu: return u
    return None
def min_merge_class(k,amax):
    """least a<=amax such that class k mod 2^a is forced-merge"""
    lo=None
    for a in range(0,amax+1):
        if merge_depth(k%(1<<a),a) is not None: return a
    return None
def fate(x):
    while x not in (-1,-5,-17): x=T(x)
    return x
def failing(k): B=10+144*k; return fate(B)!=fate(9*B-1)
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='O':
        # exact measure of O by depth: count forced-merge classes mod 2^a (new at each depth)
        tot=0.0; un=[0]
        for a in range(0,23):
            new=[]; cnt=0
            for k0 in un:
                for kk in ((k0,k0+(1<<(a-1))) if a>0 else (0,)):
                    if merge_depth(kk,a) is not None: cnt+=1
                    else: new.append(kk)
            un=new; tot+=cnt/2**a
            print('a=%d new forced-merge classes %d  mu(O_a)=%.6f  unmerged classes %d'%(a,cnt,tot,len(un)))
            if a in (11,12,13,14): print('   merged classes mod 2^%d (cumulative count) = %d'%(a, round(tot*2**a)))
        # Monte Carlo deep
        random.seed(1); n=20000; hist={}
        for _ in range(n):
            k=random.getrandbits(400); a=min_merge_class(k,400) if False else None
            # fast: simulate on the integer with 400 random bits; identity iff equal at same step u<=300
            x=10+144*k; y=9*x-1; d=None
            for u in range(1,301):
                x=T(x); y=T(y)
                if x==y: d=u; break
            b=None if d is None else min(300,(d//20)*20)
            hist[b]=hist.get(b,0)+1
        print('Monte Carlo merge step u (bucket 20), 400-bit k, n=%d:'%n, sorted((k,v) for k,v in hist.items() if k is not None), 'unmerged by 300:',hist.get(None,0))
    if mode=='F':
        # classes mod 2^a 3^b: forced-merge <=> no failing negative integer? (k>=-N)
        N=int(sys.argv[2]); fl=[False]+[failing(-j) for j in range(1,N+1)]
        for a,b in [(8,0),(10,0),(11,0),(12,0),(13,0),(11,1),(12,1),(11,2),(10,3),(9,4)]:
            M=2**a*3**b; nf=[0]*M; tot=[0]*M
            for j in range(1,N+1): r=(-j)%M; tot[r]+=1; nf[r]+=fl[j]
            mer=[r for r in range(M) if merge_depth(r%2**a,a) is not None]
            ms=set(mer)
            nofail=[r for r in range(M) if nf[r]==0]
            worst=max(tot[r] and 0 for r in range(M))
            # for non-merged classes: first failing multiple
            w=0
            for r in range(M):
                if r in ms: continue
                j=M-r if r else M; m=1
                while j<=N and not fl[j]: j+=M; m+=1
                if j>N: m=10**9
                w=max(w,m)
            print('a=%d b=%d M=%d: forced-merge classes %d; classes with no failing k>=-%d: %d; equal sets: %s; failing k inside merged classes: %d; worst first failing multiple on unmerged classes: %d'%(a,b,M,len(mer),N,len(nofail),set(nofail)==ms,sum(nf[r] for r in mer),w))
    if mode=='S':
        rays=load('<scratch>/dp3/TriplingMersenneSupport.lean'); assert len(rays)==18822
        Tmax=int(sys.argv[2]); random.seed(2)
        def drops(n):
            x=n
            for i in range(n.bit_length()+1):
                if 0<x<n: return True
                x=T(x)
            return False
        sp=[];ns=[]
        for i,(n0,s,p0,P) in enumerate(rays):
            if P==0: continue
            for t in range(Tmax):
                n=n0+s*t
                if drops(n):
                    if random.random()<0.002: ns.append(p0+P*t)
                else: sp.append(p0+P*t)
        sp=sorted(set(sp)); print('sparse parents found',len(sp),'control (requested, source drops) sample',len(ns))
        for name,L in (('sparse',sp),('control',ns)):
            c={'merged<=size':0,'unmerged':0}; mir=0; near=0; worst=0
            for B in L:
                k=B//144; a=k.bit_length(); am=min_merge_class(k,a)
                c['merged<=size' if am is not None else 'unmerged']+=1
                if am is None:
                    mir+=failing(k-(1<<a))
                    m=1
                    while not failing(k-m*(1<<a)): m+=1
                    worst=max(worst,m); near+=1
            print(name,c,'| unmerged: mirror k-2^size failing %d/%d; a failing negative integer k-m*2^size exists for all, worst m=%d'%(mir,near,worst))
