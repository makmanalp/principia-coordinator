# helper anchors c0=p/3^d for negative integer anchors h0 (row 314). Exact Fraction arithmetic.
import sys,math,time
from fractions import Fraction as F
def T(x): return x/2 if x.numerator%2==0 else (3*x+1)/2
cache={}
def to_cycle(x,cap=3000):
    if x in cache: return cache[x]
    x0=x; seen={}; n=o=0; path=[]
    while x not in seen and n<cap:
        seen[x]=(n,o); path.append(x)
        if x.numerator%2: o+=1
        x=T(x); n+=1
    if x not in seen: r=None
    else:
        n0,o0=seen[x]; cyc=path[n0:]; rep=min(cyc); nn,oo=seen[rep]
        r=(rep,nn,oo,len(cyc),sum(1 for y in cyc if y.numerator%2))
    if x0.denominator==1: cache[x0]=r
    return r
def pair(a,b,c0):
    A=to_cycle(c0); Bb=to_cycle(9*c0-1)
    if not(A and Bb) or A[0]!=a[0] or Bb[0]!=b[0]: return None
    L1,o1=a[3],a[4]; L2,o2=b[3],b[4]
    n1,s1=A[1]-a[1],A[2]-a[2]; n2,s2=Bb[1]-b[1],Bb[2]-b[2]
    det=-L1*o2+L2*o1; r1,r2=n2-n1,s2-s1
    if det==0:
        # same lap vector: need (r1,r2)=k*(L1,o1); then (n,s) free mod lap
        if r1%L1 or r2%o1 or r1//L1!=r2//o1: return None
        return n1%L1 if False else n1, s1, True
    dm=(r1*(-o2)+L2*r2); dm2=(L1*r2-o1*r1)
    if dm%det or dm2%det: return None
    m=dm//det
    return n1+m*L1, s1+m*o1, False
def typ(c0):
    g=lambda mod,res:(c0.numerator*pow(c0.denominator,-1,mod)-res)%mod==0
    return 'comp5' if g(256,2098%256) else 'own1' if g(64,82%64) else 'row314other' if g(32,82%32) else 'row244' if g(32,244%32) else 'other'
AUTO=sys.argv[1]=="auto"; P=0 if AUTO else int(sys.argv[1]); t0=time.time()
for h0 in map(int,sys.argv[2:]):
    B0=F(82+288*h0); a=to_cycle(B0); b=to_cycle(9*B0-1)
    print('== h0',h0,'B0',B0,'cyc(B0)',a[0],(a[3],a[4]),'cyc(9B0-1)',b[0],(b[3],b[4]),'direct gap',(b[1]-a[1],b[2]-a[2]),flush=True)
    best={}; cnt={}
    if AUTO: P=12*abs(int(B0))
    for d in (0,1,2):
        for p in range(-P,0):
            if d and p%3==0: continue
            c0=F(p,3**d)
            if c0==B0: continue
            t=typ(c0)
            if t in('other','row314other'): continue
            r=pair(a,b,c0)
            if not r: continue
            n,s,free=r
            if (n,s)==(0,0) and not free: continue
            lr=n-s*math.log2(3)
            if free:  # normalise by laps to the largest ratio below 1 is always available: record base and lap
                key=t+'/free'
            else: key=t
            cnt[key]=cnt.get(key,0)+1
            if key not in best or (free and abs(c0)<abs(best[key][1])) or (not free and lr<best[key][0]): best[key]=(lr,c0,n,s)
    for k in sorted(best): print('  ',k,'count',cnt[k],'best log2(c/B)=%.3f'%best[k][0],'c0=',best[k][1],'(n,s)=',best[k][2:],flush=True)
    print('   t=%.0fs'%(time.time()-t0),flush=True)
