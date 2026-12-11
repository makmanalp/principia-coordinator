# 3x+d controls for "two rotations of a cycle word differ in exactly h places".
# For every primitive exponent word w (length k, sum A, 2^A>3^k) take the primitive integer 3x+d cycle
# (d = D/g) and record mu = log(M+1)/(k log 3), M = cycle minimum, by the set of Hamming distances
# between w and its rotations. Also checks the coset lemma for every (w,s) at distance 4.
import sys, math
from itertools import combinations
from math import gcd, log
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 11
EXTRA=int(sys.argv[2]) if len(sys.argv)>2 else 3
best={}   # h -> (mu, w, d, M)
cnt={}
lemma_fail=0; n4=0
def coset_ok(w,s,k):
    g=gcd(s,k); bad=[]
    for r in range(g):
        seq=[w[(r+s*j)%k] for j in range(k//g)]
        ch=sum(1 for j in range(len(seq)) if seq[j]!=seq[(j+1)%len(seq)])
        if ch: bad.append(ch)
    return sorted(bad) in ([4],[2,2])
for k in range(3,KMAX+1):
    A0=math.floor(k*math.log2(3))+1
    for A in range(A0,A0+EXTRA):
        D=2**A-3**k
        for cuts in combinations(range(1,A),k-1):
            c=(0,)+cuts+(A,)
            w=tuple(c[i+1]-c[i] for i in range(k))
            rots=[w[i:]+w[:i] for i in range(k)]
            if min(rots)!=w: continue
            if any(rots[i]==w for i in range(1,k)): continue
            hs=set()
            for s in range(1,k//2+1):
                h=sum(1 for i in range(k) if w[i]!=w[(i+s)%k])
                hs.add(h)
                if h==4:
                    n4+=1
                    if not coset_ok(w,s,k): lemma_fail+=1
            # cycle values
            S=0; N=0
            for j in range(k):
                N+=3**(k-1-j)*2**S; S+=w[j]
            g=gcd(N,D); 
            # min over rotations: x_{i+1}=(3x_i+D)/2^{w_i}
            x=N; M=N
            for j in range(k):
                x=(3*x+D)>>w[j]; M=min(M,x)
            M//=g; d=D//g
            mu=log(M+1)/(k*log(3))
            key=min(hs) if min(hs)<=4 else 5
            for h in ([2] if 2 in hs else [])+([3] if 3 in hs else [])+([4] if 4 in hs else [])+([5] if key==5 else []):
                cnt[h]=cnt.get(h,0)+1
                if h not in best or mu<best[h][0]: best[h]=(mu,w,d,M,k)
                kk=(h,k)
                if kk not in best or mu<best[kk][0]: best[kk]=(mu,w,d,M,k)
    print("k",k,{h:round(best[(h,k)][0],3) for h in (2,3,4,5) if (h,k) in best},flush=True)
print("pairs at distance 4:",n4,"coset-lemma failures:",lemma_fail)
for h in (2,3,4,5):
    if h in best: print("h",h,"count",cnt[h],"min mu %.4f"%best[h][0],"w",best[h][1],"d",best[h][2],"M",best[h][3])
