# unbiased estimate of cum(d) = share of t mod 2^d in a gate-free cell of depth <= d (meet within m=d+6 steps, odd counts differ by 2)
# sample t uniform with BITS >= DMAX+8 bits; lockstep both orbits; record first m with x==y and o1==o2+2.
import random,sys
N=int(sys.argv[1]); DMAX=int(sys.argv[2]); seed=int(sys.argv[3])
random.seed(seed); first=[]; bad=0
for it in range(N):
    t=random.getrandbits(DMAX+16); x=244+576*t; y=9*x-1; a=b=0; f=None
    for m in range(1,DMAX+7):
        if x&1: x=(3*x+1)>>1; a+=1
        else: x>>=1
        if y&1: y=(3*y+1)>>1; b+=1
        else: y>>=1
        if x==y:
            if a==b+2: f=m-6
            else: bad+=1
            break
    first.append(f)
    if it%500==499: print('#',it+1,flush=True)
import bisect
fs=sorted(f for f in first if f is not None)
print('N',N,'DMAX',DMAX,'bad(equal but odd diff!=2)',bad)
for d in [16,20,26,31,40,50,64,80,100,128,160,200,256,320,400,512,640,800,1024,1280,1600,2048,2560,3200,4096]:
    if d<=DMAX:
        k=bisect.bisect_right(fs,d); print('d=%4d cum=%.4f  (+-%.4f)'%(d,k/N,(k/N*(1-k/N)/N)**.5),flush=True)
