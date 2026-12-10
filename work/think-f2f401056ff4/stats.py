import sys, os, random; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import classify
N=int(sys.argv[1]); samples=int(sys.argv[2]); maxg=int(sys.argv[3])
rng=random.Random(11)
rs = range(2**N) if samples==0 else [rng.getrandbits(N) for _ in range(samples)]
tot=free=0; hist={}
for r in rs:
    tot+=1; b=classify(r,N,maxg)
    if b is None: continue
    if b==0: free+=1; continue
    h=-1
    while b*3**(h+11)<2**(h+21): h+=1
    hist[h]=hist.get(h,0)+1
print("N",N,"classes",tot,"maxgates",maxg,"purchase-free",free, "= %.4f"%(free/tot))
cum=0; rows=[]
for h in sorted(hist,reverse=True):
    cum+=hist[h]; rows.append((h,hist[h],cum))
for h,c,cu in reversed(rows): print(" hmax=%d: %d classes; gated coverage at height h=%d: %.5f; total %.5f"%(h,c,h,cu/tot,(cu+free)/tot))
