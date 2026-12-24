# per-sample: for thresholds DD, min coalescence time over odd |d|<=DD. Output counts of survival at ks.
import random, sys, json
q=3
K=int(sys.argv[1]); S=int(sys.argv[2]); D=int(sys.argv[3]); seed=int(sys.argv[4]); out=sys.argv[5]
rnd=random.Random(seed)
ds=sorted([d for d in range(-D,D+1) if d%2], key=abs)
thr=[1,3,7,15,31,63,127,255,511,1023]; thr=[t for t in thr if t<=D]
ks=[10,20,40,80,160,320,640,1280,2560,5120]; ks=[k for k in ks if k<=K]
B=K+200
surv={t:[0]*len(ks) for t in thr}
for s in range(S):
    n=rnd.getrandbits(B)|(1<<B)|1
    ys=[n+d for d in ds]
    x=n
    best={t:10**9 for t in thr}   # min time per threshold
    alive=list(range(len(ds)))
    for j in range(1,K+1):
        x=(3*x+1)>>1 if x&1 else x>>1
        na=[]
        hit=None
        for i in alive:
            y=ys[i]
            y=(3*y+1)>>1 if y&1 else y>>1
            if y==x:
                a=abs(ds[i])
                if hit is None or a<hit: hit=a
            else:
                ys[i]=y; na.append(i)
        alive=na
        if hit is not None:
            for t in thr:
                if t>=hit and best[t]>j: best[t]=j
            # drop offsets larger than hit: they can't improve any threshold not already set
            alive=[i for i in alive if abs(ds[i])<hit]
            if not alive: break
    for t in thr:
        for a,k in enumerate(ks):
            if best[t]>k: surv[t][a]+=1
json.dump({"K":K,"S":S,"D":D,"ks":ks,"surv":surv},open(out,"w"))
