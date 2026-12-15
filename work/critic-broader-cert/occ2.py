# occ2.py (Dingus112): sampled occupation of the close range for long experiments, actual integers.
# For random N-bit w: simulate N steps of a1*w+b1 and a2*w+b2 in world (M,d); h_t as in occ.py.
# Report mean #{t<N: |h_t|<=G}, its ratio to sqrt(N), mean number of jumps out of level 0 (bounded by sqrt N in (2)),
# and the longest run of equal parities seen while |h_t|<=G.
import sys, math, random
def sim(M,d,f1,f2,N,S,G,rng):
    a1,b1=f1; a2,b2=f2
    occ=0; j0=0; maxrun=0
    for _ in range(S):
        w=(1<<N)+rng.getrandbits(N)
        y1=a1*w+b1; y2=a2*w+b2; h=0; run=0
        for t in range(N):
            p1=y1&1; p2=y2&1
            if -G<=h<=G:
                occ+=1
                if p1==p2:
                    run+=1
                    if run>maxrun: maxrun=run
                else: run=0
            else: run=0
            if p1!=p2 and h==0: j0+=1
            y1=(M*y1+d)>>1 if p1 else y1>>1
            y2=(M*y2+d)>>1 if p2 else y2>>1
            h+=p1-p2
    return occ/S, j0/S, maxrun
rng=random.Random(112)
G=2
pairs=[((1,0),(5,1)),((1,0),(7,-2)),((5,1),(25,3)),((1,0),(3,1))]
for (M,d) in [(3,1),(3,5)]:
    for f1,f2 in pairs:
        row=[]
        for N,S in [(100,2000),(400,1000),(1600,300),(3200,150)]:
            o,j,mr=sim(M,d,f1,f2,N,S,G,rng)
            row.append("N=%d: occ %.1f (%.2f sqrtN, %.3f N) jumps0 %.2f (sqrtN %.1f) maxrun %d"%(N,o,o/math.sqrt(N),o/N,j,math.sqrt(N),mr))
        print("world %dx%+d forms %s,%s | "%(M,d,f1,f2)+" | ".join(row)); sys.stdout.flush()
