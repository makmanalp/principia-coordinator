import random, sys
k0,c0,N,S,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
random.seed(seed)
P3=[3**i for i in range(5000)]
cps=[]; n=16
while n<=N: cps.append(n); n*=2
hit=[0]*len(cps); maxk_un=[]
for s in range(S):
    k,c=k0,c0; bits=random.getrandbits(N); t=0; ab=None
    while t<N:
        bit=bits&1; bits>>=1; t+=1
        if c&1==0:
            if bit: c=(3*c+1-P3[k])>>1
            else: c>>=1
        elif bit==0: k+=1; c=(3*c+1)>>1
        elif k>=1: k-=1; c=(c-P3[k])>>1
        else: k=1; c=(1-3*c)>>1
        if k==0 and c==0: ab=t; break
    if ab is not None:
        for i,cp in enumerate(cps):
            if ab<=cp: hit[i]+=1
    if (s+1)%500==0:
        print("S",s+1," ".join("%d:%.4f"%(cp,1-hit[i]/(s+1)) for i,cp in enumerate(cps)),flush=True)
print("FINAL unmerged",S," ".join("%d:%.5f"%(cp,1-hit[i]/S) for i,cp in enumerate(cps)))
