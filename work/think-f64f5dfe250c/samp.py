import random, sys, math
from collections import Counter
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
random.seed(7)
def sample(L, want, cond=None):
    out=[]; tried=0
    while len(out)<want:
        tried+=1
        n=random.getrandbits(L-1)|(1<<(L-1))
        if cond: n = n - (n%576) + 39
        if n.bit_length()!=L: continue
        x=n; ok=True; a=0; word=[]
        for j in range(L):
            b=x&1; a+=b; word.append(b); x=T(x)
            if x<n: ok=False;break
        if ok: out.append((n,x,a,word))
    return out,tried
for L in (40,64,90):
    want={40:20000,64:6000,90:1500}[L]
    S,tr=sample(L,want,cond=True)
    print("L",L,"members",len(S),"share",len(S)/tr, "log2share/L",math.log2(len(S)/tr)/L)
    # prefix odd fraction
    print(" odd frac in prefix", sum(a for _,_,a,_ in S)/(L*len(S)), " endpoint log2(T^L n / n): mean", sum(math.log2(x/n) for n,x,_,_ in S)/len(S))
    hs=sorted(math.log2(x/n) for n,x,_,_ in S); print("  endpoint quantiles", [round(hs[int(q*len(hs))],2) for q in (0.1,0.5,0.9,0.99)])
    # post-prefix bits: next 40 bits
    k=40; cnt=[0]*k; blocks=Counter(); odd_tot=0
    drops=0; clocks=[]
    for n,x,a,w in S:
        y=x; bits=[]
        for i in range(k):
            bits.append(y&1); y=T(y)
        for i,b in enumerate(bits): cnt[i]+=b
        blocks[tuple(bits[:4])]+=1
    N=len(S)
    z=[(c-N/2)/math.sqrt(N/4) for c in cnt]
    print(" post-prefix bit z-scores (first 12):",[round(v,1) for v in z[:12]], "max|z| of 40:",round(max(abs(v) for v in z),2))
    chi=sum((blocks[b]-N/16)**2/(N/16) for b in [tuple((i>>j)&1 for j in range(4)) for i in range(16)])
    print(" chi2 of first 4 post bits (15 dof):",round(chi,1))
    # prefix first bits freq (after forced 6): bits 7..14
    pc=[sum(w[i] for _,_,_,w in S)/N for i in range(6,18)]
    print(" prefix bits 7..18 odd freq:",[round(v,3) for v in pc])
    tail=[sum(w[L-1-i] for _,_,_,w in S)/N for i in range(8)]
    print(" prefix last 8 bits odd freq (from end):",[round(v,3) for v in tail])
    for m in (3,9,27):
        c=Counter(x%m for _,x,_,_ in S); 
        exp=N/m; chi=sum((c[r]-exp)**2/exp for r in range(m))
        print("  T^L(n) mod",m,"chi2",round(chi,1),"dof",m-1, dict(sorted(c.items())) if m<=9 else "")
    # lower arm m=(n+1)/8: parity bits fairness first 40 and drop by K/2 within 400 steps
    K=196609
    cntl=[0]*k; fail=0; lc=[]; uc=[]
    for n,x,a,w in S:
        m=(n+1)//8; y=m; 
        for i in range(k):
            cntl[i]+=y&1; y=T(y)
        y=m; t=0
        while y*4*K>=(n+1) and t<5000: y=T(y); t+=1
        lc.append(t)
        y=n; t=0
        while y*4*K>=(n+1) and t<5000: y=T(y); t+=1
        uc.append(t)
    z=[(c-N/2)/math.sqrt(N/4) for c in cntl]
    print(" lower arm bit z-scores (first 12):",[round(v,1) for v in z[:12]],"max|z| of 40:",round(max(abs(v) for v in z),2))
    lc.sort(); uc.sort()
    print(" lower arm clock to drop below (n+1)/(4K): median",lc[N//2],"max",lc[-1]," upper arm: median",uc[N//2],"=",round(uc[N//2]/L,2),"x bits; minus L:",uc[N//2]-L,"max",uc[-1])
