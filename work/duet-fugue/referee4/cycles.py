"""Duet Fugue: Theorems 3 and 4 of n-f36686c343 on real cycles of 3x+d (any number of levels), exact integers."""
import random
from math import gcd, log2, ceil
def step(x,d):
    y=3*x+d; e=(y&-y).bit_length()-1; return y>>e,e
def cycles(d,xmax):
    seen=set(); out=[]
    for x0 in range(1,xmax,2):
        if gcd(x0,d)!=1: continue
        x=x0; pos={}
        for _ in range(3000):
            if x in pos or x in seen or x>10**15: break
            pos[x]=len(pos); x,_=step(x,d)
        if x in pos:
            cyc=list(pos)[pos[x]:]
            if not seen.intersection(cyc): out.append(cyc)
        seen.update(pos)
    return out
def h2(p): 
    from math import log2
    return 0.0 if p<=0 or p>=1 else -p*log2(p)-(1-p)*log2(1-p)
random.seed(3); nc=t3=t3p=t4=bad=0
for d in range(1,1000,2):
    if d%3==0: continue
    for cyc in cycles(d, 3000 if d<100 else 600):
        K=len(cyc)
        if K<2: continue
        es=[step(x,d)[1] for x in cyc]; S=sum(es)
        if gcd(S,K)!=1: continue
        t=[0]
        for e in es[:-1]: t.append(t[-1]+e)
        hraw=[i*S//K - t[i] for i in range(K)]; m=min(hraw); h=[v-m for v in hraw]; L=max(h)+1
        # consistency: e_i + h_{i+1} = b_i + h_i
        for i in range(K):
            bi=(i+1)*S//K - i*S//K
            assert es[i]+h[(i+1)%K]==bi+h[i] or i==K-1
        s=S%K; H=[0]*K; X=[0]*K
        for i in range(K): H[i*S%K]=h[i]; X[i*S%K]=cyc[i]
        T=sum(1 for j in range(K-1) if H[j]!=H[j+1]); W=abs(H[K-1]+1-H[0]); To=T+(W>0)
        # peak, integer form with d
        for x in cyc:
            if not 2**S*x**K < (3*x+d*2**L)**K: bad+=1
        mx=max(cyc); l=0
        while 3**l<=mx: l+=1
        nc+=1
        if not K<=To*(l+1): bad+=1; print("T3 fail",d,K,S,L,T,W,l)
        t3+=1
        # Theorem 4 with y_i = 2^(L-1-h_i) x_i, l_y minimal with 3^l > max y
        ys=[2**(L-1-h[i])*cyc[i] for i in range(K)]; ly=0
        while 3**ly<=max(ys): ly+=1
        tests=[[c]*K for c in range(L)]
        for _ in range(3):   # random H' with few changes
            cuts=sorted(random.sample(range(1,K),min(K-1,random.randint(0,3)))) if K>1 else []
            Hp=[];prev=0;lev=random.randrange(L)
            for c in cuts+[K]: Hp+=[lev]*(c-prev); prev=c; lev=random.randrange(L)
            tests.append(Hp)
        for Hp in tests:
            Tp=sum(1 for j in range(K-1) if Hp[j]!=Hp[j+1]); rho=sum(1 for j in range(K) if Hp[j]!=H[j])/K
            rhs=log2((Tp+1)*ly+1)+ly*(h2(rho)+(rho*log2(L-1) if L>2 else 0.0))
            if log2(K)>rhs+1e-9: bad+=1; print("T4 fail",d,K,L,Tp,rho,ly)
            t4+=1
print("cycles (gcd(S,K)=1, K>=2):",nc," Theorem 3 tests:",t3," Theorem 4 tests:",t4," failures (incl. peak):",bad)
