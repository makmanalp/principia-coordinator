# E2: exact distribution of N mod M for M | D via knapsack DP (pseudo-polynomial), all C(k,m) words.
import math, sys, time
def small_divisors(D, lim=3000, plim=20000):
    D=abs(D); ps=[]
    n=D; p=5
    for p in range(5,plim,2):
        if p%3==0: continue
        e=0
        while n%p==0: n//=p; e+=1
        if e: ps.append((p,e))
    divs=[1]
    for p,e in ps:
        divs=[d*p**j for d in divs for j in range(e+1)]
    return sorted(d for d in divs if 1<d<=lim), ps
def dist(k,m,M):
    # cur[i][r] = number of ways with i chosen so far and partial sum r
    w = [[(pow(3,m-1-i,M)*pow(2,a,M))%M for a in range(k)] for i in range(m)]
    cur=[None]*(m+1); cur[0]=[0]*M; cur[0][0]=1
    for a in range(k):
        nxt=[None]*(m+1)
        lo=max(0,m-(k-a)); 
        for i in range(min(a,m),-1,-1):
            c=cur[i]
            if c is None: continue
            # not choose
            if (m-i) <= k-a-1:
                if nxt[i] is None: nxt[i]=c[:]
                else:
                    n=nxt[i]
                    for r in range(M): n[r]+=c[r]
            if i<m:
                s=w[i][a]
                sh=c[M-s:]+c[:M-s] if s else c[:]
                if nxt[i+1] is None: nxt[i+1]=sh
                else:
                    n=nxt[i+1]
                    for r in range(M): n[r]+=sh[r]
        cur=nxt
    return cur[m]
for (k,m) in [(27,17),(30,19),(35,22),(46,29),(65,41),(84,53),(100,63),(130,82),(149,94)]:
    D=2**k-3**m
    divs,ps=small_divisors(D)
    C=math.comb(k,m)
    print("k=%d m=%d D=%s%d (%d bits) small prime factors %s  log2 C=%.1f"%(k,m,"" if D>0 else "-",abs(D),abs(D).bit_length(),ps,math.log2(C)))
    for M in divs[-4:] if len(divs)>4 else divs:
        t=time.time()
        d=dist(k,m,M)
        assert sum(d)==C
        f=[x*M/C for x in d]
        print("   M=%d  zero-ratio=%.6f  min=%.6f max=%.6f  (%.1fs)"%(M,f[0],min(f),max(f),time.time()-t))
