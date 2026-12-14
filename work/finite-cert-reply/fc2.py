# (a) strip-confined parity words for scale step 2^j ; (b) census in 3x-1 and 3x+5 of the covariant class. stdlib, exact integers.
from math import log2
def strip(j, dmax=600):
    cur={0:1}; out=[]
    for n in range(1,dmax+1):
        nxt={}
        for k,c in cur.items():
            for kk in (k,k+1):
                if (1<<n) >= (1<<j)*3**kk: continue           # multiplier 3^k/2^n <= 2^-j : crossed the lower scale
                if n>=2 and 3**kk > (1<<n): continue           # multiplier > 1 after step 2 : above the start
                nxt[kk]=nxt.get(kk,0)+c
        cur=nxt; out.append(sum(cur.values()))
    return out
print("j  rate/step  exponent at horizon d=log2 I   (need <= 0.878 for the allowance, <= 0.88055 for the target)")
for j in (1,2,3,4,5,6,7,8,10,12,16):
    S=strip(j)
    if S[-1]==0: print(j,"dies"); continue
    g=(S[599]/S[499])**0.01/2
    print("%2d  %.5f   %.4f" % (j,g,1+log2(g)))
# (b) worlds: T_d(n)=n/2 or (3n+d)/2 ; class 37*d mod 96 ; pending = never reaches the cycle through d (the image of 1)
def fate(n,d,cache):
    path=[]
    while n not in cache:
        cache[n]=None; path.append(n)  # mark in progress
        n = n//2 if n%2==0 else (3*n+d)//2
    if cache[n] is None:  # found a new cycle: label by its minimum
        cyc=[n]; m=(n//2 if n%2==0 else (3*n+d)//2)
        while m!=n: cyc.append(m); m=(m//2 if m%2==0 else (3*m+d)//2)
        lab=min(cyc)
        for c in cyc: cache[c]=lab
    lab=cache[n]
    for p in path:
        if cache[p] is None: cache[p]=lab
    return lab
for d in (1,-1,5):
    cache={}; r=(37*d)%96; home=fate(1,d,cache)   # target: the cycle through 1 of that world
    row=[]
    for e in (8,12,16,20):
        I=1<<e; tot=pend=0
        for w in range(r, I+1, 96):
            if w<=0: continue
            tot+=1; pend+= (fate(w,d,cache)!=home)
        row.append((e,tot,pend))
    print("world 3x%+d class %d mod 96, target cycle through 1 has min %d:"%(d,r,home), " ".join("2^%d: %d/%d"%(e,p,t) for e,t,p in row),
          " pending ratio per 256-fold:", ["%.1f"%(row[i+2][2]/row[i][2]) if row[i][2] else "-" for i in range(2)])
    print("   other cycles (min):", sorted(set(v for v in cache.values() if v!=home))[:8])
