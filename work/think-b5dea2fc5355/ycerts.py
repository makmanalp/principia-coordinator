# Uniform 2-adic crest certificates: y ≡ y0 mod 2^k with T^i(y) = T^j(9^g y + (9^g-1)/4) class-wide, i,j <= k.
# One certificate serves every level H: for odd W with (3^H W - 1)/4 ≡ y0 mod 2^k,
#   T^(H+2+i)(2^H W - 1) = T^(H+2g+1+j)(2^(H+2g-1) W - 1).
import sys, random
K=int(sys.argv[1])
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def ext(lst):
    a,m=lst[-1]
    while m%2==0:
        if a%2==0: a,m=a//2,m//2
        else: a,m=(3*a+1)//2,3*m//2
        lst.append((a,m))
certs=[]; meas={}
stack=[(0,0,[(0,1)],{g:[((9**g-1)//4,9**g)] for g in (1,2,3)})]
while stack:
    k,y0,L,Rs=stack.pop()
    L=list(L); ext(L)
    hit=None; Rn={}
    for g in (1,2,3):
        R=list(Rs[g]); ext(R); Rn[g]=R
        if hit is None:
            common=set(L).intersection(R)
            if common:
                i=min(L.index(x) for x in common); x=L[i]; j=R.index(x); hit=(g,i,j)
    if hit:
        certs.append((k,y0)+hit); meas[k]=meas.get(k,0)+2.0**-k; continue
    if k==K: continue
    for e in (0,1):
        f=lambda l:[(a+m*e,2*m) for a,m in l]
        stack.append((k+1,y0+(e<<k),f(L),{g:f(Rn[g]) for g in (1,2,3)}))
certs.sort()
cum=0
for k in sorted(meas):
    cum+=meas[k]; print(f"k={k} classes={round(meas[k]*2**k)} cumulative share of residual half={cum:.5f}")
with open(f"ycerts_K{K}.txt","w") as f:
    f.write("# k y0 g i j : y ≡ y0 mod 2^k => T^i(y) = T^j(9^g y + (9^g-1)/4)\n")
    for c in certs: f.write(" ".join(map(str,c))+"\n")
# exact replay at every level H = 0..30 (random members), on certificates with k <= 14
random.seed(1); bad=0; tot=0
for (k,y0,g,i,j) in certs:
    if k>14: continue
    for H in (0,1,2,3,4,5,7,10,17,30):
        for _ in range(3):
            y=y0+(1<<k)*random.randrange(1,10**6)
            # need c = 4y+1 = 3^H W : adjust y within class so that 3^H | 4y+1
            m=3**H; step=1<<k
            inv=pow(4*step,-1,m) if m>1 else 0
            t=((-(4*y+1))*inv)%m if m>1 else 0
            y=y+step*t; c=4*y+1; assert c%m==0; W=c//m; assert W%2==1
            tot+=1
            if it(2**H*W-1,H+2+i)!=it(2**(H+2*g-1)*W-1,H+2*g+1+j): bad+=1
print("certs",len(certs),"replay instances",tot,"failures",bad)
