# 2-adic class-wide merges on the residual crest: c = 3^H W = 4y+1.
# tau(W,H) = [y]; tau(W,H+1)=tau(W,H+2) = [9y+2]; tau(W,H+3)=tau(W,H+4) = [81y+20]; next [729y+182].
# Find classes y mod 2^k (k<=K) on which orbit(y) and orbit(9^i y + (9^i-1)/4) share an affine form.
import sys
K=int(sys.argv[1])
def ext(lst):
    a,m=lst[-1]
    while m%2==0 and len(lst)<400:
        if a%2==0: a,m=a//2,m//2
        else: a,m=(3*a+1)//2,3*m//2
        lst.append((a,m))
res={1:0.0,2:0.0,3:0.0}; found=[]
# node: k, lists for y and for the three targets, all as a+m*t with y=y0+2^k t
stack=[(0,0,[(0,1)],{i:[((9**i-1)//4,9**i)] for i in (1,2,3)})]
while stack:
    k,y0,L,Rs=stack.pop()
    L=list(L); ext(L); S=set(L)
    hit=None
    Rn={}
    for i in (1,2,3):
        R=list(Rs[i]); ext(R); Rn[i]=R
        if hit is None and S.intersection(R): hit=i
    if hit:
        res[hit]+=2.0**-k; found.append((k,y0,hit)); continue
    if k==K: continue
    for e in (0,1):
        f=lambda l:[(a+m*e,2*m) for a,m in l]
        stack.append((k+1,y0+(e<<k),f(L),{i:f(Rn[i]) for i in (1,2,3)}))
print("K",K,"measure of y-classes merging class-wide, by first target i (height gain 2i-1 or 2i):",res,"total",sum(res.values()))
for x in sorted(found)[:25]: print("  y ≡ %d mod 2^%d  target 9^%d"%(x[1],x[0],x[2]))
print("classes:",len(found))
