# Own check of Section 4-5 collisions: T(2m)=m, T(2m+1)=3m+2.  For each depth k and residue r mod 2^k:
# T^k(n) = (3^p n + P_r)/2^k on n = r mod 2^k.  Count unordered pairs r<r' with equal p whose fibres collide:
# Delta=(P_r-P_r')/3^p integer and r' = r+Delta mod 2^k.  Also verify by iterating actual integers.
import sys
from collections import defaultdict
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def step(n,k):
    for _ in range(k): n=T(n)
    return n
KMAX=int(sys.argv[1]) if len(sys.argv)>1 else 14
tot=0; maxgap=0; prefixes=0; totslope=0; bad=0
for k in range(1,KMAX+1):
    D=1<<k
    byp=defaultdict(list)
    for r in range(D):
        # affine data from two integer starts r+D, r+2D
        y1=step(r+D,k); y2=step(r+2*D,k)
        M=y2-y1               # = 3^p
        p=0; t=M
        while t%3==0: t//=3; p+=1
        assert t==1
        P=y1*D-M*(r+D)
        assert 0<=P<D*M and (M*(r+3*D)+P)%D==0 and step(r+3*D,k)==(M*(r+3*D)+P)//D
        byp[p].append((P,r)); prefixes+=1
    cnt=0; slope=0
    for p,lst in byp.items():
        M=3**p
        # group by P mod M: integer Delta needs P = P' mod M
        g=defaultdict(list)
        for P,r in lst: g[P%M].append((P,r))
        for grp in g.values():
            for i in range(len(grp)):
                for j in range(i+1,len(grp)):
                    P1,r1=grp[i]; P2,r2=grp[j]
                    slope+=1
                    dl=(P1-P2)//M
                    if (r1+dl-r2)%D==0:
                        cnt+=1
                        if abs(dl)>maxgap: maxgap=abs(dl)
                        if not (0<abs(dl)<D): bad+=1
                        # direct integer check on three starts
                        for s in (1,2,5):
                            n=r1+s*D
                            assert step(n,k)==step(n+dl,k)
                    # else: integer gap but residues do not match
    tot+=cnt; totslope+=slope
    print(k,"pairs with common endpoint",cnt,"equal-slope integer-gap pairs",slope)
print("prefixes",prefixes,"total common-endpoint pairs",tot,"total equal-slope integer-gap pairs",totslope,"largest gap",maxgap,"gap>=D:",bad)
