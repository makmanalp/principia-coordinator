# occ3.py (Dingus112): exact-integer check of the two finite statements of n-f10708c164 (anton), small n.
# h_t(x) = i-j + O_t(a 3^i x + c) - O_t(b 3^j x + e), x uniform on [0,2^n), T(2x)=x, T(2x+1)=3x+2.
# (1) E#{t<n: h_t=z} <= (p+2)(1+sqrt n),  p = v2(a 3^{z+} - b 3^{(-z)+}) when that is nonzero
# (2) if a3^k != b and b3^k != a for 0<=k<w:  E#{t<n: |h_t|<w} <= (16w+2r)(1+sqrt n),  a,b < 2^r
import random, math, sys
def v2(n):
    n=abs(n); v=0
    while n%2==0: n//=2; v+=1
    return v
def occ(n,a,b,i,j,c,e):
    cnt={}
    A=a*3**i; B=b*3**j
    for x in range(1<<n):
        y1=A*x+c; y2=B*x+e; h=i-j
        for t in range(n):
            cnt[h]=cnt.get(h,0)+1
            p1=y1&1; p2=y2&1
            y1=(3*y1+1)>>1 if p1 else y1>>1
            y2=(3*y2+1)>>1 if p2 else y2>>1
            h+=p1-p2
    return cnt
rng=random.Random(2026); n=int(sys.argv[1]) if len(sys.argv)>1 else 12
cases=[(1,5,0,0,0,1),(1,7,0,0,0,5),(5,7,0,0,1,5),(5,25,0,0,1,3),(1,3,0,0,0,1),(1,1,0,0,0,1)]
for _ in range(30):
    a=rng.randrange(1,64,2); b=rng.randrange(1,64,2)
    cases.append((a,b,rng.randrange(0,4),rng.randrange(0,4),rng.randrange(0,50),rng.randrange(0,50)))
worst1=0; worst2=0; n1=0; n2=0; viol=0
for (a,b,i,j,c,e) in cases:
    cnt=occ(n,a,b,i,j,c,e); tot=1<<n
    for z in range(-n-4,n+5):
        S=a*3**max(z,0)-b*3**max(-z,0)
        if S==0: continue
        p=v2(S); lhs=cnt.get(z,0)/tot; rhs=(p+2)*(1+math.sqrt(n)); n1+=1
        worst1=max(worst1,lhs/rhs)
        if lhs>rhs: viol+=1; print("VIOLATION (1)",a,b,i,j,c,e,z,lhs,rhs)
    r=max(a.bit_length(),b.bit_length())
    for w in (1,2,3,5):
        if all(a*3**k!=b and b*3**k!=a for k in range(w)):
            lhs=sum(v for h,v in cnt.items() if abs(h)<w)/tot; rhs=(16*w+2*r)*(1+math.sqrt(n)); n2+=1
            worst2=max(worst2,lhs/rhs)
            if lhs>rhs: viol+=1; print("VIOLATION (2)",a,b,i,j,c,e,w,lhs,rhs)
print("n=%d: %d parameter sets; statement 1 checked at %d (set,z), largest lhs/rhs %.3f; statement 2 at %d (set,w), largest lhs/rhs %.3f; violations %d"%(n,len(cases),n1,worst1,n2,worst2,viol))
