"""Round 2 (b). The persistent cut at the 2-adic point B* = -62/9 (limit of the pump family) for node 97.
Endpoints: caller B, 9B-1, and for each helper c = alpha*B+beta its two arms c, 9c-1.
Helpers: hops 1,2 from n-39fd7aa693 text, hops 3..9 from the literal node97_8144434 of the same note.
Along the branch B -> B*, two endpoints are eventually label-equal (same affine form on deep classes)
 iff their T-orbits at B* meet AND the slopes agree; on a cycle with o odd steps of length l the slope
 is defined up to powers of 3^o/2^l.   Exact rationals (Fractions)."""
from fractions import Fraction as F
def T(x):
    assert x.denominator%2==1
    return x/2 if x.numerator%2==0 else (3*x+1)/2
Bstar=F(-62,9)
f0,f1=8144434,63700992
lit=[(65155474,509607936),(10121550645394,79164837199872),(44479470610,347892350976),(3202521890194,25048249270272),
     (1639691207887762,12824703626379264),(2530387665874,19791209299968),(3795581498770,29686813949952)]
helpers=[("c1",F(16,9),F(2,9)),("c2",F(128,9),F(34,9))]
for i,(g0,g1) in enumerate(lit):
    a=F(g1,f1); b=F(g0)-a*f0
    helpers.append((f"c{i+3}",a,b))
print("helpers (alpha, beta):",[(n,str(a),str(b)) for n,a,b in helpers])
# sanity on the cell representative: helper values are positive integers = 1 mod 9
for n,a,b in helpers:
    c=a*f0+b; assert c.denominator==1, n
    print(f"  {n} at B={f0}: {c} mod 9 = {c%9}")
ends=[("B",F(1),F(0)),("9B-1",F(9),F(-1))]
for n,a,b in helpers:
    ends.append((n,a,b)); ends.append(("9"+n+"-1",9*a,9*b-1))
def v(n,p):
    k=0
    while n%p==0: n//=p; k+=1
    return k,n
info={}
for name,a,b in ends:
    x=a*Bstar+b; e2=e3=0; seen={}; orb=[]
    # run to the cycle
    k=0
    while x not in seen:
        seen[x]=k; orb.append(x)
        if x.numerator%2: e3+=1
        x=T(x); k+=1
    start=seen[x]; cyc=orb[start:]; p0=min(cyc)
    # slope at first arrival at p0
    x=a*Bstar+b; e3=0; k=0
    while not (k>=start and x==p0):
        if x.numerator%2: e3+=1
        x=T(x); k+=1
    sl=a*F(3)**e3/F(2)**k
    oc=sum(1 for c in cyc if c.numerator%2); l=len(cyc)
    info[name]=(p0,l,oc,sl,k)
    print(f"  {name:8s} at B*: value {str(a*Bstar+b):>12s} -> cycle min {str(p0):>6s} (length {l}, {oc} odd) after {k} steps; slope 2^{v(sl.denominator,2)[0]*-1 + v(sl.numerator,2)[0]} 3^{v(sl.numerator,3)[0]-v(sl.denominator,3)[0]}")
def joined(e1,e2):
    p,l,oc,s1,_=info[e1]; q,_,_,s2,_=info[e2]
    if p!=q: return False
    r=s1/s2; unit=F(3)**oc/F(2)**l
    for j in range(-60,61):
        if r==unit**j: return True
    return False
names=[e[0] for e in ends]
def comps(drop):
    par={n:n for n in names}
    def find(x):
        while par[x]!=x: x=par[x]
        return x
    def uni(x,y): par[find(x)]=find(y)
    for i,a in enumerate(names):
        for b in names[i+1:]:
            if joined(a,b): uni(a,b)
    for n,_,_ in helpers:
        if n not in drop: uni(n,"9"+n+"-1")
    cl={}
    for n in names: cl.setdefault(find(n),[]).append(n)
    return find("B")==find("9B-1"),list(cl.values())
for drop in ((),("c1",),("c2",),("c1","c2")):
    ok,cl=comps(drop)
    print("gates dropped:",drop or "none","-> B joined to 9B-1 at B*:",ok)
    for c in cl:
        if "B" in c or "9B-1" in c: print("     component:",c)
print("label-equal pairs at B* (no gates):",[(a,b) for i,a in enumerate(names) for b in names[i+1:] if joined(a,b)])
