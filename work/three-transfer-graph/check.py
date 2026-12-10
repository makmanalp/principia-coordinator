from fractions import Fraction
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    c=0
    while x%2==0: x//=2; c+=1
    return c
def D(G,n): return 7444 + 2**(31+G%2)*3**((G-22-G%2)//2)*n
def C(G,n):
    r=G%2; E=(G-28-r)//2; assert 2*E+28+r==G
    return 4411+2**(35+r)*3**E*n
def Q(b,steps=3000):
    # crude label: orbit sets meet? use reach-1 trivial; instead test structural identities via trajectories meeting
    pass
# 1. gate rows / heights
for G in range(26,90):
    for n in (1,3,5,7,9,27,1001):
        d=D(G,n); assert d%288==244 and d%9==1 and v2(d//4-5)==6
for G in range(32,90):
    for n in (1,3,5,7,9,27,1001):
        c=C(G,n); assert c%144==91 and v2(3*c-1)==4, (G,n)
print("gates: D_G row224 height 6 (G>=26); C_G row303 height 4 (G>=32)")
# 2. cutoffs at original rank: all gates < source for all n>=1.  source/gate affine in n: gate = g0+g1 n, src = s0+s1 n
def ok(g0,g1,s0,s1):  # g0+g1 n < s0+s1 n for all n>=1
    # true iff holds at n=1 and slope g1<=s1 (then difference nondecreasing)
    return g0+g1 < s0+s1 and g1<=s1
def gate(kind,G):
    return (7444,D(G,1)-7444) if kind=='D' else (4411,C(G,1)-4411)
def cutoff(src, gates, kind, lo, hi=140):
    res=[]
    for h in range(lo,hi):
        s0,s1=src(h)
        good=all(ok(*gate(kind,G),s0,s1) for G in gates(h))
        res.append(good)
    # first h from which all good
    last_bad=max([lo+i for i,g in enumerate(res) if not g],default=lo-1)
    return last_bad+1
gmin={'D':26,'C':32}
src224=lambda j:(Fraction(20),Fraction(2**(j+2)))           # B=20+2^(j+2) n
src303=lambda a:(Fraction(1,3),Fraction(2**a,3))            # B=(1+2^a n)/3
src314=lambda a:(Fraction(2,9),Fraction(2**(a+4),9))        # B=(2+2^(a+4) n)/9
srcal =lambda j:(Fraction(22,3),Fraction(2**(j+2),3))       # b=(c+2)/3, c=20+2^(j+2) n  (314 parent in companion coords)
for kind in 'DC':
    m=gmin[kind]
    print(kind,'224:',cutoff(src224,lambda j:range(j-2,j+2),kind,m+2),
          '303:',cutoff(src303,lambda a:range(a-1,a+1),kind,m+1),
          '314:',cutoff(src314,lambda a:range(a,a+4),kind,m),
          '314 via companion coords (3 gates j-2..j):',cutoff(srcal,lambda j:range(j-2,j+1),kind,m+2))
# also single top gate j+1 for 224 companion given Q(b) (edge 224->314 same parameter)
for kind in 'DC':
    m=gmin[kind]
    print(kind,'224 companion c with Q(b) given, single gate G=j+1 < c:',cutoff(src224,lambda j:[j+1],kind,m))
# 3. companion-coordinates facts for 314
for h in range(0,200000):
    b=82+288*h; c=244+864*h
    j=v2(56+216*h); a=v2(46+162*h)
    assert c==3*b-2 and c%288==244 and v2(c//4-5)==j
    if h%4==3: assert a==2 and j>=5
    else: assert j in (3,4)
print("314 parent with companion height j>=5 <=> h=3 mod 4 => own height a=2; else companion height 3 or 4")
# 4. leaf 224
hs=set()
for k in range(0,4000):
    b=2836+18432*k; c=532+3456*k
    assert b%288==244 and c%288==244 and v2(b//4-5)==6 and c<b
    x=b
    for _ in range(4): x=T(x)
    assert x==c
    hs.add(v2(c//4-5))
print("leaf224: source height 6, target heights",sorted(hs))
# height-6 row 224 = 2836+4608t
for k in range(0,100000):
    B=244+288*k
    if v2(B//4-5)==6: assert (B-2836)%4608==0
    elif (B-2836)%4608==0: assert False
print("row224 height 6 <=> B=2836 mod 4608; leaf = t=0 mod 4")
# 5. e=2,3 direction
for e in (2,3,4,5,6):
    for n in range(1,20000):
        if 3**e*n%32==19 and 4**e*n%27==2:
            B=1+3**e*n; Cc=(1+4**e*n)//3
            assert B%288==244 and Cc%144==91
            a=v2(3*Cc-1); j=v2(B//4-5)
            assert a==2*e
            if e<=3: assert Cc<B
            else: assert B<Cc
print("paired: a=2e; C<B for e=2,3; B<C for e>=4")
# heights of B in paired family
import collections
cnt=collections.Counter()
for e in (2,3,4,5):
    for n in range(1,200000):
        if 3**e*n%32==19 and 4**e*n%27==2:
            cnt[(e,v2((1+3**e*n)//4-5))]+=1
print(sorted(cnt.items())[:30])
# odd-depth family heights
for e in range(2,8):
    for n in range(1,100000):
        if 3**(e+2)*n%32==13 and 2**(2*e+1)*n%27==2:
            Cc=(2**(2*e+1)*n+1)//3
            assert Cc%144==91 and v2(3*Cc-1)==2*e+1
            x,y=Cc,9*Cc-1
            for _ in range(2*e+6): x=T(x);y=T(y)
            assert x==y
print("odd-depth family: a=2e+1, arms meet after 2e+6 steps")
