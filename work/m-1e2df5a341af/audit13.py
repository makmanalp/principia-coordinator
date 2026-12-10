# Exact audit of the free admitted parents at TriplingThirteenProfilesTree.banned (37 classes).
from math import gcd
B26=[(4,1),(8192,2031),(262144,194543),(4782969,1),(4782969,4782952),(2**40,2**40-17),
 (2**40,2**40-8),(2**40,2**40-1),(2**40,0),(72,55),(128,0),(16,9),(16,3),(32,6),(32,2),(64,4),(64,44),
 (128,88),(128,72),(256,144),(256,48),(512,96),(512,32),(1024,64),(1024,704),(1024,192)]
B18=B26+[(1024,576),(512,352),(512,288),(256,16),(256,176),(128,8)]
B13=B18+[(32,18),(256,224),(256,160),(512,320),(512,448)]
assert len(B26)==26 and len(B18)==32 and len(B13)==37 and len(set(B13))==37
def v2(n):
    k=0
    while n%2==0: n//=2; k+=1
    return k
def profile(b):
    """(g,d,D,u,v) of an admitted parent b: b=2^d u, D=d+2 if 3^(d+2)u=1 mod 4 else d+3, 3^D u=1+2^g v."""
    assert b>0 and b%9==1
    d=v2(b); u=b>>d
    D=d+2 if (3**(d+2)*u)%4==1 else d+3
    w=3**D*u-1; g=v2(w); v=w>>g
    assert g>=2 and v%2==1
    return g,d,D,u,v
def free(bl,b): return all(b%m!=r for m,r in bl)
THIRTEEN={(2,1,3),(2,1,4),(2,2,4),(2,2,5),(2,3,5),(2,3,6),(2,4,6),(2,4,7),(3,0,3),(3,1,3),(3,2,4),(3,2,5),(3,3,5)}
def cls(g,d,D):
    M=2**(g+1); r=(pow(3,-D,M)*(1+2**g))%M
    return (2**(d+g+1),2**d*r)
# (1) Row (3;1,4) is the class 18 mod 32 (82 mod 288 with the mod-9 condition)
assert cls(3,1,4)==(32,18)
for u in range(1,200000,2):
    if (2*u)%9==1 and (81*u-1)%8==0 and ((81*u-1)//8)%2==1:
        assert (2*u)%288==82 and not free(B13,2*u)
for b in range(82,400000,288):
    g,d,D,u,v=profile(b); assert (g,d,D)==(3,1,4) and 81*u==1+8*v
print("row (3;1,4) == 82 mod 288, inside (32,18): ok")
# new classes of the two extensions are whole profile classes
for (g,d,D),c in [((3,6,8),(1024,576)),((3,5,7),(512,352)),((3,5,8),(512,288)),((3,4,6),(256,16)),((3,4,7),(256,176)),((3,3,6),(128,8)),
                  ((3,1,4),(32,18)),((2,5,7),(256,224)),((2,5,8),(256,160)),((2,6,8),(512,320)),((2,6,9),(512,448))]:
    assert cls(g,d,D)==c,(g,d,D,cls(g,d,D),c)
print("11 added classes == their profile classes: ok")
# (2) direct enumeration of admitted parents below N
N=9*2**22
seen={}; charged_prof={}
mixed=set()
for b in range(1,N,9):
    p=profile(b)[:3]; f=free(B13,b)
    key=(min(p[0],4),p[1] if p[1]<7 else 7,p[2]-p[1])
    s=seen.setdefault(key,[0,0]); s[0 if f else 1]+=1
    if f: assert p in THIRTEEN,(b,p)
print("every free admitted b <",N,"has profile in the 13: ok")
for k in sorted(seen): 
    if seen[k][0]: print(" (g,d,D-d)=",k,"free",seen[k][0],"charged",seen[k][1])
# (3) exact residue argument: dyadic classes of modulus <=1024, with (72,55) read as (8,7) on admitted b
DY=[(m,r) for m,r in B13 if m<=1024 and m&(m-1)==0]+[(8,7)]
S=[r for r in range(1024) if all(r%m!=x for m,x in DY)]
U=set()
for p in THIRTEEN:
    m,r=cls(*p); assert 1024%m==0
    c={x for x in range(1024) if x%m==r}; assert not (U&c); U|=c
assert set(S)==U
print("residues mod 1024 free of the small dyadic classes == disjoint union of the 13 profile classes:",len(S),"residues")
# profile is constant on each residue class mod 1024 in S
import random
for r in S:
    ps=set()
    for _ in range(40):
        b=r+1024*random.randrange(10**12)
        b+= ((1-b)*pow(1024,-1,9)%9)*1024  # force b=1 mod 9
        ps.add(profile(b)[:3])
    assert len(ps)==1 and ps<=THIRTEEN
# (4) the remaining classes: where do they sit
rest=[(m,r) for m,r in B13 if (m,r) not in DY and (m,r)!=(72,55)]
for m,r in rest:
    if m%2==0: print(" big dyadic class",(m,r),"residue mod 1024:",r%1024,"in S:",r%1024 in S, "mod 8:",r%8)
    else: print(" 3-adic class",(m,r),"r mod 9 =",r%9)
# the profile of -8 mod 2^40
b=2**40-8; b+=((1-b)*pow(2**40,-1,9)%9)*2**40; print(" profile of an admitted b = -8 mod 2^40:",profile(b)[:3])
# (5) the 21 profiles of the DepthSix reduction vs this list
T21=[(2,d,D) for d,D in [(1,3),(1,4),(2,4),(2,5),(3,5),(3,6),(4,6),(4,7),(5,7),(5,8)]]+[(3,d,D) for d,D in [(0,3),(1,3),(1,4),(2,4),(2,5),(3,5),(3,6),(4,6),(4,7),(5,7),(5,8)]]
ch=[p for p in T21 if p not in THIRTEEN]
for p in ch:
    m,r=cls(*p); assert any(m%mm==0 and r%mm==rr for mm,rr in DY),p
print("of the 21 profiles,",len(ch),"are wholly charged here:",ch)
print("13 minus 21:",sorted(THIRTEEN-set(T21)))
