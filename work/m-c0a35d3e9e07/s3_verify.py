# Independent replay of the replacement leaf in the Lean grammar
# (ThreeHeightSixGateCertificates.Form/Gate/endpoint/connects, Row314ThreeClassBooks.Cls/Mine/GateOk),
# plus a pointwise check with plain shortcut iteration for j < 2000.
from math import gcd
def step(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(f,j):
    c,s=f; assert s%2**j==0
    odd=0; x=c
    for _ in range(j):
        odd+=x%2; x=step(x)
    return (x,3**odd*(s//2**j))
def upper(f): return (9*f[0]-1,9*f[1])
def avoids(a,b,m,r):
    g=gcd(b,m); return a%g!=r%g
def safe(f):
    c,s=f
    r224=c%288==244 and s%288==0 and avoids(c,s,1024,20)
    r235=(c%144==91 and s%144==0 and avoids(3*c,3*s,64,1) and avoids(c,s,82944,11035) and
          all(avoids(c,s,248832,r) for r in [1819,11035,57115,66331,93979,158491,167707,176923,241435]))
    r314=(c%288==82 and s%288==0 and 278<=3*c and avoids(9*c,9*s,1024,2) and avoids(3*c,3*s,512,22)
          and avoids(3*c,3*s,4194304,278))
    return r224 or r235 or r314
MENU=[(576,244,576,245),(1152,1108,1152,1109),(2304,1684,2304,1685),(2304,532,512,20),(4608,532,1024,20)]  # EEven.menu
def mine(f): return any(f[0]%m==r and f[1]%m==0 and avoids(f[0],f[1],sm,sk) for m,r,sm,sk in MENU)
def gate_ok(src,g):
    f,q,bw=g
    return (0<f[0] and f[1]%2**q==0 and safe(f) and f[0]<=2**34*src[0] and f[1]<=2**34*src[1] and mine(f))
def entry(g): f,q,bw=g; return endpoint(upper(f) if bw else f,q)
def exit_(g): f,q,bw=g; return endpoint(f if bw else upper(f),q)
def connects(x,gs,y):
    for g in gs:
        if x!=entry(g): return False
        x=exit_(g)
    return x==y
def leaf_valid(src,clocks,gs):
    return src[1]%2**clocks==0 and all(gate_ok(src,g) for g in gs) and connects(endpoint(src,clocks),gs,endpoint(upper(src),clocks))
SRC=(82+1152*1,1152*576)   # Leaf ⟨82,1152,1,576,13,[...]⟩ : source 1234 + 663552 k
NEW=[((1123156,603979776),26,False),((121307860,65229815808),28,True),((53915860,28991029248),30,True)]
ALT=[((6580,3538944),17,False),((161715412,86973087744),30,True),((280756,150994944),24,True)]
OLD_SRC=(1234,18432)
OLD=[((3700,55296),11,False),((40414996,603979776),26,True),((315892,4718592),19,False),((224884,3359232),9,False),((68231476,1019215872),22,True),((3790612,56623104),21,True)]
def it(n,k):
    for _ in range(k): n=step(n)
    return n
if __name__=='__main__':
    print('control: old EEven leaf l0 valid:',leaf_valid(OLD_SRC,11,OLD))
    for name,gs in (('NEW',NEW),('ALT',ALT)):
        print(name,'Leaf.Valid + GateOk(EEven.menu):',leaf_valid(SRC,13,gs))
        ok=True
        for j in range(2000):
            b=1234+663552*j; x=it(b,13)
            for f,q,bw in gs:
                h=f[0]+f[1]*j; a,o=(9*h-1,h) if bw else (h,9*h-1)
                ok&=(it(a,q)==x); x=it(o,q)
                ok&=(h%288==244 and h%1024!=20 and h%9==1 and h<=2**34*b and (h-3700)%1990656!=0)
            ok&=(x==it(9*b-1,13))
        print(name,'pointwise j<2000 (identities, row 224, not in C-family):',ok)
        for f,q,bw in gs:
            print('  helper',f,'clocks',q,'backwards',bw,'t=(h-1108)/1152' if f[0]%1152==1108 else '', 'meets C-family for some j,j2:',(f[0]-3700)%gcd(f[1],1990656)==0)
