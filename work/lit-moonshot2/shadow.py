"""Shadow normal form near a base point v*: for v = v* + 2^e m the two arms 9v-1, 27v-1 follow the
orbits of 9v*-1, 27v*-1 for e steps. Exact integers.  Usage: shadow.py [vstar] [emax]"""
import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def aff(B,e):
    """T^e(B + 2^e * X) = 3^o * X + T^e(B); returns (o, T^e(B))"""
    o=0
    for _ in range(e):
        o+=B%2; B=T(B)
    return o,B
vs=int(sys.argv[1]) if len(sys.argv)>1 else 1
emax=int(sys.argv[2]) if len(sys.argv)>2 else 24
fails=0;tot=0
for e in range(1,emax+1):
    if vs>=2**e: continue
    o1,c1=aff(9*vs-1,e); o2,c2=aff(27*vs-1,e)
    # lower arm = 3^(o1+2) m + c1 ; upper = 3^(o2+3) m + c2
    print(f"e={e}: G({vs}+2^{e} m) <=> P(3^{o1+2} m + {c1}) => P(3^{o2+3} m + {c2})")
    for m in range(1,400):
        v=vs+2**e*m
        x=9*v-1;y=27*v-1
        for _ in range(e): x=T(x);y=T(y)
        tot+=1
        if x!=3**(o1+2)*m+c1 or y!=3**(o2+3)*m+c2: fails+=1
print("replay",tot,"fails",fails)
