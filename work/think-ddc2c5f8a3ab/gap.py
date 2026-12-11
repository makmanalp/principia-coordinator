import re,sys
from fractions import Fraction
src=open(sys.argv[1]).read()
r901=int(re.search(r'def r901 : ℕ := (0x[0-9a-f]+)',src).group(1),16)
assert r901<2**901 and r901%4096==1370
K=196609
def T(x): return x//2 if x%2==0 else (3*x+1)//2
# symbolic: T^d(B) = (3^o B + c)/2^d for B = r901 + 2^901 s
x=r901; o=0; c=0  # T^d(r901+2^901 s) = x_d + 3^o 2^(901-d) s
rows=[]
bad=[]
for d in range(1,901):
    if x%2: x=(3*x+1)//2; o+=1
    else: x//=2
    rho=Fraction(3**o,2**d)
    # residue of T^d B mod 2^(901-d) is x mod 2^(901-d)
    m=min(12,901-d)
    res_ok = (x % 2**m)==(1370 % 2**m)
    full = (x % 2**(901-d))==(r901 % 2**(901-d))
    size_ok = Fraction(1,2) < rho < 2   # T^dB/B -> rho (exact: T^dB = rho*B + c/2^d, c>=0)
    rows.append((d,o,float(rho),res_ok,full))
    if size_ok and res_ok: bad.append((d,o,float(rho),m,full))
print("min rho over d<=901:",min(r[2] for r in rows),"at d=",min(rows,key=lambda r:r[2])[0])
print("d with rho<2:",[ (r[0],round(r[2],4)) for r in rows if r[2]<2][:40], "count",sum(1 for r in rows if r[2]<2))
print("d with rho<=4:",sum(1 for r in rows if r[2]<=4), "last such d:",max([r[0] for r in rows if r[2]<=4] or [0]))
print("d<=889 with T^dB ≡1370 mod 4096:",[r[0] for r in rows if r[3] and r[0]<=889])
print("bad (size window and residue compatible):",bad)
print("o_901=",o,"rho_901=",float(Fraction(3**o,2**901)))
