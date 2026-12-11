# explicit merged classes for the 679 mod 1024 one-arm family, upper arms
# X(s)=9*parent(679+1024 s)-1, Y(s)=9*parent(143+216 s)-1, parent(h)=82+288h
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
X=lambda s:9*(82+288*(679+1024*s))-1
Y=lambda s:9*(82+288*(143+216*s))-1
M=14
found=[]  # (r,m) minimal
for m in range(1,M+1):
    for r in range(2**m):
        if any(r%2**mm==rr for rr,mm in found): continue
        ok=all(it(X(r+2**m*t),15+m)==it(Y(r+2**m*t),8+m) for t in range(0,6))
        if ok: found.append((r,m))
from fractions import Fraction
tot=Fraction(0)
bym={}
for r,m in found: tot+=Fraction(1,2**m); bym.setdefault(m,[]).append(r)
for m in sorted(bym): print("m=%d clocks (%d,%d) residues s mod 2^%d:"%(m,15+m,8+m,m),bym[m] if len(bym[m])<=12 else "%d classes, first %s"%(len(bym[m]),bym[m][:8]))
print("total measure through m<=%d:"%M,tot,float(tot))
