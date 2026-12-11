# cells h = r + 2^m s inside h = 7 mod 8: do x=9B-1 and y=9B+1 (B=82+288h) coalesce uniformly?
import sys
from fractions import Fraction
MMAX=int(sys.argv[1])
def orbit(a,b):
    # x = a*s+b ; follow while parity uniform (a even); return list of forms
    out=[(a,b)]
    while a%2==0 and len(out)<400:
        if b%2==0: a,b=a//2,b//2
        else: a,b=(3*a)//2,(3*b+1)//2
        out.append((a,b))
    return out
closed={}; tot=Fraction(0)
stack=[(7,3)]; openc=0
while stack:
    r,m=stack.pop()
    B0=82+288*r; Bs=288*2**m
    ox=orbit(9*Bs,9*B0-1); oy=orbit(9*Bs,9*B0+1)
    sx={f:i for i,f in enumerate(ox)}
    hit=[(sx[f],j) for j,f in enumerate(oy) if f in sx]
    if hit:
        i,j=min(hit); closed.setdefault(m,[]).append((r,i,j)); tot+=Fraction(8,2**m)
    elif m<MMAX: stack+= [(r,m+1),(r+2**m,m+1)]
    else: openc+=1
print("closed share of h=7 mod 8:",tot,float(tot),"open cells at depth",MMAX,":",openc, float(Fraction(openc*8,2**MMAX)))
for m in sorted(closed): print(m,len(closed[m]),closed[m][:6])
