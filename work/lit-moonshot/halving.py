# Halving transfer for callbacks. Q(B): P(B) <-> P(9B-1), and 9B-1 = T^2(4B-1), so Q(B) is "B ~ 4B-1".
# Hence Q(2v) <-> Q(v) whenever the arms 4v-1 and 8v-1 merge (free for v = 3 mod 4: ForwardFreeHalving.two_meet).
# Test: on each open family (row, height, all cofactors k) do the arms (2^i B - 1, 2^(i+1) B - 1) merge as affine forms in k?
def arm(a,b,maxsteps=400):
    out=[(a,b)]
    while b%2==0 and len(out)<maxsteps:
        if a%2: a,b=(3*a+1)//2,3*b//2
        else: a,b=a//2,b//2
        out.append((a,b))
    return out
def fam(row,h):
    if row==224:
        m=pow(2,h+2,9); nu=next(n for n in range(1,18,2) if (20+m*n)%9==1); M=18
        return 20+2**(h+2)*nu, 2**(h+2)*M
    if row==303:
        nu=next(n for n in range(1,54,2) if (2**h*n)%27==2); M=54
        return (1+2**h*nu)//3, 2**h*M//3
    if row==314:
        nu=next(n for n in range(1,162,2) if (2**h*n-46)%162==0); M=162
        return (2+2**(h+4)*nu)//9, 2**(h+4)*M//9
def meet(f,g):
    d={x:i for i,x in enumerate(f)}
    best=None
    for j,x in enumerate(g):
        if x in d: return (d[x],j,x)
    return None
import sys
for row,hs in ((224,range(3,19)),(303,range(4,21)),(314,range(1,20))):
    for h in hs:
        B0,B1=fam(row,h)
        assert B0%9==1 and B1%9==0
        res=[]
        for i in (-2,-1,0,1,2,3):
            # arms 2^(i+2) B - 1 and 2^(i+3) B - 1  (G at v = 2^i B)
            if i<0 and (B0%(2**-i) or B1%(2**-i)): continue
            sc=lambda e:(B0*2**e-1 if e>=0 else B0//2**-e-1, B1*2**e if e>=0 else B1//2**-e)
            f=arm(*sc(i+2)); g=arm(*sc(i+3)); m=meet(f,g)
            res.append((i, m[:2] if m else None))
        print(row,h,"v2(B)=%d"%((B0&-B0).bit_length()-1 if B1%(2*(B0&-B0))==0 else -1),res)
