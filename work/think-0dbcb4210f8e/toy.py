# Toy check of deterministic equal-rate separation.
# Sources n1(x)=x, n2(x)=3x+2 at germ xi=-1 (both z_i=-1, all-odd, equal rate log2(3/2)).
# Tail relation y2 = 3*y1 + 2.  live(n): T^k n >= n for all k <= 1+floor(log2 n).
from fractions import Fraction
def T(n): return (3*n+1)//2 if n&1 else n//2
def live(n):
    y=n
    for k in range(n.bit_length()):   # L(n)=bit_length
        y=T(y)
        if y<n: return False
    return True
def first_drop(n):
    y=n
    for k in range(1,n.bit_length()+1):
        y=T(y)
        if y<n: return k
    return None
def padic(fr,R):  # rational with odd denominator -> residue mod 2^R
    return fr.numerator*pow(fr.denominator,-1,1<<R)%(1<<R)
res={}
for M in (30,40,60,90,150,300):
    for name,w in (('1live2dead',Fraction(-8,9)),('1dead2live',Fraction(0))):
        found=None
        for R in range(2,2*M):
            wr=padic(w,R)
            # y1 = T^M(x) = 3^M (u+1) - 1 == w mod 2^R
            u=((wr+1)*pow(3**M,-1,1<<R)-1)%(1<<R)
            for q in (1,2,3):
                x=(1<<M)-1+(1<<M)*(u+(q<<R))
                n1,n2=x,3*x+2
                s=(live(n1),live(n2))
                if s==((True,False) if name=='1live2dead' else (False,True)):
                    found=(R,q,x.bit_length(),first_drop(n1),first_drop(n2)); break
            if found: break
        print(M,name,'R,q,bits(x),drop1,drop2 =',found)
