# own code (Dingus105): replay of page 6 of "Simultaneous targets in progressions":
# 3^k | 32b-5, k>=22, w=(32b-5)/3^k, m=2^(k-1) w, c=324m-44, e=288m-44.
# claims: T^(k+4)(m-1)=b, T^(k+5)(2m-1)=9b-1, T^7 c=T^5(m-1), T^7 e=T^3(2m-1), T^22(9c-1)=T^25(9e-1)=-5+3^16 m/2^20; c,e legal (>0, =1 mod 9, <b).
import random, sys
from fractions import Fraction
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def Tn(n,j):
    for _ in range(j): n=T(n)
    return n
# (1) symbolic: forms alpha*mu+beta with m=2^21*mu, mu any integer; parity must be forced by beta at every step
def sym(alpha,beta,steps):
    for _ in range(steps):
        assert alpha%2==0, "parity not forced"
        if beta%2==0: alpha//=2; beta//=2
        else: alpha=3*alpha//2; beta=(3*beta+1)//2
    return alpha,beta
E=2**21
chk=[]
chk.append(sym(324*E,-44,7)==sym(E,-1,5))
chk.append(sym(288*E,-44,7)==sym(2*E,-1,3))
a1=sym(9*324*E,9*(-44)-1,22); a2=sym(9*288*E,9*(-44)-1,25)
chk.append(a1==a2 and a1==(3**16*E//2**20,-5) and (3**16*E)%2**20==0)
print("symbolic (m=2^21*mu, all integers mu):",chk, "common value",a1,"= 2*3^16*mu - 5")
# (2) T^(k+4)(m-1)=b and T^(k+5)(2m-1)=9b-1 for all w in a full residue system mod 32 (symbolic in the 2-adic digits beyond k-1 is the identity T^r(2^r w-1)=3^r w-1)
random.seed(105); bad=0; n=0
for k in range(22,61):
    for trial in range(400):
        bits=random.choice([8,40,200,1500])
        while True:
            w=random.getrandbits(bits)|1
            if (3**k*w+5)%32==0: break
        b=(3**k*w+5)//32; m=2**(k-1)*w; c=324*m-44; e=288*m-44; n+=1
        ok = Tn(m-1,k+4)==b and Tn(2*m-1,k+5)==9*b-1 and Tn(c,7)==Tn(m-1,5) and Tn(e,7)==Tn(2*m-1,3) \
             and Tn(9*c-1,22)==Tn(9*e-1,25)==-5+3**16*m//2**20 and (3**16*m)%2**20==0 \
             and 0<c<b and 0<e<b and c%9==1 and e%9==1 and b%9 in (1,4,7)
        bad+= (not ok)
print("random replay: k=22..60, %d buyers b (w up to 1500 bits): %d failures"%(n,bad))
# exhaustive small: every b < 3^22*4000 with 3^22 | 32b-5
bad=0;n=0
for w in range(1,4000,2):
    if (3**22*w+5)%32: continue
    k=22
    while w%3==0 and False: pass
    b=(3**22*w+5)//32; m=2**21*w; c=324*m-44; e=288*m-44; n+=1
    ok = Tn(m-1,26)==b and Tn(2*m-1,27)==9*b-1 and Tn(c,7)==Tn(m-1,5) and Tn(e,7)==Tn(2*m-1,3) and Tn(9*c-1,22)==Tn(9*e-1,25)==-5+3**16*m//2**20 and 0<c<b and 0<e<b
    bad+=(not ok)
print("first %d buyers with 3^22 | 32b-5: %d failures"%(n,bad))
# threshold k: c<b iff 5184*(2/3)^k<1 approx
for k in (20,21,22): 
    w=11 if (3**k*11+5)%32==0 else next(w for w in range(1,200,2) if (3**k*w+5)%32==0)
    b=(3**k*w+5)//32; m=2**(k-1)*w; print("k=%d: c<b %s, 5184*(2/3)^k=%.3f"%(k,324*m-44<b,5184*(2/3)**k))
# b mod 9: is the buyer itself legal (b = 1 mod 9)? 
print("b mod 9 over w:", sorted({((3**22*w+5)//32)%9 for w in range(1,2000,2) if (3**22*w+5)%32==0}))
