K=196609; z0=79714593013759; v0=185926797938312016626
def T(x): return x//2 if x%2==0 else (3*x+1)//2
x=z0; par=[]
for i in range(47): par.append(x%2); x=T(x)
assert x==v0 and sum(par)==43 and [i for i,p in enumerate(par) if p==0]==[39,41,42,45]
assert z0<2**47 and v0%729==101
print("slope ineq K*81*2^47 <= 8*3^43:",K*81*2**47<=8*3**43, "ratio",K*81*2**47/(8*3**43))
print("const ineq 81*K*z0 <= 810+8*(v0-101):",81*K*z0<=810+8*(v0-101))
M=3**42; tau=((v0+1)//3*pow(2,-1,M))%M; assert (6*tau-1-v0)%3**43==0 and tau%243==17
print("tau =",tau,"mod 3^42 =",M)
print("lower n=37: 27K(1+3^37*2)+2 <= 2^82 :",27*K*(1+3**37*2)+2<=2**82, "n=36 fails:",27*K*(3**36*2)>2**80, 27*K*(3**36*4)>2**81)
# discrete log of tau base 2 mod 3^42
l=next(e for e in range(6) if pow(2,e,9)==tau%9); o=6
for m in range(3,43):
    l=next(l+j*o for j in range(3) if pow(2,l+j*o,3**m)==tau%3**m); o*=3
assert pow(2,l,M)==tau and o==2*3**41
print("w=1: L == ",l,"mod",o, " L mod 162 =",l%162)
