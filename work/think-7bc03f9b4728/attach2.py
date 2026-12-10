# centres -8 (ancestors of B) and -11 (ancestors of 2*s_2): y = rho*r*(B+8) - M, rho = 1 or 3/2
from fractions import Fraction as Fr
def step(m): return m//2 if m%2==0 else (3*m-1)//2
LIM=4*10**6
out=[]
for M in range(1,LIM):
    r16=M%16
    if r16 not in (6,7): continue
    m=M;k=0;b=0
    while m!=1 and m not in (5,7,10,17):
        if m in (8,11):
            r=Fr(2**k,3**b)*(1 if m==8 else Fr(3,2))
            lim=1 if r16==6 else 9
            if r<lim: out.append((M,M%144,'c=y' if r16==6 else '9c-1=y',m,k,b,float(r)))
        if m%2: b+=1
        m=step(m);k+=1
        if m<M and m>64 and False: break
print(out)
