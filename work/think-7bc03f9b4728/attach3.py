# upper window, all w, exact integrality: y = 2^a 3^E v - M, a = D+k-j0-11w, E = b0+2-b+7w >= 0
from fractions import Fraction as Fr
def step(m): return m//2 if m%2==0 else (3*m-1)//2
CYC=[55,82,41,61,91,136,68,34,17,25,37]
beta=[0]
for m in CYC[:-1]: beta.append(beta[-1]+(m%2))
pos={m:i for i,m in enumerate(CYC)}
R=Fr(3**7,2**11); LIM=4*10**6
raw=[];full=[]
for M in range(1,LIM):
    r16=M%16
    if r16 not in (6,7): continue
    m=M;k=0;b=0
    while m!=1 and m not in pos and m not in (5,7,10):
        if m%2: b+=1
        m=step(m);k+=1
    if m not in pos: continue
    j0=pos[m];b0=beta[j0]
    w=max(0,-((-(b-b0-2))//7))
    lim=1 if r16==6 else 9
    while True:
        E=b0+2-b+7*w
        F=Fr(2**k,2**j0)*R**w*Fr(3**(b0+2),3**b)   # 2^(a-D) 3^E
        if F>=lim: break
        raw.append((M,r16,k,b,j0,w,E,float(F)))
        ex=(1+k-j0-11*w)%54
        y81=(3**E*(-pow(2,ex,81))-M)%81
        if (r16==6 and y81%9==1) or (r16==7 and y81==8): full.append((M,r16,k,b,j0,w,E,float(F)))
        w+=1
print("mod 16 only:",raw); print("with exact mod 9 / mod 81 conditions:",full)
