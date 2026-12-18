#!/usr/bin/env python3
"""(1) affine data of the t=50 class identity; (2) literal world-transfer check in 3x+d, d=5,-1,13 (control row 1);
(3) sample of the family at large heights. usage: extras.py"""
W="01001111111010111111010110101110101011011000000100"; delta=21; t=len(W)
def Td(n,d): return n//2 if n%2==0 else (3*n+d)//2
def Tn(n,j,d=1):
    for _ in range(j): n=Td(n,d)
    return n
def residue(W,d):
    v=0;r=0;mod=1;num=1
    for ch in W:
        want=int(ch)
        if v%2!=want: r+=mod; v+=num
        v=Td(v,d)
        if want: num*=3
        mod*=2
    return r,v,num
r,v,num=residue(W,1)
a=W.count('1')
print("t",t,"ones in W_y",a,"rho",r,"u0=rho+1",r+1)
print("T^50(rho + 2^50 m) = %d + 3^%d m"%(v,a), "check slope", num==3**a)
z0=3**delta*(r+1)-1
print("x-side start 3^21*u0-1 =",z0, " T^50 =",Tn(z0,t), "equal:",Tn(z0,t)==v, " x-side ones:", a-delta)
wz=''.join(str(Tn(z0,i)%2) for i in range(t)); print("W_x =",wz, "ones",wz.count('1'))
for d in (5,-1,13,7):
    rd,vd,nd=residue(W,d)
    ok=all(Tn(3**delta*(rd+(m<<t)+d)-d,t,d)==Tn(rd+(m<<t),t,d) for m in range(1,60))
    print(f"world 3x+{d}: literal class y={rd} mod 2^50, z=3^21(y+d)-d: merge at t on 59 lifts: {ok}")
