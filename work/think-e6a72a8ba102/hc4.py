# (b') transfer to a cell with further forced binary digits: prefix (towers h=96,j=18) + word W ending at low height.
import math
from fractions import Fraction as Fr
from math import log2
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x): return (x&-x).bit_length()-1
def build(h,j,W,d,t,p=256,cof=0):
    m2=2**104; u0=(8571*pow(3,-(p-19),m2))%m2
    st={'a0':0,'mod':1}
    F=lambda a:2**p*(u0+m2*a)
    def lift(val,e):
        a0,mod=st['a0'],st['mod']
        v0=val(a0); v1=val(a0+mod)-v0; g=3**e; c=math.gcd(v1,g)
        assert v0%c==0
        s=(-(v0//c)*pow(v1//c,-1,g//c))%(g//c)
        st['a0']=a0+mod*s; st['mod']=mod*(g//c)
    lift(lambda a:2**t*(9*F(a)-1)+1,d)
    cur=lambda a:2**d*((2**t*(9*F(a)-1)+1)//3**d)-1      # point after W
    for ch in reversed(W):
        prev=cur
        if ch=='H': cur=(lambda pr: lambda a:2*pr(a))(prev)
        else:
            lift((lambda pr: lambda a:2*pr(a)-1)(prev),1)
            cur=(lambda pr: lambda a:(2*pr(a)-1)//3)(prev)
    X=cur
    lift(lambda a:2*X(a)+1,j-1)
    u1=lambda a:(2*X(a)+1)//3**(j-1)
    lift(lambda a:2**j*u1(a)-1,h+2)
    w=lambda a:(2**j*u1(a)-1)//3**(h+2)
    lift(lambda a:2**h*w(a)-17,10)
    a=st['a0']+st['mod']*cof
    return F(a),(2**h*w(a)-17)//243
h,j=96,18
W='H'*64+'OOH'+'OH'*3
Lodd=2+1+(h+2)+(j-1)+W.count('O'); L=h+j+7+len(W)
lr=Lodd*log2(3)-L+log2(64/243)
print("prefix length",L,"odd",Lodd,"final prefix slope rho_L = 2^%.3f"%(Lodd*log2(3)-L))
lam0=0.6943574774775247; per=2*3**7
for s in range(0,400):
    t=408+per*s
    if t<lr+5: continue
    d=int((t-lr+log2(2/3))/log2(1.5))-1
    while lr+d*log2(1.5)-t<=log2(2/3): d+=1
    lam=2**(lr+d*log2(1.5)-t)
    if lam0+1e-6<lam<1-1e-6: break
for cof in (0,1,2):
    Fv,k=build(h,j,W,d,t,cof=cof)
    assert k>0 and k%243==0
    B=10+144*k; f=17+243*k; n=4*B-1
    assert v2(f)==h and v2(3**(h+2)*(f>>h)+1)==j
    x=n; mn=None; word=''
    for i in range(L+d+t):
        word+='HO'[x%2]; x=T(x); assert x>=n
        if i>=h+j+7 and (mn is None or Fr(x,n)<mn): mn=Fr(x,n)
    assert word[h+j+7:L]==W and word[L:L+d]=='O'*d and word[L+d:]=='H'*t
    assert x==9*Fv-1; C=(16*Fv-2)//27; assert C%144==10 and (64*x-251)//243==4*C-1 and 2*B<3*C<3*B
    y=9*C-1
    for want in (1,0,1,1): assert y%2==want; y=T(y)
    assert y==x
    # E over the complete bit-length horizon
    xx=n; ok=True
    for i in range(n.bit_length()):
        xx=T(xx); ok&= xx>=n
    print(f"cof={cof}: t={t} d={d} C/B={float(Fr(C,B)):.6f} bits(n)={n.bit_length()} min height after towers={float(mn):.3f} E(n) over full horizon={ok}; x mod 3^8={x%3**8}")
