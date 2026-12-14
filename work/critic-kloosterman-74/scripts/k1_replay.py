# Own replay of the directly checkable numbers of n-e934dc097c (no code from the package is run).
from decimal import Decimal as Dc, getcontext
from fractions import Fraction as F
getcontext().prec=40
def pi():
    # Machin
    def atan_inv(x):
        x=Dc(x); s=Dc(0); t=1/x; n=1; sign=1
        while t>Dc(10)**-45:
            s+=sign*t/n; t/=x*x; n+=2; sign=-sign
        return s
    return 4*(4*atan_inv(5)-atan_inv(239))
P=pi()
kappa=P**4/12600
D=Dc(2).ln()-Dc(3).ln()/2
psi1_4=P*P/6-1-Dc(1)/4-Dc(1)/9
C=P*P*kappa/D**2*psi1_4
print("kappa=pi^4/12600 =",kappa," zeta(4)/140 check:",P**4/90/140)
print("B(4,4)=3!3!/7! =",F(36,5040))
print("D=log2-0.5log3 =",D)
print("C* =",C)
# arithmetic of the tables
for b,(lo,hi,base,pen,tree) in {71:("0.9989206198246","0.9989206198323","0.9990533655336","0.0000182935693","0.9990350719643"),73:("0.9989770364342","0.9989770364420","0.9990998193988","0.0000153164692","0.9990845029296")}.items():
    lo,hi,base,pen,tree=map(Dc,(lo,hi,base,pen,tree))
    print(b,"base-penalty =",base-pen,"(stated",tree,") gap share closed, worst case =",(tree-hi)/(1-hi)," best case =",(tree-lo)/(1-lo))
# four record peaks, shortcut map
def peak(n):
    x=m=n
    while x!=1:
        x=(3*x+1)//2 if x&1 else x>>1
        if x>m: m=x
    return m
recs=[(2358909599867980429759,494114680693632162318569565806744468898092),
      (2745951154258759552159,747970707702602391957078308521226786667248),
      (6232842273168798781471,1114280824873276645118302918827353731800794),
      (8734338249866203194727,1879822070701011922406934535836433803371672)]
for n,p in recs:
    print(n,n.bit_length(),"bits; shortcut peak matches:",peak(n)==p," peak/n^2 = %.3f"%(p/n/n))
