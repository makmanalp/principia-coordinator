from fractions import Fraction as F
import itertools
c1,c2=F(3,100),F(8,100)
def RU(a,b,x):
    if x<=a: return F(0)
    if x<=b: return (x-a)**2/(4*((b-a)/2))
    return x-(a+b)/2
def R(pL,pH,mu,s,x):
    q=1-pL-pH
    return pL*max(x-c1,0)+pH*max(x-c2,0)+q*RU(mu-s,mu+s,x)
ps=[F(k,20) for k in range(0,21)]
n=0;bad=0
for pL in ps:
  for pH in ps:
    q=1-pL-pH
    if q<=0: continue
    mu=F(55,1000)+F(25,1000)*(pL-pH)/q
    # mean
    assert c1*pL+c2*pH+q*mu==F(55,1000)
    smax=min(mu-c1,c2-mu)
    if smax<=0: continue
    for s in {smax,smax/2,smax/3,F(1,1000)}:
      if s>smax or s<=0: continue
      n+=1
      Rf=lambda x:R(pL,pH,mu,s,x)
      assert Rf(c2)==F(25,1000)
      for x in [c2,F(9,100),F(1,10),F(3,10)]: assert Rf(x)==x-F(55,1000)
      # R=0 below .03
      for x in [F(0),F(1,100),c1]: assert Rf(x)==0
      # supporting line for x<=.08 and slope claims
      for k in range(0,81):
        x=F(k,1000)
        assert Rf(x)>=F(25,1000)+(1-pH)*(x-c2), (pL,pH,s,x)
        assert Rf(x)>=pL*max(x-c1,0)
      # derivs (difference quotients)
      h=F(1,10**9)
      assert abs((Rf(c1+h)-Rf(c1))/h-pL)<=F(1,10**5)+ q*h/(4*s)
      assert abs((Rf(c2)-Rf(c2-h))/h-(1-pH))<=F(1,10**5)+h/s
      assert (Rf(c2+h)-Rf(c2))/h==1
      # variance
      m2=c1**2*pL+c2**2*pH+q*(mu**2+s**2/3)
      var=m2-F(55,1000)**2
      assert var==(pL+pH)/1600+q*s**2/3+F(25,1000)**2*(pL-pH)**2/q
      # swap
      mu2=F(55,1000)+F(25,1000)*(pH-pL)/q
      assert mu2==2*F(55,1000)-mu
print("ok",n)
# instance
def inst(pL,pH,s):
    q=1-pL-pH; mu=F(55,1000)+F(25,1000)*(pL-pH)/q
    return lambda x:R(pL,pH,mu,s,x)
A=inst(F(3,10),F(1,10),F(5,1000));B=inst(F(1,10),F(3,10),F(5,1000))
print(A(F(4,100)),B(F(4,100)),A(F(7,100)),B(F(7,100)))
