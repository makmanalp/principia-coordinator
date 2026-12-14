# (a) planted-map Parseval term (control row 11), (b) exponent arithmetic of n-4e0e5a7041 with exact fractions.
import math
from fractions import Fraction as F
def sigma3_2a3j(a,j): return ((8**(a+1)-1)//7)*((27**(j+1)-1)//26)
for LX in (10,16,22,28,34,40):
    X=2.0**LX; s=0.0
    for j in range(2,80):
        for a in range(0,200):
            n=2**a*3**j
            if n>60*X: break
            s+=240*sigma3_2a3j(a,j)*math.exp(-2*math.pi*n/X)
    print("X=2^%d  sqrt(planted mass)/X^1.5 = %.2f   /(X^1.5 sqrt(log2 X)) = %.3f"%(LX,math.sqrt(s)/X**1.5,math.sqrt(s)/X**1.5/math.sqrt(LX)))
# (b)
print("tail: 2*(76/125-1/2)^2 =",2*(76/125-.5)**2," > (4/125) ln2 =",4/125*math.log(2), 2*(76/125-.5)**2>4/125*math.log(2))
print("3^76 < 2^121:",3**76<2**121, " 3^77<2^122?",3**77<2**122)
print("2/(125*5) > 1/400:",F(2,625)>F(1,400))
print("(6): D^(2+9/8+1)=D^",F(2)+F(9,8)+1," -> q^",(F(2)+F(9,8)+1)/5-1,"; second D^",F(2)+F(9,8),"-> R^",F(101,100)*((F(2)+F(9,8))/5+1)," < 2")
d=F(1)  # exponents in units of delta
print("(9): 2+9*261/2-2000 =",F(2)+F(9*261,2)-2000," ; with 580 lines:",F(2)+F(9*261,2)-2000+580)
print("heavy lines: 2*257+64 =",2*257+64," ; (10): 32+2-64 =",32+2-64," ; duality: (7/2+2d)/2 - 7/4 - 5d -> ",F(2,2)-5,"delta")
for dl in (F(1,10**15),F(1,10**7)):
    print("delta=",float(dl)," 800001*delta=",float(800001*dl)," 260*delta<=0.01:",260*dl<=F(1,100))
a=F(1,10**9); d1=F(1,10**15); d2=F(1,10**7); sg=d1/1000
print("section 12 exponent - 2 =",float(4*a+12*d1-d2/2+140*sg)," <= -4e-8:",4*a+12*d1-d2/2+140*sg<=F(-4,10**8))
print("separation: 0.16+alpha+0.081 =",float(F(16,100)+a+F(81,1000))," < 0.99 ; 2^b>R^0.081: 0.12>0.081")
print("S 7-8 with b=0.06 l, m=0.02 l: sigma<m/(50 l)=",0.02/50," 36H+11<=m needs 36 sigma<0.02:",36*float(sg)<0.02)
print("clock: 1.01/2/5 =",1.01/2/5," (0.101 j)")
