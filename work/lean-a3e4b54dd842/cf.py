from decimal import Decimal, getcontext
getcontext().prec = 120
c = Decimal(3).ln()/Decimal(2).ln()
ln2 = Decimal(2).ln()
eps = Decimal(1)/Decimal(100*18**5)
# continued fraction convergents
x = c; a=[]; 
p0,q0,p1,q1 = 0,1,1,0
for i in range(30):
    ai = int(x); a.append(ai)
    p0,q0,p1,q1 = p1,q1,ai*p1+p0, ai*q1+q0
    x = 1/(x-ai)
    e, L = q1, p1
    d = e*c - L   # log2(3^e/2^L)
    delta = (d*ln2).exp() - 1
    ok = (delta>0 and delta <= eps/9) or (delta<0 and -delta <= eps/18)
    print(i, ai, e, L, "%.3e"%float(delta), "%.3e"%float(eps), ok)
