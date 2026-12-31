from fractions import Fraction as F
def ceil(q): return -((-q.numerator)//q.denominator)
def rnd(q): return (2*q.numerator+q.denominator)//(2*q.denominator)  # round half up
neg=pos=zero=0; idfail=0
for L in range(5,45):
  for R in range(5,45):
    M=3**(R+1); t=pow(2**(L+1),-1,M)
    y=lambda j: F(1,2)-3*F(2**j,3**j)*3**L*t
    cs={j:ceil(y(j)) for j in range(L+R,L+R+5)}
    m=lambda j: cs[j+1]-cs[j]
    J=L+R+1; d=3*m(J+1)-2*m(J)
    b=F(2**R*(2**(L+1)*t-1),3**(R+1))
    assert b.denominator==1
    if d!=4*b-3*rnd(F(4,3)*b): idfail+=1
    if d<0: neg+=1
    elif d>0: pos+=1
    else: zero+=1
print('neg',neg,'pos',pos,'zero',zero,'identity failures',idfail)
mism=0
for L in range(5,45):
  for R in range(5,45):
    M=3**(R+1); t=pow(2**(L+1),-1,M)
    y=lambda j: F(1,2)-3*F(2**j,3**j)*3**L*t
    J=L+R+1; cs={j:ceil(y(j)) for j in (J,J+1,J+2)}
    d=3*(cs[J+2]-cs[J+1])-2*(cs[J+1]-cs[J])
    lifts=(pow(2,L+1)*t-1)%(3**(R+2))==0
    if (d==0)!=lifts: mism+=1
print('zero defect <=> 2^(L+1)t = 1 mod 3^(R+2): mismatches',mism)
