from fractions import Fraction as F
import math
def ceil(q): return -((-q.numerator)//q.denominator)
bad=[]; tot=0; patterns={}
for L in range(5,45):
  for R in range(5,45):
    M=3**(R+1); t=pow(2**(L+1),-1,M)  # smallest positive
    U=lambda j: F(2**j,3**j)*3**L*t
    y=lambda j: F(1,2)-3*U(j)
    c={}
    def cy(j):
      if j not in c: c[j]=ceil(y(j))
      return c[j]
    m=lambda j: cy(j+1)-cy(j)
    nz=[(j,3*m(j+1)-2*m(j)) for j in range(0,L+R+1) if 3*m(j+1)-2*m(j)!=0]
    tot+=1
    if nz!=[(L,-1),(L+1,3),(L+2,-2)]: bad.append((L,R,nz[:6]))
print('cases',tot,'mismatches',len(bad)); print(bad[:5])
# boundary and integer-distance probes
mind=F(1); ext=0
for L in range(5,45):
  for R in range(5,45):
    M=3**(R+1); t=pow(2**(L+1),-1,M)
    ys=[F(1,2)-3*F(2**j,3**j)*3**L*t for j in range(0,L+R+4)]
    cs=[ceil(v) for v in ys]
    ms=[cs[j+1]-cs[j] for j in range(len(cs)-1)]
    if 3*ms[L+R+2]-2*ms[L+R+1]!=0: ext+=1
    for v in ys[:L+R+3]:
      d=min(v-math.floor(v), ceil(v)-v); mind=min(mind,d)
print('nonzero at j=L+R+1:',ext,'of 1600; min dist of y_j (j<=L+R+2) to integers:',mind,float(mind))
