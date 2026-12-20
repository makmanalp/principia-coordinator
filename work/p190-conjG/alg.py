import sympy as sp
g,a,b,k,d=sp.symbols('g a b k d')
X=g+((-2+2*a)-g)*b
FG1=g+((-2+((3*X+g)/2+2)*k)-g)*d
TG1=(3*(g+((-2+2*(a*k))-g)*(b*d))+g)/2
print(sp.expand(2*(TG1-FG1)-((1-k)*d*(4+4*g-3*b*g-6*b)+2*g*(1-d))))
FB1=g+((-2+((3*X-2)/2+2)*k)-g)*d
TB1=(3*(g+((-2+2*(a*k/2))-g)*(2*b*d))+g)/2
E=2*(TB1-FB1)
C=g*(1-2*b*d)-(2*b*d)*(2*(1-a*k/2))
print(sp.expand(E-(2*C+d*(1-b)*(2*g+4-3*g*k-2*k)+4*b*d*k*(1-a))))
