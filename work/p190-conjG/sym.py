import sympy as sp
g,al,be,ka,de=sp.symbols('g alpha beta kappa delta',positive=True)
B0=lambda x:(x-2)/2
G0n=lambda x,t: g+t*(x-g)
B0n=lambda x,t: -2+t*(x+2)
G1=lambda x:(3*x+g)/2
B1=lambda x:(3*x-2)/2
# l=G1
F=G0n(B0n(G1(G0n(B0n(0,al),be)),ka),de)
T=G1(G0n(B0n(0,al*ka),be*de))
print("G1 case T-F:",sp.factor(sp.expand(T-F)))
# l=B1, r=a+c+1, h=b+d ; targets: b1=0: B0^r G0^{h-1} G1 ; b1=1: B0^{r-1} G0^h B1
F2=G0n(B0n(B1(G0n(B0n(0,al),be)),ka),de)
T1=B1(G0n(B0n(0,al*ka),be*de))
T0=G1(G0n(B0n(0,al*ka/2),2*be*de))
print("B1 case T1-F:",sp.factor(sp.expand(T1-F2)))
print("B1 case T0-F:",sp.factor(sp.expand(T0-F2)))
