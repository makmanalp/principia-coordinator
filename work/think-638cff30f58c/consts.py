# constants of the drift lemma: E[rho_T^s | F] <= lam rho^s + C
import math
def consts(s, E=4000):
    x = 2**s * (1 - math.sqrt(1 - 0.75**s)); lam = 0.75**s; mu = (1.5**s + 0.5**s)/2
    Q0 = 2**(-s-1) / (1 - 2**(-s-1)*x); Q1 = 0.5*2**(-s)*x + 0.5*1.5**s*Q0
    def a(e):  # val_2(3^e-1)
        e = abs(e); 
        if e % 2: return 1
        v = 0
        while e % 2 == 0: e //= 2; v += 1
        return v + 2
    S = 2*Q1 + 1 + Q0
    for e in range(2, E): S += (a(e)+2) * x**(e-1)
    for e in range(1, E): S += (a(e)+2) * Q0 * x**e
    C = 2**(-s) * S
    return x, lam, mu, Q0, Q1, C, (2*C/(1-lam))**(1/s)
for s in (0.3, 0.4, 0.5, 0.6, 0.7, 0.8):
    print(s, ['%.4g' % z for z in consts(s)])
