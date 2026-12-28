"""Replay of n-2ee1f44b42 section 5 numerical case (own stdlib code)."""
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from math import gcd
getcontext().prec = 80
K, S, D = 397560349370386783, 630118245525664765, 400000
beta = Decimal(3).ln() / Decimal(2).ln()
Delta = Decimal(S) - Decimal(K)*beta
print('gcd', gcd(K, S), 'Delta', Delta, '<2.19e-19', Delta < Decimal('2.19e-19'), '<=1/K', Delta <= 1/Decimal(K))
u, a = 1, S % K
v, b = 1, K - S % K       # (v, -b) with -b = (S mod K) - K
while max(a, b) > D:
    if a < b:   # add vector with smaller |second coord| to the larger: (v,-b)+(u,a)
        v, b = v + u, b - a
    else:
        u, a = u + v, a - b
s = a + b
print('a,b,u,v', a, b, u, v, 'D<s<=2D', D < s <= 2*D)
print('ub+va==K', u*b + v*a == K, 'uS=a', (u*S - a) % K == 0, 'vS=-b', (v*S + b) % K == 0)
T = min(u, v); print('T', T)
# E bound with ln2 > .69 and Delta < 2.19e-19, rational cross-multiplication
Eub = Fr(219, 10**21)/s + Fr(2*(a*b+1), 1)/(Fr(69, 100)*K*K)
print('E <', float(Eub), '< 965e-27', Eub < Fr(965, 10**27))
print('m E < ', float(2**78 * Eub), '< .292', 2**78*Eub < Fr(292, 1000))
print('2ab*1e-12', 2*a*b*1e-12, '< .058', Fr(2*a*b, 10**12) < Fr(58, 1000))
# separation check: ranks at travel separation 0<t<T have circular distance >= s (spot check small t)
def circ(t): r = t*S % K; return min(r, K - r)
print('min circular distance over t<2e5:', min(circ(t) for t in range(1, 200000)), '>= s', s)
