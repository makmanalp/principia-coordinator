"""Replay of 41f05371 numerical target (own stdlib code)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 80
K, S = 397560349370386783, 630118245525664765
a, u, b, v = 583662, 615582794569, 515431, 137528045312
print('uS=a', (u*S - a) % K == 0, 'vS=-b', (v*S + b) % K == 0, 'ub+va=K', u*b + v*a == K)
ln2 = Dm(2).ln(); beta = Dm(3).ln()/ln2
Delta = Dm(S) - Dm(K)*beta
print('K*Delta', Dm(K)*Delta)
x = (b + v*Delta)/K; y = (a - u*Delta)/K
def p2(t): return (t*ln2).exp()
for e in (78, 90, 95):
    m = Dm(2)**e
    B = (3*m+1)*(p2(x)-1)/b + 3*m*(p2(-y)-1)/a
    r1 = B + (3*(a-1)*Dm('1e-7') + (b+1)*Dm('2e-7'))/2
    r2 = B + (3*a*Dm('1e-7') + (b-1)*Dm('2e-7'))/2
    print('m=2^%d' % e, 'B=%.6f' % B, 'RHS1=%.6f' % r1, 'RHS2=%.6f' % r2, 'both<1/2', r1 < Dm('0.5') and r2 < Dm('0.5'))
print('(2^x-1)/b', (p2(x)-1)/b)
