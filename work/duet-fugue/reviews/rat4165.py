"""Replay of 732ac23f rational counterexample and identity (2) of 17dcfbb2 (own stdlib code)."""
from fractions import Fraction as Fr
from math import log2, log
K, S = 41, 65
es = [int(c) for c in '12121211311312121212211311212221212211132']
assert len(es) == K and sum(es) == S
D = 2**S - 3**K
x = [Fr(322006283930812805615, D)]
for i in range(K):
    x.append((3*x[-1] + 1) / 2**es[i])
print('closure', x[K] == x[0], 'D', D)
xs = x[:K]
assert all(v.numerator % 2 == 1 and v.denominator % 2 == 1 for v in xs)
print('distinct numerators', len({v.numerator for v in xs}) == K)
m = min(xs)
def lift(v):
    while v < m: v *= 2
    while v >= 2*m: v /= 2
    return v
L = [lift(v) for v in xs]
order = sorted(range(K), key=lambda i: L[i])
rank = {i: r for r, i in enumerate(order)}
print('rank = 65 i mod 41', all(rank[i] == (S*i) % K for i in range(K)))
R = [L[order[r]] for r in range(K)]
def Rx(j): q, r = divmod(j, K); return R[r] * Fr(2)**q
xr = [xs[order[r]] for r in range(K)]
def Fx(j): q, r = divmod(j, K); return (R[r] / xr[r]) * Fr(2)**q
C = lambda j: Rx(j-1) - 2*Rx(j) + Rx(j+1)
print('strict convexity incl. join', all(C(j) > 0 for j in range(K+1)))
print('true order R_{j+S}=3R_j+F_j', all(Rx(j+S) == 3*Rx(j) + Fx(j) for j in range(K)))
h = 20
print('factors at 21,22,86,87', [Fx(j) for j in (h+1, h+2, h+1+S, h+2+S)], 'F_h', Fx(h))
print('D*C21, D*C22', D*C(21), D*C(22), ' images 3x?', C(21+S) == 3*C(21), C(22+S) == 3*C(22))
print('24*(DC21+DC22)', 24*(D*C(21) + D*C(22)), 'vs D', D)
beta = log2(3); print('K*Delta', K*(S - K*beta))
# identity (2): sum_j mu_j (r_{j+h} + r_{j+S-h}) = 0, in exact form via the product identity
# use l_j = log2(R_{j+1}/R_j) in floating point with high care: check magnitude relative
import math
l = [math.log2(Rx(j+1)/Rx(j)) for j in range(K)]
mu = [math.log2(1 + 1/(3*xr[j])) for j in range(K)]
rr = [l[j] - l[j-1] for j in range(K)]
print('max |l_{j+S}-l_j-(mu_{j+1}-mu_j)|', max(abs(l[(j+S) % K] - l[j] - (mu[(j+1) % K] - mu[j])) for j in range(K)))
worst = max(abs(sum(mu[j]*(rr[(j+hh) % K] + rr[(j+S-hh) % K]) for j in range(K))) for hh in range(-K, K))
print('max_h |sum mu (r_{j+h}+r_{j+S-h})|', worst, ' scale sum mu*|r|', sum(mu[j]*abs(rr[j]) for j in range(K)))
print('F_20..F_23', [Fx(j) for j in range(20, 24)])
