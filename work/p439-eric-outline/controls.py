"""Negative controls: (1) Moebius containment certificate accepts my digits and rejects a mutated digit;
(2) weights t=4/1024 break I_2/I_1 > 1/2; (3) 3x+5 cycle needs the S/K >= 8/5 branch of Corollary A'."""
import decimal as dm
from decimal import Decimal as D

def atanh_inv(k, N):
    t = (1 << N) // k; k2 = k * k; s = 0; j = 0
    while t:
        s += t // (2 * j + 1); t //= k2; j += 1
    return s, s + 3 * j + 4
N = 160000
a3lo, a3hi = atanh_inv(3, N); a5lo, a5hi = atanh_inv(5, N)
lo2, hi2 = 2 * a3lo, 2 * a3hi; lo3, hi3 = lo2 + 2 * a5lo, hi2 + 2 * a5hi
digits = list(map(int, open("<repo>/work/p439-eric-outline/cf_mine.txt").read().split()))
def certify(ds):
    """alpha strictly between p_T/q_T and (p_T+p_{T-1})/(q_T+q_{T-1}), alpha in (lo3/hi2, hi3/lo2)."""
    p0, q0, p1, q1 = 1, 0, ds[0], 1   # (p_{-1},q_{-1}), (p_0,q_0)
    for a in ds[1:]:
        p0, q0, p1, q1 = p1, q1, a * p1 + p0, a * q1 + q0
    x1 = (p1, q1); x2 = (p1 + p0, q1 + q0)
    lo, hi = min(x1, x2, key=lambda r: r[0] / r[1] if False else 0), None
    # compare rationals exactly: alpha_lo = lo3/hi2, alpha_hi = hi3/lo2
    def lt(a, b): return a[0] * b[1] < b[0] * a[1]
    A_lo, A_hi = (lo3, hi2), (hi3, lo2)
    L, R = (x1, x2) if lt(x1, x2) else (x2, x1)
    return lt(L, A_lo) and lt(A_hi, R), q1.bit_length()
T = 38474 + 1   # covers every convergent with q <= (5/2) 2^65536 and the following digit
ok, bits = certify(digits[:T])
print(f"certificate for first {T} digits (q_T ~ 2^{bits}): {'ACCEPT' if ok else 'REJECT'}")
mut = digits[:T]; i = mut.index(59599); mut[i] = 59598
ok2, _ = certify(mut)
print(f"mutated a[{i}] 59599 -> 59598: {'ACCEPT' if ok2 else 'REJECT'}")
mut = digits[:T]; mut[-1] += 1
print(f"mutated last digit +1: {'ACCEPT' if certify(mut)[0] else 'REJECT'}")

# (2) weights t = 4/1024 (not admissible here; valuation table would give other Q) -- I2/I1
dm.getcontext().prec = 50
def enc(P, t):
    w1, w2, w3 = D(1)/2 - t, D(1)/2, D(1)/2 + t
    f = lambda z: w1 * abs(z - 49).ln() + w2 * abs(z - 25).ln() + w3 * z.ln() - (1225 - z).ln()
    def peak(a, b, n=20000):
        best = max(f(a + (b - a) * i / n) for i in range(1, n))
        return best
    return peak(D(0), D(25)), peak(D(25), D(49))
for t in (D(5)/1024, D(4)/1024):
    m1, m2 = enc(0, t)
    print(f"t={t:.6f}: max f on (0,25) ~ {m1:.6f}, on (25,49) ~ {m2:.6f}; log(I2/I1) at P=16384 ~ {16384*(m2-m1):+.1f} + O(1)  ->  {'I2/I1>1/2 holds' if m2 > m1 else 'I2/I1 -> 0, epsilon<0 step FAILS'}")

# (3) 3x+5 cycle with minimum 19: odd states 19,31,49, K=3, S=5
import math
K, S = 3, 5
print(f"3x+5 cycle min 19: S/K = {S/K:.4f} >= 8/5: {S/K >= 1.6}; Lambda = {S*math.log(2)-K*math.log(3):.4f} > K/100: {S*math.log(2)-K*math.log(3) > K/100}")
