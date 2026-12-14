# Own checks for anton's "Power savings for the E8 angular test" (n-dd81c04143). Stdlib, seeded.
# (a) exponent margins; (b) factorisation (28) and identity (29) on random integers;
# (c) Section 15: number of inverse pairs (r_i, r_j) per residue B = c_i/r_i + c_j/r_j mod h, against 1 + C_i C_j V;
# (d) endpoint congruence counts of Sections 21-23 (class of B modulo m*h/d0) on random integers.
import random, math
from math import gcd
from fractions import Fraction as F
N = 10**6; a = (3**N).bit_length() - 1; glo, ghi = F(a, N), F(a+1, N)
dlo, dhi = 2-ghi, 2-glo; wlo, whi = 1+glo/2, 1+ghi/2
S0 = F(4,10); nm, npl = F(55,100), F(5501,10000)
print("(a) gamma in (%.6f, %.6f)" % (glo, ghi))
print("  window: 2 r_{S0} = 1 - d S0 > %.6f (>0.8339: %s, so j >= 0.83N)" % (1-dhi*S0, 1-dhi*S0 > F(8339,10000)))
print("  omega*S0 - nu_+ > %.6f (>0.166: %s)" % (wlo*S0-npl, wlo*S0-npl > F(166,1000)))
q0 = (1-7*nm/4)/dlo; q0lo = (1-7*nm/4)/dhi
print("  q0 = (1-7nu_-/4)/d in (%.6f, %.6f) (<0.091: %s);  omega(S0-q0) - nu_+ > %.6f (>0.004: %s)" % (q0lo, q0, q0 < F(91,1000), wlo*(S0-q0)-npl, wlo*(S0-q0)-npl > F(4,1000)))
print("  Section 22 case 1: nu_+ - 1/2 - 0.05*gamma < %.6f ; case 2: nu_+ - omega*S0 < %.6f" % (npl-F(1,2)-F(5,100)*glo, npl-wlo*S0))
print("  Section 23: nu_+ - omega(S0-0.05) < %.6f (< -0.07: %s)" % (npl-wlo*(S0-F(5,100)), npl-wlo*(S0-F(5,100)) < F(-7,100)))
rS0 = (1-dhi*S0)/2
print("  J exponents: base Y from %.4f to %.4f ; base R from %.4f to %.4f (paper: R^0.09..R^0.325, Y^0.05..Y^0.134)" % (nm-F(1,2), npl-rS0, (nm-F(1,2))/F(1,2), (npl-rS0)/rS0))
print("  T >= Y^(2 r_S0 - nu_+) = Y^%.4f (paper 0.28) ; band limit s=q0 <-> R = J^7: 8 r - 7 nu_- = 0 at r = %.5f" % (2*rS0-npl, float(7*nm/8)))
print("  block-variance exponents base 2^(dn): %.5f, %.5f in (1/4,3/4)" % (nm/F(102,100), npl/F(102,100)))
random.seed(31337)
# (b)
cnt = 0
for _ in range(20000):
    aa, bb = random.randint(1, 40), random.randint(1, 40); P, Q = 4**aa, 3**bb
    # build B1/D1 reduced and B2/D2 = (Q B1)/(P D1) reduced  (exact rescaling Z1 B1/D1 = Z2 B2/D2, Z1/Z2 = P/Q)
    B1 = random.randint(1, 10**9)*random.choice([1, 3, 9, 27, 3**7])*random.choice([-1, 1]); D1 = random.randint(1, 10**12)*random.choice([1, 2, 16, 4**9])
    g0 = gcd(B1, D1); B1 //= g0; D1 //= g0
    num, den = P*B1, Q*D1           # B2/D2 = Z1 B1/(Z2 D1) = P B1/(Q D1)
    g0 = gcd(num, den); B2, D2 = num//g0, den//g0
    g = gcd(D1, D2); h1, h2 = D1//g, D2//g
    B = gcd(abs(B1), abs(B2)) * (1 if B1 > 0 else -1); b1, b2 = B1//B, B2//B
    assert b1 > 0 and b2 > 0 and h1*b2 == P and b1*h2 == Q, (P, Q, B1, D1)
    A1, T1, A2, T2 = [random.randint(1, 10**8) for _ in range(4)]
    d1 = A1*D1 - B1*T1; d2 = A2*D2 - B2*T2
    assert b2*T2*d1 - b1*T1*d2 == g*(P*A1*T2 - Q*A2*T1)
    cnt += 1
print("(b) (28) h1*b2 = P, b1*h2 = Q and identity (29): %d random instances, all exact" % cnt)
# (c)
def tau(n):
    c = 0; i = 1
    while i*i <= n:
        if n % i == 0: c += 1 if i*i == n else 2
        i += 1
    return c
print("(c) inverse pairs per residue (Section 15), R = 10^6:")
Rr = 10**6
for (Jb, ci, cj, V) in ((60, 7, 11, 0.05), (60, 31, 44, 0.02), (60, 55, 59, 0.01), (90, 20, 20, 0.03), (90, 83, 71, 0.004), (40, 39, 37, 0.05)):
    h = int(V*Rr) + random.randint(0, 50); V = h/Rr
    ri = [r for r in range(-int(ci*V*Jb*2), int(ci*V*Jb*2)+1) if r and gcd(r, h) == 1]
    rj = [r for r in range(-int(cj*V*Jb*2), int(cj*V*Jb*2)+1) if r and gcd(r, h) == 1]
    ii = [(ci*pow(r, -1, h)) % h for r in ri]; jj = [(cj*pow(r, -1, h)) % h for r in rj]
    cntB = {}
    for x in ii:
        for y in jj:
            Bv = (x+y) % h; cntB[Bv] = cntB.get(Bv, 0) + 1
    small = [(c, Bv) for Bv, c in cntB.items() if gcd(Bv, h) < Jb]
    big = [(c, Bv) for Bv, c in cntB.items() if gcd(Bv, h) >= Jb]
    mx, Bm = max(small); bound = 1 + ci*cj*V
    print("  J=%d c=(%d,%d) h=%d: |r_i|<=%d |r_j|<=%d pairs=%d residues=%d ; gcd(B,h)<J: max pairs=%d, 1+c_i c_j V=%.1f, ratio %.2f ; gcd>=J: max=%s" % (Jb, ci, cj, h, int(ci*V*Jb*2), int(cj*V*Jb*2), len(ii)*len(jj), len(cntB), mx, bound, mx/bound, max(big)[0] if big else "-"))
# (d)
ok = 0
for _ in range(20000):
    bq = random.randint(1, 30); Q = 3**bq; aq = random.randint(1, 30); P = 4**aq
    h2 = 3**random.randint(0, bq); b1 = Q//h2; b2 = 4**random.randint(0, aq); h1 = P//b2
    g = random.randint(1, 10**6); Bv = random.randint(-10**6, 10**6)
    T = random.randint(1, 10**7); m = 3**random.randint(0, 6); A = m*random.randint(1, 10**5)*random.choice([-1, 1])
    if gcd(A, T) != 1: continue
    l = A*h2*g - b2*Bv*T
    assert (b2*T*Bv + l) % (m*h2) == 0
    assert gcd(b2*T, m*h2) == gcd(T, h2)
    # final-run version: m a power of two dividing A, modulus m*h1, coefficient b1
    m2 = 2**random.randint(0, 8); A2 = m2*random.randint(1, 10**5)
    if gcd(A2, T) != 1: continue
    l2 = A2*h1*g - b1*Bv*T
    assert (b1*T*Bv + l2) % (m2*h1) == 0 and gcd(b1*T, m2*h1) == gcd(T, h1)
    ok += 1
print("(d) endpoint congruences b2*T*B = -l (mod m*h2), gcd(b2*T, m*h2) = gcd(T,h2), and the mirrored final-run pair: %d random instances exact" % ok)
