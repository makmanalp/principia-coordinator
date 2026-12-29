# Own construction (Sonata) of the rational control described in post/DENOMINATOR.md of supplement F (read as data, not run):
# x0 = 2^h v/q - 1 with v, q odd, positive, coprime, about 2^(r/2), and 3^h v = q mod 2^r; h = n, r = n/2.
# Then the first h shortcut decisions are odd and the next r are even, the path stays above its start, and the two constant runs give
# later copies of total length h + r - 2 = (3/2) n, more than (beta + kappa) n = (5/4) n. For an integer start the theorem forbids this.
import math, sys
from fractions import Fraction as Fr
def step(x):                       # shortcut map on rationals with odd denominator; parity = parity of the numerator
    return x/2 if x.numerator % 2 == 0 else (3*x + 1)/2
def find(h, r):
    # reduced basis of the lattice {(v, q): 3^h v = q mod 2^r} by the Euclidean algorithm, then a small positive odd coprime pair
    M = 1 << r; a = pow(3, h, M)
    vecs = [(0, M), (1, a)]                      # (v, q) with q = a v - M k
    while vecs[-1][1] ** 2 > M:
        (v0, q0), (v1, q1) = vecs[-2], vecs[-1]
        t = q0 // q1; vecs.append((v0 - t*v1, q0 - t*q1))
    b1, b2 = vecs[-1], vecs[-2]
    best = None
    for i in range(-40, 41):
        for j in range(-40, 41):
            v = i*b1[0] + j*b2[0]; q = i*b1[1] + j*b2[1]
            if v > 0 and q > 0 and v % 2 == 1 and q % 2 == 1 and math.gcd(v, q) == 1 and (pow(3, h, M)*v - q) % M == 0:
                if best is None or max(v, q) < max(best): best = (v, q)
    return best
for n in (64, 128, 256, 512):
    h, r = n, n // 2
    v, q = find(h, r)
    x0 = Fr(2**h * v, q) - 1
    x = x0; word = ""; low = None
    for t in range(h + r):
        word += "O" if x.numerator % 2 else "E"; x = step(x)
        if low is None or x < low: low = x
    ok_word = word == "O"*h + "E"*r
    ell = n // 4; seen = {}; marked = [False]*len(word)
    for p in range(len(word) - ell + 1):
        blk = word[p:p + ell]
        if blk in seen:
            for s in range(p, p + ell): marked[s] = True
        else: seen[blk] = p
    L = sum(marked); beta = math.log2(float(x0))/n; kappa = math.log2(q)/n
    print("n = %d: v, q have %d and %d bits (r/2 = %d), coprime odd ; word = O^%d E^%d: %s ; least later value / x0 = %.3f ; log2 x0 = %.3f n, log2 q = %.3f n ; marked later copies (blocks of length n/4): L = %d = %.3f n ; (beta + kappa) n = %.1f ; L exceeds it: %s" % (
        n, v.bit_length(), q.bit_length(), r//2, h, r, ok_word, float(low/x0), beta, kappa, L, L/n, (beta + kappa)*n, L > (beta + kappa)*n))
# integer analogue: the least positive integer with word O^h E^r is 2^h v - 1 with v = 3^(-h) mod 2^r, of size about 2^(h+r)
for n in (64, 128, 256):
    h, r = n, n // 2; v = pow(3, -h, 1 << r); x0 = 2**h * v - 1
    print("integer control, O^%d E^%d: least start has %d bits against h + r = %d (so the copies of length h + r - 2 fit under beta n)" % (h, r, x0.bit_length(), h + r))
