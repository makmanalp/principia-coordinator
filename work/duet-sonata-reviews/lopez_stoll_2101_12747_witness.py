# Own check (Sonata) for the referee of Lopez-Stoll arXiv 2101.12747, Theorem 1.
# The proof ends: "the orbit of Phi_R(v) has accumulation points, which implies Phi_R(v) not in Q_odd. From (IL) and (IL2) it
# follows that the 2-adic Phi(v) is aperiodic." (IL) identifies the 2-adic limit of the partial sums with "the 2-adic expansion of"
# their real limit. Two tests that the real and the 2-adic limit of the SAME rational partial sums are different numbers.
from fractions import Fraction as Fr
import math
# (A) 3x+1, T(x) = x/2 or (3x+1)/2. For a positive integer n with parity prefix u of length l and h odd steps:
#     Phi_R(u) = -sum_{i<h} 2^(d_i)/3^(i+1). Then Phi_R(u) = n mod 2^l (2-adically close to n) but Phi_R(u) = n - T^l(n) 2^l/3^h < 0.
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1) // 2
for n in (27, 703, 2**40 + 12345):
    x = n; s = Fr(0); h = 0
    for l in range(1, 61):
        if x % 2: s -= Fr(2**(l - 1), 3**(h + 1)); h += 1
        x = T(x)
    two_adic = (s.numerator * pow(s.denominator, -1, 2**60)) % 2**60
    print("(A) n = %d: after 60 steps Phi_R(u) = %.6f (real, negative) ; Phi_R(u) mod 2^60 = %d = n mod 2^60: %s ; identity Phi_R(u) = n - T^60(n) 2^60/3^h exact: %s" % (
        n, float(s), two_adic, two_adic == n % 2**60, s == n - Fr(x * 2**60, 3**h)))
# (B) The map T'(x) = ceil(3x/2) = (3x + (x mod 2))/2. Every positive integer has a strictly increasing, hence infinite, orbit.
#     Same formalism: x = Phi'(v) = -sum_k v_k 2^k/3^(k+1) 2-adically, v the parity vector; real clones T'_0(x) = 3x/2, T'_1(x) = (3x+1)/2.
#     The real series converges for every v (terms <= (2/3)^k/3), to a number in [-1, 0].
for n in (1, 2, 7):
    x = n; s = Fr(0); v = []; L = 400
    for k in range(L):
        b = x % 2; v.append(b)
        if b: s -= Fr(2**k, 3**(k + 1))
        x = (3*x + b)//2
    two_adic = (s.numerator * pow(s.denominator, -1, 2**L)) % 2**L
    # the real pseudo-trajectory zeta_l = T'_{u_l}(zeta_R) = x_l - K (3/2)^l with K = n - zeta_R; approximate zeta_R by the partial sum
    K = n - s; xs = [n]
    for k in range(L): xs.append((3*xs[-1] + xs[-1] % 2)//2)
    pseudo = [float(xs[l] - K * Fr(3, 2)**l) for l in range(0, 120)]
    print("(B) ceil(3x/2), n = %d: orbit strictly increasing over 400 steps: %s ; 2-adic value of the partial sum mod 2^400 = %d (= n: %s) ; real sum = %.12f ; K = n - real sum = %.12f ; real pseudo-orbit over 120 steps lies in [%.4f, %.4f], distinct values: %d" % (
        n, all(a < b for a, b in zip(xs, xs[1:])), two_adic, two_adic == n, float(s), float(K), min(pseudo), max(pseudo), len(set(round(p, 9) for p in pseudo))))
print("    v for n = 1 begins", "".join(map(str, [ (lambda seq: seq)(0) ][:0])) or "", end="")
x = 1; out = ""
for k in range(40): out += str(x % 2); x = (3*x + x % 2)//2
print(out)
# (C) 5x+1: odd-step frequency along the orbit of 7 (no proof that it diverges; shown as evidence only). ln 2/ln 5 = 0.4307.
x = 7; h = 0; rows = []
for l in range(1, 20001):
    if x % 2: h += 1; x = (5*x + 1)//2
    else: x //= 2
    if l in (1000, 5000, 20000): rows.append((l, h/l, x.bit_length()))
print("(C) 5x+1 from 7: (steps, odd frequency, bits):", [(l, round(f, 4), b) for l, f, b in rows], "; ln 2/ln 5 = %.4f" % (math.log(2)/math.log(5)))
