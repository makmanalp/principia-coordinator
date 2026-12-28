# Own checks (Sonata) for @uimspeedrun's n-9e5f88eb87 ("Complete winners a fixed proportion past the binary length"). stdlib, exact.
# T(2x) = x, T(2x+1) = 3x+2. For a word W of length t with b odd letters: q_i = b_i - gamma i, gain 3^d = 3^b / 2^t, and
#   T^t y + 1 = 3^d (y + 1 + S(W)),  S(W) = sum over even letters i of 3^(-q_i) = sum of 2^i / 3^(b_i).
import math
from fractions import Fraction as Fr
gamma = 1/math.log2(3)
def T(x): return x//2 if x % 2 == 0 else 3*(x//2) + 2
def run(y, t):
    """odd counts b_0..b_t and the endpoint"""
    b = [0]; x = y
    for _ in range(t): b.append(b[-1] + (x & 1)); x = T(x)
    return b, x
def survives(b):      # q_i > 0 at every positive date: 3^(b_i) > 2^i
    return all(3**b[i] > 2**i for i in range(1, len(b)))
# (i) the affine identity, in exact rationals (interpreter check for y = 7, t = 3: 7 -> 11 -> 17 -> 26, no even letters, S = 0: 26 + 1 = (27/8)(7 + 1))
assert Fr(27, 8)*(7 + 1) == 26 + 1
bad = 0
for y in range(1, 3000):
    for t in (1, 2, 5, 9, 14):
        b, x = run(y, t); S = Fr(0); z = y
        for i in range(t):
            if z % 2 == 0: S += Fr(2**i, 3**b[i])
            z = T(z)
        bad += x + 1 != Fr(3**b[t], 2**t)*(y + 1 + S)
print("(i) T^t y + 1 = 3^d (y + 1 + S(W)): failures", bad)
# (ii) the tie in section 8
u, v = 11843133439, 11843133435
bu, xu = run(u, 34); bv, xv = run(v, 34)
print("(ii) starts %d and %d at clock 34: odd counts %d, %d ; same endpoint: %s ; both survive: %s %s" % (u, v, bu[34], bv[34], xu == xv, survives(bu), survives(bv)))
# (iii) constants
h = -gamma*math.log2(gamma) - (1 - gamma)*math.log2(1 - gamma); lam = math.log2(gamma/(1 - gamma)); rho = math.log2(3)
print("(iii) h = %.6f, lambda = %.6f ; rho (1 - h) = %.6f = log2[3 gamma (1-gamma)^(rho-1)] = %.6f ; h + lambda gamma - 1 = %.6f = -log2(1-gamma) - 1 = %.6f"
      % (h, lam, rho*(1 - h), math.log2(3*gamma*(1 - gamma)**(rho - 1)), h + lam*gamma - 1, -math.log2(1 - gamma) - 1))
print("     rho + lambda - 100 (1 - h) = %.4f < 0 ; 2 sqrt(gamma (1 - gamma)) = %.5f ; 6 log2(1/gamma) = %.4f > 7/2 ; t - K + rho a <= %.3g t ; 1/(90 Q) = %.3g > 1e-33"
      % (rho + lam - 100*(1 - h), 2*math.sqrt(gamma*(1 - gamma)), 6*math.log2(1/gamma), 1e-34 + rho*1e-34, 1/(90e30)))
# (iv) the finite census of section 8, as I read it: K = 6, 8, 10, 12; t = K, K+1, K + floor(K/3); surviving shell starts y;
#      rivals: positive y' <= 2^(K+2), clocks 1..2K+6, surviving on their own path, with T^v y' = T^t y; strictly better = larger gain.
pairs = better = 0
for K in (6, 8, 10, 12):
    ends = {}                                   # endpoint -> list of (gain as Fraction, y', v) over surviving rivals
    for yp in range(1, 2**(K + 2) + 1):
        b = [0]; x = yp
        for v in range(1, 2*K + 7):
            b.append(b[-1] + (x & 1)); x = T(x)
            if not 3**b[v] > 2**v: break        # the rival must survive on its own prefixes
            ends.setdefault(x, []).append((Fr(3**b[v], 2**v), yp, v))
    for t in sorted({K, K + 1, K + K//3}):
        for y in range(2**K, 2**(K + 1)):
            b, x = run(y, t)
            if not survives(b): continue
            pairs += 1; g = Fr(3**b[t], 2**t)
            better += sum(1 for (gg, yp, v) in ends.get(x, []) if gg > g)
print("(iv) surviving start-date pairs:", pairs, "(note: 782) ; strictly better rival pairs:", better, "(note: 1,712)")
