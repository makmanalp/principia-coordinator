# Own checks (Sonata) of the two elementary reductions at the start of section 2 of @uimspeedrun's n-2395440e3c ("FI").
# Block of l bits W_0..W_{l-1}, J_i = number of ones among the first i bits, C = - sum_i W_i 2^i 3^(-J_{i+1}) mod 2^M (3^-1 is the inverse mod 2^M).
# (a) Swapping a mixed pair at an even offset i (bits 10 <-> 01) changes xi 3^-k C / 2^M by r_i / Q_i mod 1, where a = v_2(xi), U = xi/2^a,
#     m = M - a, Q_i = 2^(m-i), B_i = k + J_i + 1, r_i = U 3^(-B_i) mod Q_i.
# (b) For any test f of modulus at most one depending only on the totals of the disjoint pairs (and the last unpaired bit),
#     |E f e(xi 3^-k C / 2^M)| <= E prod over mixed pairs |cos(pi r_i / Q_i)| under iid Bernoulli(gamma) bits.
# Hand case for (a): l = 2, M = 4, k = 0, xi = 1: word 10: C = -(1 * 3^-1) = -11 = 5 mod 16; word 01: C = -(2 * 3^-1) = -22 = 10 mod 16;
#     difference 5/16; r_0 = 3^-1 mod 16 = 11, i.e. -5: the two phases differ by 5/16 = -r_0/Q_0 mod 1 up to sign. Both conventions give |cos(pi 5/16)|.
import cmath, math, random
from itertools import product
gamma = 1/math.log2(3)
def C(w, M):
    mod = 2**M; inv3 = pow(3, -1, mod); tot = 0; J = 0
    for i, b in enumerate(w):
        if b: J += 1; tot += 2**i * pow(inv3, J, mod)
    return (-tot) % mod
assert C((1, 0), 4) == 5 and C((0, 1), 4) == 10
random.seed(3); swaps = worst_a = 0; cases_b = 0; worst_b = -1.0
for l in range(2, 9):
    for M in (l, l + 2, l + 5):
        mod = 2**M
        for k in (0, 1, 4):
            for xi in (1, 2, 3, 6, 12, 5, 7):
                if xi >= 2**(l - 1): continue
                a = (xi & -xi).bit_length() - 1; U = xi >> a; m = M - a
                phase = {}; cosprod = {}; prob = {}
                for w in product((0, 1), repeat=l):
                    phase[w] = (xi * pow(3, -k, mod) * C(w, M) % mod) / mod
                    prob[w] = gamma**sum(w) * (1 - gamma)**(l - sum(w))
                    cp = 1.0; J = 0
                    for i in range(0, l - 1, 2):
                        if w[i] != w[i + 1] and i + 2 <= l - a:          # orientation factors are used up to bit l - a
                            Q = 2**(m - i); r = U * pow(3, -(k + J + 1), Q) % Q
                            cp *= abs(math.cos(math.pi * r / Q))
                            # (a): swap the pair and compare phases
                            w2 = list(w); w2[i], w2[i + 1] = w2[i + 1], w2[i]; w2 = tuple(w2)
                            diff = (phase[w] - phase.get(w2, (xi * pow(3, -k, mod) * C(w2, M) % mod) / mod)) % 1
                            target = (r / Q) % 1
                            err = min(abs(diff - target), abs(diff - (1 - target)), abs(diff - target - 1), abs(diff - target + 1))
                            worst_a = max(worst_a, err); swaps += 1
                        J += w[i] + w[i + 1]
                    cosprod[w] = cp
                rhs = sum(prob[w] * cosprod[w] for w in prob)
                for trial in range(6):
                    # f depends on the pair totals and the unpaired last bit: random unimodular values
                    table = {}
                    def f(w):
                        key = tuple(w[i] + w[i + 1] for i in range(0, l - 1, 2)) + ((w[-1],) if l % 2 else ())
                        if key not in table: table[key] = cmath.exp(2j * math.pi * random.random()) if trial else 1.0
                        return table[key]
                    lhs = abs(sum(prob[w] * f(w) * cmath.exp(2j * math.pi * phase[w]) for w in prob))
                    worst_b = max(worst_b, lhs - rhs); cases_b += 1
print("(a) mixed-pair swaps checked:", swaps, "; largest deviation of the phase change from +-r_i/Q_i:", worst_a)
print("(b) cases:", cases_b, "; largest value of |E f e(.)| - E prod |cos|:", worst_b, "(should be <= 0 up to rounding)")
