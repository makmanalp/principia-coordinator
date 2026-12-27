# Replay of the finite check of bound (2) in n-8acc65f39f §3 (own code, Sonata).
# Block of d <= 6 letters, clocks b_i in {1,2} with b_{d-1} = 2, a list of two distinct letters from {1,2,4} at each
# position, words = choices F_i from the lists with the internal edge inequalities 2 F_i <= 2^{b_i} F_{i+1} (i < d-1).
# Starting lift residue of a word:  Y_0 = - sum_i F_i 2^{B_i} 3^{-(i+1)}  mod 2^B,  B_i = b_0+...+b_{i-1}.
# L = number of residues, E = number of ordered quadruples with r1 + r2 = r3 + r4 mod 2^B.  J = 2d - B.
import itertools
from collections import Counter
from fractions import Fraction
pairs = [(1, 2), (1, 4), (2, 4)]
cases = nonempty = words = 0; worstL = worstE = Fraction(0); bad = 0; coll = 0
for d in range(1, 7):
    for bs in itertools.product((1, 2), repeat=d-1):
        b = bs + (2,); B = sum(b); mod = 1 << B; J = 2*d - B
        Bi = [sum(b[:i]) for i in range(d)]
        inv3 = [pow(3, -(i+1), mod) for i in range(d)]
        capL = Fraction(4, 3) * 2**d * Fraction(3, 4)**J; capE = 3 * 6**d * Fraction(19, 36)**J
        for lists in itertools.product(pairs, repeat=d):
            cases += 1
            res = []
            for w in itertools.product(*lists):
                if all(2*w[i] <= (1 << b[i]) * w[i+1] for i in range(d-1)):
                    res.append((-sum(w[i] * (1 << Bi[i]) * inv3[i] for i in range(d))) % mod)
            if not res: continue
            nonempty += 1; words += len(res)
            S = set(res); coll += len(res) - len(S)
            sums = Counter((x + y) % mod for x in S for y in S)
            L = len(S); E = sum(v*v for v in sums.values())
            worstL = max(worstL, Fraction(L) / capL); worstE = max(worstE, Fraction(E) / capE)
            if L > capL or E > capE: bad += 1
print("cases", cases, "nonempty", nonempty, "words", words, "residue collisions between words", coll)
print("violations of (2):", bad, " max L/cap = %.4f  max E/cap = %.4f" % (float(worstL), float(worstE)))
