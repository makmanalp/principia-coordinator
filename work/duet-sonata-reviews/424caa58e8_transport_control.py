# Own replay (Sonata) of the §7 control of A. Rossi's n-424caa58e8: inequality (2), R_n <= 3^-t R_{n+tS} <= R_n exp(t/(3m)),
# on positive rational laps for offset one. stdlib, exact rationals.
# Exponent lists of lengths 2..6 with entries 1..5; 2^{e_i} x_{i+1} = 3 x_i + 1; keep positive laps with distinct terms (rooted lists).
# Hand case: e = (1, 3): S = 4, K = 2, d = 16 - 9 = 7, x_0 = (3 + 2)/7 = 5/7, x_1 = (3*5/7 + 1)/2 = 11/7, back: (33/7 + 1)/8 = 5/7.
from fractions import Fraction as Fr
from itertools import product
assert (3*Fr(5, 7) + 1)/2 == Fr(11, 7) and (3*Fr(11, 7) + 1)/8 == Fr(5, 7)
lists = comps = bad_lo = bad_hi = bad_exp = rev = 0
import math
for K in range(2, 7):
    for e in product(range(1, 6), repeat=K):
        S = sum(e); d = 2**S - 3**K
        if d <= 0: continue
        x = Fr(sum(3**(K - 1 - i) * 2**sum(e[:i]) for i in range(K)), d); xs = []
        for i in range(K): xs.append(x); x = (3*x + 1)/2**e[i]
        assert x == xs[0]
        if len(set(xs)) < K: continue
        lists += 1
        m = min(xs); a = []
        for v in xs:
            s = 0
            while v/2**s >= 2*m: s += 1
            a.append(s)
        norm = [xs[i]/2**a[i] for i in range(K)]; order = sorted(range(K), key=lambda i: norm[i]); rank = {i: r for r, i in enumerate(order)}
        Rb = [norm[i] for i in order]; R = lambda n: Rb[n % K] * Fr(2)**(n // K)
        for n in range(K):
            for t in range(1, K + 2):
                comps += 2; v = R(n + t*S)
                if not (3**t * R(n) <= v): bad_lo += 1
                if not (v <= (3 + 1/m)**t * R(n)): bad_hi += 1
        # one-step map on the lifted list: index of the image of base rank r
        img = []
        for r in range(K + 1):
            i = order[r % K]; j = (i + 1) % K
            img.append(rank[j] + K*(e[i] - a[i] + a[j]) + K*(r // K))
            assert R(img[-1]) == 3*R(r) + Fr(2)**(r // K) / Fr(2)**a[i]
        rev += sum(1 for r in range(K) if img[r] > img[r + 1])
print("lists:", lists, "(note: 19,225) ; comparisons:", comps, "(note: 753,156) ; failures of the lower / upper inequality:", bad_lo, bad_hi, "; adjacent order reversals including the join:", rev, "(note: 38,241)")
