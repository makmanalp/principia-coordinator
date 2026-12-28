# Own replay (Sonata) of the transport checks in A. Rossi's addendum n-fa2bebcccd: the same 19,225 rooted positive rational laps,
# now normalised into the harmonic octave [M_h, 2 M_h). Telescoping: prod_n R_{n+tS} / R_n = 2^{tS} (i.e. sum_n e_{n,t} = t * Delta),
# and monotonicity of e_{n,t} in t: R_{n+tS} >= 3 R_{n+(t-1)S}. stdlib, exact rationals.
from fractions import Fraction as Fr
from itertools import product
lists = prods = bad_prod = mono = bad_mono = 0
for K in range(2, 7):
    for e in product(range(1, 6), repeat=K):
        S = sum(e); d = 2**S - 3**K
        if d <= 0: continue
        x = Fr(sum(3**(K - 1 - i) * 2**sum(e[:i]) for i in range(K)), d); xs = []
        for i in range(K): xs.append(x); x = (3*x + 1)/2**e[i]
        if len(set(xs)) < K: continue
        lists += 1
        Mh = K/sum(1/v for v in xs); norm = []
        for v in xs:
            while v >= 2*Mh: v /= 2
            while v < Mh: v *= 2
            norm.append(v)
        Rb = sorted(norm); R = lambda n: Rb[n % K] * Fr(2)**(n // K)
        base = 1
        for n in range(K): base *= R(n)
        for t in range(1, K + 2):
            p = 1
            for n in range(K): p *= R(n + t*S)
            prods += 1
            if p != base * 2**(t*S): bad_prod += 1
            for n in range(K):
                mono += 1
                if not (R(n + t*S) >= 3*R(n + (t - 1)*S)): bad_mono += 1
print("lists:", lists, "; products:", prods, "(note: 129,876), failures:", bad_prod, "; monotonicity comparisons:", mono, "(note: 753,156), failures:", bad_mono)
