# Own checks (Sonata) for A. Rossi's n-b49ecccd35 ("From gap changes back to actual shortcut parity"). stdlib, exact.
import math
from fractions import Fraction as Fr
from itertools import product
# ---- 1. the entropy comparisons of §§4-5, by integer powers: 2^{v(H2(u/v) + (u/v) log2(b-1))} = v^v (b-1)^u / (u^u (v-u)^(v-u))
def lhs(u, v, b=2): return Fr(v**v * (b - 1)**u, u**u * (v - u)**(v - u))        # equals 2^{v * (entropy bound)}
H2 = lambda p: -p*math.log2(p) - (1 - p)*math.log2(1 - p)
print("3 H2(.0245) = %.6f < .499 :" % (3*H2(.0245)), lhs(49, 2000)**3000 < 2**(499*2000))            # (2^{2000 H})^3000 < 2^{.499*2000*1000}... exact form
print("3 H2(.0205) + .06 = %.6f < .499 :" % (3*H2(.0205) + .06), lhs(41, 2000)**3000 < 2**(439*2000))
print("H2(.096) + .096 log2 11 = %.6f < .499 log2 3 = %.6f :" % (H2(.096) + .096*math.log2(11), .499*math.log2(3)), lhs(12, 125, 12)**1000 < 3**(499*125))
print("561^1000 50^110 < 500^1000 3^499 :", 561**1000 * 50**110 < 500**1000 * 3**499)
vals = sorted({a - 2*b + c for a, b, c in product((1, 2, 4), repeat=3)})
cost = {}
for a, b, c in product((1, 2, 4), repeat=3):
    w = a - 2*b + c; cost[w] = min(cost.get(w, 9), (a != b) + (b != c))
print("values of W:", vals, "; least number of unequal neighbours by value:", dict(sorted(cost.items())), "-> polynomial 1 + %d z + %d z^2" % (sum(1 for v in cost.values() if v == 1), sum(1 for v in cost.values() if v == 2)))
# ---- 2. the rational controls: necklaces of lengths 2..7 with entries 1..4 and 2^S > 3^K, plus the eight mechanical examples
def cases():
    for K in range(2, 8):
        for e in product(range(1, 5), repeat=K):
            if 2**sum(e) <= 3**K: continue
            rots = [e[i:] + e[:i] for i in range(K)]
            if min(rots) != e or rots.count(e) > 1: continue
            yield e
    beta = math.log2(3)
    for K in (5, 41, 94, 347):
        S = math.ceil(K*beta); e = [(i + 1)*S//K - i*S//K for i in range(K)]
        yield tuple(e)
        f = list(e); i = f.index(2); f[i] -= 1; f[(i + 1) % K] += 1
        yield tuple(f)
def cycle(e):
    K, S = len(e), sum(e); d = 2**S - 3**K
    x = sum(3**(K - 1 - i) * 2**sum(e[:i]) for i in range(K)); xs = []
    for i in range(K):
        xs.append(x); assert (3*x + d) % 2**e[i] == 0; x = (3*x + d) >> e[i]
    assert x == xs[0]
    g = math.gcd(d, *xs); return [v//g for v in xs], d//g
tot = three = good = windows = rec_fail = det_fail = succ_fail = 0
for e in cases():
    tot += 1
    K, S = len(e), sum(e); xs, d = cycle(e); m = min(xs)
    if len(set(xs)) < K or max(xs) >= 8*m or not (K < S < 2*K): continue
    three += 1
    F = {x: 4 if x < 2*m else 2 if x < 4*m else 1 for x in xs}
    order = sorted(xs, key=lambda x: F[x]*x); Yb = [F[x]*x for x in order]; Fb = [F[x] for x in order]
    Y = lambda j: Yb[j % K] << (j // K); Fj = lambda j: Fb[j % K] << (j // K)        # doubling every K ranks
    if any(Y(j + S) != 3*Y(j) + d*Fj(j) for j in range(K)): continue
    good += 1
    nxt = {xs[i]: (xs[(i + 1) % K], e[i]) for i in range(K)}
    V = lambda j: Y(j + 2) - 2*Y(j + 1) + Y(j); W = lambda j: Fb[j + 2] - 2*Fb[j + 1] + Fb[j]
    for n in range(1, min(10, K - 1) + 1):
        recs = {}
        for j0 in range(K):
            j, ok, clock, word = j0, True, [], []
            for t in range(n):
                if j >= K - 2: ok = False; break
                b = (j + S)//K; tj = (j + S) % K
                if tj >= K - 2: ok = False; break
                # actual successors of the three ranks
                for r in range(3):
                    if nxt[order[j + r]][0] != order[tj + r]: succ_fail += 1
                if (V(tj) << b) != 3*V(j) + d*W(j): rec_fail += 1
                clock.append(b); word.append(W(j)); j = tj
            if not ok: continue
            windows += 1
            key = (tuple(clock), tuple(word)); val = V(j) % 3**n
            if recs.setdefault(key, val) != val: det_fail += 1
print("words:", tot, "(3232 + 8 =", 3232 + 8, "); three levels with K < S < 2K:", three, "; with the exact ordered identity:", good,
      "; windows:", windows, "; successor failures:", succ_fail, "; recurrence failures:", rec_fail, "; equal records with different final V mod 3^n:", det_fail)
