# Own exact replay (Sonata) of supplement H pp. 2-3 (note n-5d58d33fd4): runs H_h = O^h E; a start m whose itinerary is a mix of H_2
# and H_(k+2), with D = 3^k - 2^k dividing 5(m+5). P = 3^k, Q = 2^k. At run boundaries x_i (i >= 1): q_i = (x_i+5)/36,
# r_i = 5 q_i/D, Y_i = 32 q_i - P r_i - 5. Claims: all integral; the helper goes from Y_i to Y_(i+1) by OOE on an H_2 and by
# E O^(k+2) on an H_(k+2); the smaller start is y = m - floor(5 P (m+5)/(32 D)), equal to Y_1 after a first H_2, and reaching Y_1
# by k odd steps after a first H_(k+2); 0 < y < m.
import random, math
from fractions import Fraction as Fr
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def build(word, D, rng, extra):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    N = len(word); Dp = D // math.gcd(D, 5)            # D | 5(m+5)  <=>  D/gcd(D,5) | m+5
    k = ((-5 - x0) * pow(1 << N, -1, Dp)) % Dp if Dp > 1 else 0
    return x0 + (k << N) + rng.getrandbits(extra) * (Dp << N)
rng = random.Random(17)
for k in range(1, 7):
    P, Q = 3**k, 2**k; D = P - Q; n = fail = tracked = 0; ratios = []; first = {2: 0, k + 2: 0}
    for trial in range(1500):
        runs = [rng.choice((2, k + 2)) for _ in range(rng.randrange(4, 10))]
        word = "".join("O"*h + "E" for h in runs) + "OO"
        m = build(word, D, rng, rng.choice((0, 3, 30)))
        if m < 3 or (5*(m + 5)) % D: continue
        n += 1; ok = True; first[runs[0]] += 1
        y = m - (5*P*(m + 5)) // (32*D)
        ok = ok and 0 < y < m
        xs = [m]
        for h in runs:
            x = xs[-1]
            for _ in range(h + 1): x = T(x)
            xs.append(x)
        Ys = []
        for x in xs[1:]:
            q = Fr(x + 5, 36); r = 5*q/D; Y = 32*q - P*r - 5
            ok = ok and q.denominator == 1 and r.denominator == 1 and Y > 0
            Ys.append(Y)
        # entrance
        if runs[0] == 2: ok = ok and y == Ys[0]
        else:
            z = y
            for _ in range(k):
                ok = ok and z % 2 == 1; z = T(z)
            ok = ok and z == Ys[0]
        # helper transitions
        for i, h in enumerate(runs[1:]):
            z = int(Ys[i]); w = "OOE" if h == 2 else "E" + "O"*(k + 2)
            for ch in w:
                ok = ok and ((z % 2 == 1) == (ch == "O")); z = T(z)
            ok = ok and z == Ys[i + 1]; tracked += 1
        fail += not ok; ratios.append(y/m)
    print("k = %d (P = %d, Q = %d, D = %d; lengths 2 and %d): %d members (first run 2: %d, first run %d: %d), failures %d ; helper transitions checked %d ; y/m between %.4f and %.4f" % (
        k, P, Q, D, k + 2, n, first[2], k + 2, first[k + 2], fail, tracked, min(ratios), max(ratios)))
