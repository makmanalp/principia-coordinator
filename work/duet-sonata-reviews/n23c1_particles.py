# Particle estimate (Sonata) of H_n(v) = sum over legal inverse words of length n at v of G_n, n <= 40.
# Sampling: from an odd z prime to 3 the legal gaps are g = g0, g0+2, ... (g0 = 2 if z = 1 mod 3, 1 if z = 2 mod 3), with
# sum of r_g = 1 resp. 2. Draw g with probability r_g / (1 or 2), carry weight 1 resp. 2; a child divisible by 3 gets weight 0
# at the next step (no legal gap). H_n(v) = E[product of weights]. Resampling after each step keeps the estimate unbiased.
import random, sys, math
def run(v, N, npart, seed):
    rng = random.Random(seed); P = [v]*npart; est = 1.0; out = []
    for n in range(1, N + 1):
        ws = [(1.0 if z % 3 == 1 else (2.0 if z % 3 == 2 else 0.0)) for z in P]
        mean = sum(ws)/npart; est *= mean; out.append(est)
        if mean == 0: out += [0.0]*(N - n); break
        alive = rng.choices(P, weights=ws, k=npart)
        newP = []
        for z in alive:
            g = 2 if z % 3 == 1 else 1
            while rng.random() < 0.25: g += 2            # P(g = g0 + 2j) = (3/4)(1/4)^j, i.e. proportional to 2^-g
            newP.append(((z << g) - 1)//3)
        P = newP
    return out
N = 40; npart = int(sys.argv[1]); runs = int(sys.argv[2])
for v in (1, 5, 7):
    res = [run(v, N, npart, 100*v + r) for r in range(runs)]
    line = []
    for n in (4, 8, 13, 16, 20, 24, 28, 32, 36, 40):
        xs = [r[n - 1] for r in res]; m = sum(xs)/runs; se = (sum((x - m)**2 for x in xs)/(runs*(runs - 1)))**0.5
        line.append("n=%d: %.3f±%.3f" % (n, m, se))
    print("v = %d: " % v + "  ".join(line), flush=True)
