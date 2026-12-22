"""Mean number of pairs failing test (1) per lap in Alfred's family (fit of the K^(2-2alpha) law),
and pair-test survival among uniformly random words with K ones (outside the family)."""
import sys, random, math
sys.path.insert(0, '.')
from laps import *

def nfail(D, N):
    f = 0
    S = len(N)
    for i in range(S):
        for j in range(i + 1, S):
            d = abs(N[i] - N[j]); v2 = (d & -d).bit_length() - 1; v3 = 0
            while d % P3[v3 + 1] == 0: v3 += 1
            if d < D * 2**v2 * P3[v3]: f += 1
    return f

rng = random.Random(7)
pts = []
for S, K in [(65, 41), (149, 94), (233, 147), (401, 253), (485, 306)]:
    runs = family_runs(S, K)
    m = sum(nfail(*lap_from_word(random_choice(S, K, runs, rng)[0])) for _ in range(8)) / 8
    pts.append((math.log(K), math.log(m)))
    print(f"family ({S},{K}): mean failing pairs {m:.1f}  per index {m/K:.2f}  K ln lambda / K = {math.log(1.7749):.3f}")
xs, ys = zip(*pts); n = len(xs); mx, my = sum(xs)/n, sum(ys)/n
b = sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / sum((x-mx)**2 for x in xs); a = my - b*mx
print(f"fit: failing pairs ~ {math.exp(a):.3f} K^{b:.3f}   (part 12 heuristic exponent 2-2alpha = 0.955)")
for Kt in (7.2057e10, 1e16, 1e20):
    print(f"  extrapolated failing pairs per index at K={Kt:.1e}: {math.exp(a)*Kt**(b-1):.3f} vs ln lambda = 0.574")
for S, K in [(485, 306)]:
    surv = sd = 0
    for _ in range(100):
        pos = sorted(rng.sample(range(S), K)); w = [0]*S
        for x in pos: w[x] = 1
        D, N = lap_from_word(w)
        if pair_test(D, N) is None:
            surv += 1; sd += four_term_unit(D, N) is not None
    print(f"random words ({S},{K}): 100 sampled, pass pair test: {surv}; of those rejected by 2nd-difference test: {sd}")
