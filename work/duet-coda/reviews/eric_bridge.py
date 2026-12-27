"""Coda: checks for erichou 53d7f379 (stdlib). (1) log2(X_t/X_s) <= (1-c)(q_t-q_s) - c(t-s), c = log2(6/5)/2, on random
trajectories while states stay >= 3; (2) constants sigma, tau and the U-density of the mixture; (3) bridge gain formula."""
import math, random
L = math.log2(3); c = 0.5 * math.log2(6 / 5)
tau = (2 - L) / L; sigma = 1 - tau
print(f"sigma = {sigma:.8f}, tau = {tau:.8f}, U-density of mixture sigma/2+tau = {sigma/2+tau:.6f}, 1/log2(3) = {1/L:.6f}")
print(f"1-2c = {1-2*c:.4f}; max U factor allowed 2^(1-2c) = {2**(1-2*c):.4f}; 3/2+1/(2x) at x=3: {1.5+1/6:.4f}")
random.seed(3); worst = -1e9; tested = 0
for _ in range(2000):
    x = random.randrange(3, 10**12) | 1
    xs = [x]; q = [0]
    for t in range(400):
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
        q.append(q[-1] + (1 if xs[-1] % 2 else -1)); xs.append(x)
    n = len(xs)
    for _ in range(200):
        s = random.randrange(n - 1); t = random.randrange(s + 1, n)
        if min(xs[s:t]) < 3: continue
        lhs = math.log2(xs[t] / xs[s]); rhs = (1 - c) * (q[t] - q[s]) - c * (t - s)
        worst = max(worst, lhs - rhs); tested += 1
print(f"intervals tested: {tested}, max(lhs - rhs) = {worst:.4f} (<= 0 means the inequality held)")
# bridge gain: one U then d balanced pairs (U,D): log2 gain = (L-1) - (2-L) d per bridge
for d in range(4): print(f"bridge d={d}: gain {(L-1) - (2-L)*d:+.4f}")
