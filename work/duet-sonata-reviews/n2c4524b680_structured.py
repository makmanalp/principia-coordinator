# Stress test (Sonata) of the profile estimate of supplement F on structured INTEGER starts, where later copies are abundant.
# For a parity word w = P1^a1 P2^a2 P3^a3 (short periods P_i), let x0 be the least positive integer whose first |w| shortcut
# decisions spell w. Mark later copies of blocks of length ell; L = marked positions. Profile estimate, finite form:
#     L <= log2 x0 + (sum of the positive increments of log2 x_t over unmarked positions t) + o(n).
# Excess = L - log2 x0 - that sum. The theorem says excess = o(n) when the path stays exponentially large.
import itertools, math, random, sys
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def least_start(w):
    x0 = 0
    for t, ch in enumerate(w):
        x = x0
        for _ in range(t): x = T(x)
        if (x & 1) != (ch == "O"): x0 += 1 << t
    return x0 if x0 > 0 else (1 << len(w))
def excess(w, ell):
    x0 = least_start(w); xs = [x0]
    for ch in w: xs.append(T(xs[-1]))
    seen = {}; marked = [False]*len(w)
    for p in range(len(w) - ell + 1):
        blk = w[p:p + ell]
        if blk in seen:
            for s in range(p, p + ell): marked[s] = True
        else: seen[blk] = p
    L = sum(marked)
    rise = sum(max(0.0, math.log2(xs[t + 1]) - math.log2(xs[t])) for t in range(len(w)) if not marked[t])
    n = math.log2(x0); low = min(math.log2(v) for v in xs)
    return L - n - rise, n, L, low/n
periods = ["O", "E", "OE", "OOE", "OEE", "OOOE", "OOEOE", "OEOEE", "OOEE"]
rng = random.Random(2); rows = []
for trial in range(6000):
    k = rng.choice((2, 3, 4)); w = ""
    for _ in range(k): w += rng.choice(periods) * rng.randrange(8, 60)
    if len(w) > 220: continue
    if least_start(w) < 2**20: continue
    e, n, L, lowfrac = excess(w, 16)
    rows.append((e/n, e, n, L, lowfrac, len(w)))
big = [r for r in rows if r[4] >= 0.25]                 # the path stays above x0^(1/4)
print("%d words (2 to 4 periodic pieces), block length 16 ; with the path staying above x0^(1/4): %d" % (len(rows), len(big)))
for name, rs in (("all", rows), ("staying high", big)):
    worst = max(rs); rs_s = sorted(r[0] for r in rs)
    print("%-12s: largest excess/n = %.3f (excess %.1f at n = %.0f, L = %d, |w| = %d) ; median %.3f ; share with excess > 0.1 n: %.4f" % (name, worst[0], worst[1], worst[2], worst[3], worst[5], rs_s[len(rs_s)//2], sum(1 for v in rs_s if v > .1)/len(rs_s)))
for nmin in (60, 100, 140, 180):
    rs = [r for r in big if r[2] >= nmin]
    if rs: print("   staying high, n >= %d: %d words, largest excess/n = %.3f, largest excess = %.1f" % (nmin, len(rs), max(rs)[0], max(r[1] for r in rs)))
