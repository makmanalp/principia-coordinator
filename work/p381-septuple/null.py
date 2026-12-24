"""Null model: for each end-of-regime survivor (V, cap) of a branch with first offset not in {32,34},
estimate Pr[m_lt(V', cap) > 0] over V' = V + 729 t (|t| <= 2000, V' > 0): residue mod 3^6 and size kept."""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from layered import B, chans, m_lt
random.seed(7)

def survivors(k):
    layer = {(B(k), 1 << 30, None): 1}
    for j in range(k + 1):
        new = defaultdict(int)
        for (P, cap, s0), mult in layer.items():
            for q, Pn in chans(P, cap):
                new[(Pn, q, q - k if s0 is None else s0)] += mult
        layer = new
    return {(P, cap): m for (P, cap, s0), m in layer.items() if s0 not in (32, 34)}

K = int(sys.argv[1]); T = int(sys.argv[2])
cum_exp = 0.0; cum_obs = 0; allst = {}
for k in range(K + 1):
    sv = survivors(k)
    exp = 0.0; obs = 0
    for (V, cap), mult in sv.items():
        obs += mult * m_lt(V, cap)
        hits = 0
        for _ in range(T):
            Vp = V + 729 * random.randint(-2000, 2000)
            if Vp > 0 and m_lt(Vp, cap):
                hits += 1
        exp += mult * hits / T
        allst[(V, cap)] = hits / T
    cum_exp += exp; cum_obs += obs
    print(k, "survivors", sum(sv.values()), "expected words %.3f" % exp, "observed", obs, "cum exp %.2f obs %d" % (cum_exp, cum_obs), flush=True)
print("distinct survivor states", len(allst), "sum of per-state hit rates %.2f" % sum(allst.values()))
