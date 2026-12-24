"""Count states (C, s_last) surviving the integer regime n = k..0 in the (n, C) normalisation.

P(n, C) = 3^(n+1) X - 2^n C; removing q = n + s needs 2^q <= P + 3, P <= 3^q - 2^(q+1), 3 | C + 2^s,
next offset s' <= s; new state (n-1, 2(C + 2^s)/3).  Root (k, 2^33), first offset s0 not in {32, 34}.
After the removal at n = 0 the state is (-1, C) with value P(-1, C) = X - C/2 (C even there).
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import defaultdict
from search import X, M, m_lt

def P(n, C):
    return 3 ** (n + 1) * X - 2**n * C

def run(k, s0filter):
    layer = {(2**33, 10**6): 1}  # (C, cap on offset) -> multiplicity of paths
    first = True
    for n in range(k, -1, -1):
        new = defaultdict(int)
        for (C, cap), mult in layer.items():
            val = P(n, C)
            if val < 1:
                continue
            s = 2 - n
            while True:
                q = n + s
                if s > cap or 2**q > val + 3:
                    break
                if q >= 2 and val <= M(q) and (C + 2**s) % 3 == 0:
                    if not first or s0filter(s):
                        new[(2 * (C + 2**s) // 3, s)] += mult
                s += 1
        layer = new
        first = False
    return layer

if __name__ == "__main__":
    K = int(sys.argv[1])
    for k in range(0, K + 1):
        surv = run(k, lambda s: s not in (32, 34))
        tot = sum(surv.values())
        reps = sum(mult * m_lt(X - C // 2, s - 1) for (C, s), mult in surv.items())
        print(k, "states", len(surv), "paths", tot, "words found", reps, flush=True)
