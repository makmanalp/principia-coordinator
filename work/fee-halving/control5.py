#!/usr/bin/env python3
"""3x+5 control on all four stages: buyers N = 5v (v in (1/5)Z \\ Z, v = initial mod modulus).
Checks the chain identity with T5 at every buyer, soundness (a failed buyer has a failed call),
and whether a failed call with 0 < d < factor*N exists; splits by the sign of the leaf parameter."""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from control import tables, find_leaf, T5, cyc5
from stages import path
tabs = tables(sys.argv[1], sys.argv[2]); LIM = int(sys.argv[3])
for (name, clock, M, init, target, fb, tree) in tabs:
    st = dict(buyers=0, failed=0, neg_t=0, failed_neg_t=0, no_good_call=0, worst_log2=0.0, neg_calls=0, failed_neg_calls=0); ex = []
    for m in range(1, LIM):
        if m % 5 == 0: continue
        N = 5 * init + M * m
        leaf, fc, fs = find_leaf(tree, init, M, N, 5)
        t5 = (N - 5 * fc) // fs
        hops = path(fc, fs, leaf[1], leaf[2]); x = N
        for _ in range(clock): x = T5(x)
        calls = []
        for (c, s, back, k, w) in hops:
            d = 5 * c + s * t5; calls.append(d); a, b = (9 * d - 5, d) if back else (d, 9 * d - 5)
            for _ in range(k): a = T5(a); b = T5(b)
            assert a == x; x = b
        y = 9 * N - 5
        for _ in range(clock): y = T5(y)
        assert x == y
        st["buyers"] += 1; st["neg_t"] += t5 < 0; st["neg_calls"] += sum(d <= 0 for d in calls)
        if cyc5(N) != cyc5(9 * N - 5):
            bad = [d for d in calls if cyc5(d) != cyc5(9 * d - 5)]; assert bad
            st["failed"] += 1; st["failed_neg_t"] += t5 < 0; st["failed_neg_calls"] += sum(d <= 0 for d in bad)
            good = [d for d in bad if d > 0]
            if not [d for d in good if d < (1 << fb) * N]:
                st["no_good_call"] += 1
                if len(ex) < 2: ex.append((N, t5, bad[:2]))
            if good: st["worst_log2"] = max(st["worst_log2"], round(math.log2(min(good) / N), 2))
    print(name, st)
    for e in ex: print("   example: N=%d 5t=%d failed calls %s" % e)
