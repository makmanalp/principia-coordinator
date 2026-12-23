"""Pandoro353: negative controls / broken inputs for the part 30 window test (own code)."""
from math import gcd, log, ceil
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from small import words, cycle_N, test_word

res = {"periodic_wrap_reject": [0, 0, None], "no_parity_nonunique": [0, 0, None],
       "n_minus_1_nonunique": [0, 0, None], "positivity_in_world_d_reject": [0, 0, None]}
for K in range(2, 10):
    for S in range(ceil(K * log(3) / log(2)), 2 * K):
        if gcd(S, K) != 1 or not (3**K < 2**S < 4**K):
            continue
        Delta = 2**S - 3**K
        for e, h, b in words(S, K):
            N = cycle_N(e, K)
            d0 = Delta // gcd(N[0], Delta)
            for key, kw in [("periodic_wrap_reject", dict(wrap_double=False)),
                            ("no_parity_nonunique", dict(use_parity=False)),
                            ("n_minus_1_nonunique", dict(nshift=-1)),
                            ("positivity_in_world_d_reject", dict(two_sided=False))]:
                ok, D, n = test_word(S, K, e, h, b, d0, **kw)
                r = res[key]
                r[0] += 1
                hit = (ok is False) if key.endswith("reject") else (ok is None)
                if hit:
                    r[1] += 1
                    if r[2] is None:
                        r[2] = (S, K, e, d0, n)
for k, v in res.items():
    print(k, ": real cycles", v[0], " hits", v[1], " first witness (S,K,word,d,n)", v[2])
