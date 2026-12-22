"""Pandoro300: which clause removes the violations from C_k (sampled, scaled U). Evidence only."""
import math, random, sys
sys.path.insert(0, ".")
from hart_side_check import row, make_label
c, U, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for k in [int(x) for x in sys.argv[4].split(",")]:
    H = 2**U; nu = 1 - 0.5 * math.log2(3)
    center = math.floor((k - U) / nu); rad = math.ceil(math.sqrt(k)) * math.ceil(math.log2(k)); gap = k ** (1 / 3)
    g = make_label(c); rnd = random.Random(5 + k); why = {}
    for _ in range(N):
        n = rnd.randrange(2**k, 2**(k + 1))
        inC, reason, early, bad, B0 = row(n, k, c, U, H, center, rad, gap)
        if g(n) and not g(B0):
            why[reason] = why.get(reason, 0) + 1
    print("c=%d k=%d U=%d violations by first failed clause:" % (c, k, U), why, flush=True)
