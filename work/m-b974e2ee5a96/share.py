# exact merged share of u mod 2^p for the Forward arms: chain start (4,80), x = 9u-1 Haar.
# Python DP to depth D0, dump open states for the C continuation.
import sys
from chain import step
D0 = int(sys.argv[1])
cur = {(4, 80): 1 << D0}; mg = 0
for t in range(D0):
    nxt = {}
    for (k, m), p in cur.items():
        q = p >> 1
        for e in (0, 1):
            s = step(k, m, e)
            if s == (0, 0): mg += q
            else: nxt[s] = nxt.get(s, 0) + q
    cur = nxt
    print("p=%d merged=%d/2^%d = %.6f states=%d" % (t + 1, mg, D0, mg / (1 << D0), len(cur)), file=sys.stderr)
with open("states%d.txt" % D0, "w") as f:
    f.write("%d %d\n" % (len(cur), mg))
    for (k, m), p in cur.items(): f.write("%d %d %d\n" % (k, m, p))
