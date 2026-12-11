# first returns to (4,80) from (4,40) (i.e. after the first even step), by state DP (no word data), deeper than the DFS
import sys
from chain import step
D = int(sys.argv[1]); cur = {(4, 40): 1 << D}; ret = 0
for t in range(D):
    nxt = {}
    for (k, m), p in cur.items():
        for e in (0, 1):
            s = step(k, m, e)
            if s == (0, 0): continue
            if s == (4, 80): ret += p >> 1; print("return at depth", t + 2); continue
            nxt[s] = nxt.get(s, 0) + (p >> 1)
    cur = nxt
print("first-return mass to (4,80) within", D + 1, "steps after leaving:", ret, "/ 2^%d" % D, "states", len(cur))
