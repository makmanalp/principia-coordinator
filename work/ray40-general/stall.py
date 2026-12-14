"""Thread test: for each leaf (res, d) of a forest, how long does a buyer arm shadow a cycle?
For arm label a + 3^k t on the class, take its d-step parity word and the longest stretch that is periodic with
period p (p = 1, 2, 3, 11: integer cycles 0, -1 | 1,2 | -5 | -17; other p <= 12: rational cycles).  stall = longest
such stretch over both arms (number of positions i with w[i] == w[i+p], consecutive).
usage: stall.py OUTDIR [mindepth_all=34] [sample_every=40]"""
import sys, os, random
from collections import defaultdict
out = sys.argv[1]; dall = int(sys.argv[2]) if len(sys.argv) > 2 else 34; every = int(sys.argv[3]) if len(sys.argv) > 3 else 40
with open(os.path.join(out, "labels.txt")) as f:
    nv, nc = map(int, f.readline().split())
    L = [tuple(map(int, f.readline().split())) for _ in range(nv)]
R1 = next(i for i in range(nv) if L[i][2] == 1)
arms = [(L[0][0], 3 ** L[0][1]), (L[R1][0], 3 ** L[R1][1])]
def word(a, s, res, d):
    x = a + s * res; w = []
    for _ in range(d):
        if x & 1: x = (3 * x + 1) >> 1; w.append(1)
        else: x >>= 1; w.append(0)
    return w
def runs(w):
    best = (0, 0, 0)
    for p in range(1, 13):
        r = 0
        for i in range(len(w) - p):
            if w[i] == w[i + p]:
                r += 1
                if r > best[0]: best = (r, p, i + p)
            else: r = 0
    return best
INT = {1: "0/-1", 2: "1", 3: "-5?", 11: "-17?"}
st = defaultdict(list); per = defaultdict(lambda: defaultdict(int)); n = 0
deep = []
for l in open(os.path.join(out, "leaves.txt")):
    res, d = map(int, l.split()); n += 1
    if d < dall and n % every: continue
    b = max(runs(word(a, s, res, d)) for a, s in arms)
    st[d].append(b[0]); per[d >= dall][b[1]] += 1
    if d >= 42: deep.append((d, res, b, [runs(word(a, s, res, d)) for a, s in arms]))
print("depth  n  mean_stall  stall/depth  share(stall>=depth/2)")
for d in sorted(st):
    v = st[d]; m = sum(v) / len(v)
    print("%2d %6d %6.2f %5.2f %5.2f" % (d, len(v), m, m / d, sum(1 for x in v if 2 * x >= d) / len(v)))
print("period of the best stretch, shallow sample:", sorted(per[False].items())); print("deep (>= %d):" % dall, sorted(per[True].items()))
for x in sorted(deep)[-25:]: print(x)
