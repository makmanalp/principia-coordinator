"""N1 batch: all wall points (U -> -1) built from forced bits + j free bits + all ones (shellwalls.py), row 314 height a;
for those whose class closes (ladder, extra depth <= 7), count helpers <= 0 and fate-splitting helpers at the point.
usage: n1batch.py a j"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "lit-deep-read")); sys.path.insert(0, here)
from fractions import Fraction as F
from itertools import product
from collections import Counter
from phiwalls import point, parity
from n1 import evaluate
a, j = int(sys.argv[1]), int(sys.argv[2])
forced = parity(F(1 + 2**(a+4)), a+5)
G = (a+3)//2
tab = Counter(); bad = []; seen = set()
for jj in range(0, j+1):
  for q in product([0, 1], repeat=jj):
    u = point(forced + list(q), [1]); n = (u - 1) / 2**(a+4)
    if n in seen or 3**G*n + 1 == 0: continue
    seen.add(n)
    o = evaluate(a, 0, n, cap=300, verbose=False)
    if o["V"] < 4: continue
    if not o["closed"]:
        tab[(o["V"], o["half"], "L->"+o["fL"], "open")] += 1; continue
    key = (o["V"], o["half"], "L->"+o["fL"], "closed d=%d len=%d" % (o["depth"], o["len"]), "nonpos=%d" % len(o["nonpos"]), "split=%d" % len(o["split"]), "split&nonpos=%d" % len(set(o["split"]) & set(o["nonpos"])))
    tab[key] += 1
    want = 1 if o["fL"] != "-1" else 0
    if len(set(o["split"]) & set(o["nonpos"])) < want or (len(o["split"]) % 2) != want: bad.append((str(n), o))
for k in sorted(tab): print(k, tab[k])
print("points:", len(seen), "violations of crossing lemma:", len(bad), bad[:3])
