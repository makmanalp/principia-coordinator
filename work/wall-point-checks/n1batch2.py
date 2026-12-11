"""N1 batch, corrected test.  For each wall point (U -> -1, built as in shellwalls.py) whose class the ladder closes:
record the fates of the helper arms and test the crossing lemma: some helper with h <= 0 has one arm with fate > 0 or 0
and the other with fate < 0 ... precisely: arms in different components of {fate<=-1} vs {fate>-1}.
usage: n1batch2.py a j"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("../lit-deep-read", "../row314-low", "../past-the-walls", "."): sys.path.insert(0, os.path.join(here, d))
from fractions import Fraction as F
from itertools import product
from collections import Counter
from phiwalls import point, parity
from ptw import cyc
import lib314 as Lb
from n1 import v2q, modq
a, j = int(sys.argv[1]), int(sys.argv[2])
forced = parity(F(1 + 2**(a+4)), a+5); G = (a+3)//2; r81 = Lb.r81_of(a)
tab = Counter(); seen = set(); viol = 0; nclosed = 0; pos_split = 0; ex = {}
for jj in range(0, j+1):
  for q in product([0, 1], repeat=jj):
    u = point(forced + list(q), [1]); n = (u - 1) / 2**(a+4)
    s = 3**G*n + 1
    if n in seen or s == 0: continue
    seen.add(n); Vs = v2q(s)
    fL = cyc(1 + 2**a*n)
    if fL == -1 or Vs < 4: continue
    for d in range(0, 6):
        Vc = Vs + d; mod2 = 1 << (Vc+1); x = modq(n, mod2)
        rr = next(x + mod2*t for t in range(81) if (x + mod2*t) % 81 == r81)
        ch, _ = Lb.close(a, rr, Vc, 300)
        if ch is not None: break
    else:
        tab[(Vs, "open")] += 1; continue
    nclosed += 1
    m = (n - rr) / (162 * 2**Vc)
    nonpos = 0; cross = 0; splits = 0; fates = [str(fL)]
    for (al, aa, b) in ch:
        h = al + 2**aa * 3**b * m; f0, f1 = cyc(h), cyc(9*h-1)
        fates.append("%s|%s" % (f0, f1))
        if h <= 0: nonpos += 1
        if f0 != f1:
            splits += 1
            if (f0 > -1) != (f1 > -1):
                if h <= 0: cross += 1
                else: pos_split += 1
    if cross == 0: viol += 1
    key = (Vs, "closed", "len=%d" % len(ch), "nonpos=%d" % nonpos, "splits=%d" % splits, "sign-crossing nonpos helpers=%d" % cross)
    tab[key] += 1; ex.setdefault((splits, cross), (str(n), fates))
for k in sorted(tab): print(k, tab[k])
print(f"a={a} j<={j}: wall points with class closed: {nclosed}; without a non-positive sign-crossing helper: {viol}; positive helpers with sign-crossing arms: {pos_split}")
for k in sorted(ex): print("  example (splits, crossings) =", k, ex[k])
