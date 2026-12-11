"""Exhaustive scan (odd a <= 41): affine helpers x = 2^p (X-1)/3^j + c with slope r = 2^p/3^j < 2^45/3^24 (needed for x < B at a = 41;
smaller odd a give a smaller cap), integer c in [CLO, 125], rows 224/303/314, having an arm that lands on M(i,s) with drift d = i-s >= 0
within s <= SMAX.  Prints every such helper with the landing of the other arm.  usage: odd3.py CLO SMAX PMAX"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from odd2 import classify
CLO, SMAX, PM = map(int, sys.argv[1:4])
rmax = F(2**45, 3**24); n = 0; hits = 0
for p in range(4, PM+1):
    for j in range(-6, 21):
        r = F(2**p)/F(3)**j
        if r >= rmax: continue
        if r < F(1, 100): break
        for base, mod, pmin, row in ((244, 288, 5, 224), (82, 288, 5, 314), (91, 144, 4, 303)):
            if p < pmin: continue
            c = base - mod*((-CLO+base)//mod)
            while c <= 125:
                if not (row == 303 and c % 288 in (244, 82)):
                    n += 1
                    lo = classify(p, j, c, SMAX); up = classify(p, j-2, 9*c-1, SMAX)
                    for z in (lo, up):
                        if z is not None and z[0] == 'M' and z[1]-z[2] >= 0:
                            hits += 1; print(f"HIT row {row} 2^{p}/3^{j} r={float(r):.3f} c={c} lo={lo} up={up}", flush=True); break
                c += mod
    print(f"p={p} done, {n} helpers scanned, {hits} hits", file=sys.stderr, flush=True)
print(f"TOTAL scanned {n}, hits {hits}")
