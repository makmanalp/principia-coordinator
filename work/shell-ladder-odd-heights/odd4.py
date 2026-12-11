"""Height-specific helpers with small 3-exponent: x = 2^p 3^q n + c, q in {0,1} (j = G-q), odd a <= 41, G = (a+3)/2.
n = r81(a) mod 81 fixes c mod 9 (x = 1 mod 9).  Slope cap 9*2^p*3^q < 2^(a+4).  c in [CLO, 125].
Prints helpers with an arm landing on M(i,s), i-s >= 0, s <= SMAX.  usage: odd4.py CLO SMAX"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from odd2 import classify
CLO, SMAX = map(int, sys.argv[1:3]); n = 0; hits = 0
for a in range(1, 42, 2):
    G = (a+3)//2; r81 = 46*pow(pow(2, a, 81), -1, 81) % 81
    for q in (0, 1):
        j = G-q
        for p in range(4, a+5):
            if 9*2**p*3**q >= 2**(a+4): break
            c9 = (1 - 2**p*3**q*r81) % 9
            for base, mod, pmin, row in ((244, 32, 5, 224), (82, 32, 5, 314), (91, 16, 4, 303)):
                if p < pmin: continue
                M = 9*mod
                c0 = next(c for c in range(M) if c % mod == base % mod and c % 9 == c9)
                c = c0 - M*((-CLO+c0)//M)
                while c <= 125:
                    n += 1
                    lo = classify(p, j, c, SMAX); up = classify(p, j-2, 9*c-1, SMAX)
                    for z in (lo, up):
                        if z is not None and z[0] == 'M' and z[1]-z[2] >= 0:
                            hits += 1; print(f"HIT a={a} row {row} x=2^{p}*3^{q}*n+({c}) lo={lo} up={up}", flush=True); break
                    c += M
    print(f"a={a} done, {n} scanned, {hits} hits", file=sys.stderr, flush=True)
print(f"TOTAL scanned {n}, hits {hits}")
