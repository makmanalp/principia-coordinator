"""Pandoro351: mutation counts for the 'no doubling at the wrap' control, split by test, both directions."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from small import analyse, words
from controls import primitive_c
magrej = recrej = fa_mag = fa_rec = 0
w1 = None
for K in range(3, 9):
    for S in range(K, 2 * K + 1):
        if not (3**K < 2**S < 4**K) or gcd(S, K) != 1:
            continue
        for e in words(K, S):
            c = primitive_c(e, S)
            if c < 400:
                r = analyse(e, S, c, nowrap=True)
                magrej += not r["mag"]
                recrej += not r["rec"]
                if not r["mag"] and w1 is None:
                    w1 = (e, S, c)
            r1 = analyse(e, S, 1, nowrap=True)
            fa_mag += r1["mag"]
            fa_rec += r1["rec"]
print("nowrap mutation on real cycles (d<400): magnitude rejects", magrej, "recurrence rejects", recrej, "first magnitude witness", w1)
print("nowrap mutation, d=1 readings of all coprime words K<=8: false accepts magnitude", fa_mag, "recurrence", fa_rec)
