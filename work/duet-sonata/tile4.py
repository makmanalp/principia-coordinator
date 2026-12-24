# Checks for tile2.py (own code, Sonata).
# (1) consistency: (1/3^k) sum_r h_k(y, r) must equal g(y).   (2) larger sample, deeper k.
import math, random, sys, pickle
from tile2 import h, G
for y in (0.3, 0.9, 1.7, 4.2):
    for k in (2, 4):
        M = 3**k
        avg = sum(h(y, r, k) for r in range(M))/M
        print("consistency y=%.1f k=%d: mean_r h_k = %.5f   g(y) = %.5f" % (y, k, avg, G(y)))
