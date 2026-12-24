# Mechanism check for n-bb947b9173 (own code, Sonata): a tile Omega would be disjoint from 3^q*Omega + e, so the
# level-k density h_k at the points zeta+2, 3*zeta+2, 9*zeta+2 would tend to 0 in mean along nu-samples zeta.
# (e even so that odd-coded points map to odd-coded points; 3-adic part stays a unit when it should.)
import math, random, sys
from tile2 import h
N = int(sys.argv[1]); KMAX = int(sys.argv[2]); rnd = random.Random(int(sys.argv[3]))
maps = {"z+2": (1, 2), "z-2": (1, -2), "3z+2": (3, 2), "3z+4": (3, 4), "9z+2": (9, 2)}
acc = {name: [[] for _ in range(KMAX+1)] for name in maps}
for _ in range(N):
    gaps = []
    for j in range(90):
        a = 1
        while rnd.random() < 0.5: a += 1
        gaps.append(a)
    y = 0.0
    for a in reversed(gaps): y = (1 + 3*y)/(1 << a)
    M = 3**KMAX; x = 0; S = 0; p3 = 1
    for j in range(KMAX):
        S += gaps[j]; x = (x + p3*pow(pow(2, S, M), -1, M)) % M; p3 *= 3
    for name, (m, e) in maps.items():
        yy = m*y + e; xx = (m*x + e) % M
        for k in range(0, KMAX+1, 2):
            acc[name][k].append(h(yy, xx % 3**k, k) if yy > 0 else 0.0)
for name in maps:
    print("%-5s mean of h_k at image point, k=0,2,..: %s   | median at k=%d: %.4f" % (name, " ".join("%.4f" % (sum(acc[name][k])/N) for k in range(0, KMAX+1, 2)), KMAX, sorted(acc[name][KMAX])[N//2]))
