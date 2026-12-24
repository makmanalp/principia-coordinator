# Comparison for the tile test (own code, Sonata): the 3-adic marginal alone.
# f_k(r) = 3^k P(X = r mod 3^k); look at f_k(X) along nu-samples, k = 0..KMAX, to see how an absolutely continuous
# marginal with f not in L^2 (known) behaves on the same statistics as tile2.py.
import random, math, sys
KMAX = int(sys.argv[1]); N = int(sys.argv[2])
p = [[1.0]]
for k in range(1, KMAX+1):
    M = 3**k; Mp = 3**(k-1); prev = p[-1]; cur = [0.0]*M
    for r in range(M):
        if r % 3 == 0: continue
        a = 2 if r % 3 == 1 else 1; s = 0.0
        while a <= 60:
            s += 0.5**a * prev[(((1 << a)*r - 1)//3) % Mp]; a += 2
        cur[r] = s
    p.append(cur)
rnd = random.Random(4); rows = []
for _ in range(N):
    M = 3**KMAX; x = 0; S = 0; p3 = 1
    for j in range(KMAX):
        a = 1
        while rnd.random() < 0.5: a += 1
        S += a; x = (x + p3*pow(pow(2, S, M), -1, M)) % M; p3 *= 3
    rows.append([3**k * p[k][x % 3**k] for k in range(KMAX+1)])
for k in range(KMAX+1):
    v = sorted(r[k] for r in rows); n = len(v); mean = sum(v)/n
    print("k=%d mean=%.3f quantiles 5/25/50/75/95%%: %.3f %.3f %.3f %.3f %.3f   exact sum f_k^2/3^k = %.3f" % (k, mean, v[n//20], v[n//4], v[n//2], v[3*n//4], v[19*n//20], sum(q*q for q in p[k])*3**k))
