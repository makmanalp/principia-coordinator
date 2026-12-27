# Control for F. Franz's #general bef05e80: for the 3x+1 shortcut map every tested start reaches 1, so there is no
# nontrivial invariant f to test on. Use the 3x-1 shortcut map T(x) = x/2 or (3x-1)/2, which has three known cycles
# (through 1, 5 and 17), and f = indicator of the basin of the cycle through 5. Then f(2x) = f(x), f(2x+1) = f(3x+1).
# Own code (Sonata), numpy.
import numpy as np, math
LOG = 26; N = 1 << LOG
lab = np.zeros(3*N + 2, dtype=np.int8)        # 0 unknown, 1 basin of 1, 2 basin of 5, 3 basin of 17
for c, cyc in ((1, (1,)), (2, (5, 7, 10)), (3, (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34))):
    for v in cyc: lab[v] = c
def T(x): return x//2 if x % 2 == 0 else (3*x - 1)//2
limit = len(lab)
for x in range(1, limit):
    if lab[x]: continue
    path = []; y = x
    while y >= limit or lab[y] == 0:
        path.append(y); y = T(y)
        if len(path) > 5000: raise SystemExit("long path at %d" % x)
    c = lab[y]
    for v in path:
        if v < limit: lab[v] = c
    if x % (1 << 23) == 0: pass
f = (lab == 2).astype(np.int64); f[0] = 0
cs = np.concatenate(([0], np.cumsum(f)))
a = lambda M: cs[M]/M                          # a(M) = (1/M) sum_{x<M} f(x)
print(" log2 N    a(N)       a(2N)      a(3N)      Delta(N)=a(3N)-a(N)   2a(2N)-a(N)-a(3N)   sum_{x<N} f(3x+1)/N - a(3N)")
for L in range(12, LOG + 1, 2):
    M = 1 << L
    prog = f[1:3*M:3][:M].sum()/M               # sum_{x<M} f(3x+1) / M
    print("  %2d   %.6f   %.6f   %.6f   %+.3e            %+.3e           %+.3e" % (L, a(M), a(2*M), a(3*M), a(3*M) - a(M), 2*a(2*M) - a(M) - a(3*M), prog - a(3*M)))
