"""3x+5: part of D ending on the ratio-3 cycle {1,4,2} depends on K=3N-m (and on N only through o(x)<=N).
Print F_N(K) = D_class1(N, 3N-K) for N=J-2..J and K, and F(K+3)-F(K)."""
import sys
from collections import defaultdict
path, J = sys.argv[1], int(sys.argv[2])
tab = defaultdict(float)
for line in open(path):
    N, m, c, v, r = line.split()
    if c == '1': tab[(int(N), int(m))] += float(v)
for K in range(1, 22):
    row = [tab.get((N, 3 * N - K), 0.0) for N in range(J - 2, J + 1)]
    print(f"K={K:2d} F_N(K) N={J-2},{J-1},{J}: " + " ".join(f"{v:.12f}" for v in row)
          + (f"   F(K+3)-F(K) at N={J}: {tab.get((J, 3*J-K-3),0.0)-row[-1]:+.3e}" if K + 3 <= 3*J else ""))
