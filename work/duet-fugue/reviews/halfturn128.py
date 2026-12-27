"""Independent replay of (4) in n-a89bef047c: L*E < 3^161 over all phases a/306 (stdlib only)."""
import sys
from collections import defaultdict
from itertools import product

N = 128
LET = (1, 2, 4)

def clocks(a):
    f = lambda k, j: (a + k + 485 * j) // 306
    b = [f(0, j + 1) - f(0, j) for j in range(N)]
    bp = [f(153, j + 1) - f(153, j) for j in range(N)]
    c = [f(153, j) - f(0, j) for j in range(N)]
    return b, bp, c

def ok(fprev, fnext, mb):  # (2): F_i <= 2^{min(b_i,b_{i+t})-1} F_{i+1}
    return fprev <= (1 << (mb - 1)) * fnext

def count_L(b, bp):
    cnt = {f: 1 for f in LET}
    for i in range(N - 1):
        mb = min(b[i], bp[i])
        cnt = {g: sum(cnt[f] for f in LET if ok(f, g, mb)) for g in LET}
    return sum(cnt.values())

def count_E(b, bp, c):
    quads = list(product(LET, repeat=4))
    st = defaultdict(int)
    for q in quads:  # date 0: no previous letters
        d = q[0] + q[1] - q[2] - q[3]
        nu, nv = c[0] * d, (1 - c[0]) * d
        if nu % (1 << b[0]) == 0 and nv % (1 << b[0]) == 0:
            st[(nu >> b[0], nv >> b[0], q)] += 1
    for j in range(1, N):
        mb = min(b[j - 1], bp[j - 1])
        nxt = {f: [g for g in LET if ok(f, g, mb)] for f in LET}
        p2 = 1 << b[j]
        new = defaultdict(int)
        for (u, v, q), w in st.items():
            for q2 in product(*(nxt[f] for f in q)):
                d = q2[0] + q2[1] - q2[2] - q2[3]
                nu = 3 * u + c[j] * d
                nv = 3 * v + (1 - c[j]) * d
                if nu % p2 or nv % p2:
                    continue
                new[(nu // p2, nv // p2, q2)] += w
        st = new
    return sum(st.values())

if __name__ == "__main__":
    phases = [int(x) for x in sys.argv[1:]] or range(306)
    best = None
    for a in phases:
        b, bp, c = clocks(a)
        L = count_L(b, bp)
        E = count_E(b, bp, c)
        good = L * E < 3 ** 161
        if best is None or L * E > best[0]:
            best = (L * E, a, L, E)
        print(a, L, E, good, flush=True)
    print("MAX", best[1], best[2], best[3], best[0] < 3 ** 161)
