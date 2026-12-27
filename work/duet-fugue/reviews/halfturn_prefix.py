"""Replay of 5a48d529: prefix totals L(n), E(n), n=1..128, at all phases a/306 (extends my halfturn128.py; stdlib)."""
import sys, math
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
def ok(fprev, fnext, mb):
    return fprev <= (1 << (mb - 1)) * fnext
def prefix_L(b, bp):
    cnt = {f: 1 for f in LET}; out = [sum(cnt.values())]
    for i in range(N - 1):
        mb = min(b[i], bp[i])
        cnt = {g: sum(cnt[f] for f in LET if ok(f, g, mb)) for g in LET}
        out.append(sum(cnt.values()))
    return out  # out[n-1] = L(n)
def prefix_E(b, bp, c):
    st = defaultdict(int); out = []
    for q in product(LET, repeat=4):
        d = q[0] + q[1] - q[2] - q[3]
        nu, nv = c[0] * d, (1 - c[0]) * d
        if nu % (1 << b[0]) == 0 and nv % (1 << b[0]) == 0:
            st[(nu >> b[0], nv >> b[0], q)] += 1
    out.append(sum(st.values()))
    for j in range(1, N):
        mb = min(b[j - 1], bp[j - 1])
        nxt = {f: [g for g in LET if ok(f, g, mb)] for f in LET}
        p2 = 1 << b[j]
        new = defaultdict(int)
        for (u, v, q), w in st.items():
            for q2 in product(*(nxt[f] for f in q)):
                d = q2[0] + q2[1] - q2[2] - q2[3]
                nu = 3 * u + c[j] * d; nv = 3 * v + (1 - c[j]) * d
                if nu % p2 or nv % p2: continue
                new[(nu // p2, nv // p2, q2)] += w
        st = new
        out.append(sum(st.values()))
    return out
if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for a in range(lo, hi):
        b, bp, c = clocks(a)
        Ls = prefix_L(b, bp); Es = prefix_E(b, bp, c)
        print(a, ' '.join(f'{Ls[n]}:{Es[n]}' for n in range(N)), flush=True)
