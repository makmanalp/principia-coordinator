"""Replay of the finite orientation numbers in n-7140ca0dab (FreeDeletionReserve), own stdlib script.
Free graph at stage j (CallerMinimumCharge.CardamomFree): x ~ T^i(x) for x < 2^j, i <= j, T the shortcut map;
root = least element of the class. Delta_k = max over N < 2^k of (min deletions in [1,N] so that equal stage-(k+1)
roots imply equal stage-k roots)/N = sum over (k+1)-classes of (size - largest k-subclass), restricted to [1,N]."""
import sys
from collections import defaultdict
from fractions import Fraction as Fr

def T(x):
    return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1

def roots(j, upto):
    par = {}
    def find(a):
        r = a
        while par.get(r, r) != r:
            r = par[r]
        while par.get(a, a) != r:
            par[a], a = r, par.get(a, a)
        return r
    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            if ra < rb: par[rb] = ra
            else: par[ra] = rb
    lim = 1 << j
    for x in range(lim):
        y = x
        for i in range(j):
            z = T(y)
            if i == 0 or y >= lim:
                union(y, z)
            y = z
    # min of class = root because we always attach larger root under smaller
    return [find(x) for x in range(upto)]

def run(k):
    up = 1 << (k + 1)
    rk = roots(k, 1 << k)
    rk1 = roots(k + 1, 1 << k)
    cnt_big = defaultdict(int); cnt_sub = defaultdict(int); best = defaultdict(int)
    dele = 0; bestfrac = Fr(0); bestN = 0
    for N in range(1, 1 << k):
        C, c = rk1[N], (rk1[N], rk[N])
        cnt_big[C] += 1; cnt_sub[c] += 1
        old = best[C]
        if cnt_sub[c] > old:
            best[C] = cnt_sub[c]
            dele += 0  # size grew by 1 and max grew by 1
        else:
            dele += 1
        f = Fr(dele, N)
        if f > bestfrac: bestfrac, bestN = f, N
    # smallest a that is a stage-k root but not a stage-(k+1) root
    rootset_k = {a for a in range(1, 1 << k) if rk[a] == a}
    drop = min((a for a in sorted(rootset_k) if rk1[a] != a), default=None)
    # smallest x whose root drops
    xdrop = min((x for x in range(1, 1 << k) if rk1[x] < rk[x]), default=None)
    n0 = (1 << k) // 9
    closed = 0
    rk_ext = roots(k, 9 * n0); rk1_ext = roots(k + 1, 9 * n0)
    for n in range(1, n0 + 1):
        if rk_ext[n] != rk_ext[9 * n - 1] and rk1_ext[n] == rk1_ext[9 * n - 1]:
            closed += 1
    return bestfrac, bestN, drop, xdrop, closed, n0

if __name__ == '__main__':
    for k in map(int, sys.argv[1:]):
        bf, bN, drop, xdrop, closed, n0 = run(k)
        print(f's={k}: Delta={bf} at N={bN} ({float(bf):.6f}); smallest dropping old minimum={drop}; smallest x with root drop={xdrop}; nine-pairs newly closed {closed}/{n0}', flush=True)
