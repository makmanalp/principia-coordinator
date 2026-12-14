#!/usr/bin/env python3
"""Free relations at chain states (Delta, g): pairs {u, 3^Delta u + g} under the shortcut map of world d,
T_d(x) = x/2 or (3x+d)/2.  Exact integers, stdlib.

A node is a class u = r + 2^k w (w >= 0) with both arms after k steps as affine forms a + 3^i w, b + 3^j w.
Leaves:  merged (equal forms);  'self' = same state at a strictly smaller pair;  'fam' = an offset pair
{x + c, x}, c in C, strictly smaller than the offset pair the start state stands for (see lifts()).
usage: chainrel.py D g K [d] [mode] [C...]   mode in merge|self|fam
"""
import sys

def T(x, d=1): return x // 2 if x % 2 == 0 else (3 * x + d) // 2

def lifts(C, d=1, N=12):
    """(Delta, g) -> (2^n, c): the least n with T^n(c) = g after Delta odd steps, c in C.
    Then T^n(2^n x) = x and T^n(2^n x + c) = 3^Delta x + g for every x (Terras)."""
    rep = {}
    for c in C:
        x, D = c, 0
        for n in range(N + 1):
            key = (D, x) if D > 0 else (0, abs(x))
            if key not in rep or rep[key][0] > 2 ** n: rep[key] = (2 ** n, c)
            if x % 2: D += 1
            x = T(x, d)
    return rep

def state(a, i, b, j):
    """canonical (Delta, g, low-arm constant, low-arm exponent)"""
    if i > j or (i == j and a > b): a, i, b, j = b, j, a, i
    return j - i, b - 3 ** (j - i) * a, a, i

def forest(D0, g0, K, d=1, mode='merge', C=()):
    rep = lifts(C, d) if mode == 'fam' else {}
    if mode == 'fam':
        if (D0, g0) not in rep: raise SystemExit('start state not in family')
        n0, c0 = rep[(D0, g0)]
    else: n0, c0 = 1, 0
    rows, leaves = [], []
    level = [(0, 0, g0, D0, 0)]           # a, i, b, j, r ; arms a+3^i w, b+3^j w ; u = r + 2^k w
    closed = {'merged': 0.0, 'smaller': 0.0}
    for k in range(1, K + 1):
        nxt = []
        for a, i, b, j, r in level:
            for bit in (0, 1):
                a2, b2, r2 = a + bit * 3 ** i, b + bit * 3 ** j, r + bit * 2 ** (k - 1)
                na, ni = (a2 // 2, i) if a2 % 2 == 0 else ((3 * a2 + d) // 2, i + 1)
                nb, nj = (b2 // 2, j) if b2 % 2 == 0 else ((3 * b2 + d) // 2, j + 1)
                if (na, ni) == (nb, nj):
                    closed['merged'] += 2.0 ** -k; leaves.append((k, r2, 'merged', 0, 0, na, ni, 1, 0)); continue
                Dl, g, lo, li = state(na, ni, nb, nj)
                hit = None
                if mode == 'self' and (Dl, g) == (D0, g0): hit = (1, 0)
                if mode == 'fam' and (Dl, g) in rep: hit = rep[(Dl, g)]
                if hit:
                    n, c = hit
                    # new lifted pair max: n*(lo + 3^li w) + max(c,0) ; old: n0*(r2 + 2^k w) + max(c0,0)
                    v0 = 3 ** D0 * r2 + g0                      # w = 0 counts when it is a positive, nondegenerate pair
                    w0 = 0 if (r2 >= 1 and v0 >= 1 and v0 != r2) else 1
                    new = lambda w: n * (lo + 3 ** li * w) + max(c, 0)
                    old = lambda w: n0 * (r2 + 2 ** k * w) + max(c0, 0)
                    if n * 3 ** li <= n0 * 2 ** k and new(w0) < old(w0):
                        closed['smaller'] += 2.0 ** -k
                        leaves.append((k, r2, 'smaller', Dl, g, lo, li, n, c)); continue
                nxt.append((na, ni, nb, nj, r2))
        level = nxt
        rows.append((k, len(level), closed['merged'], closed['smaller'], len(level) / 2.0 ** k))
    return rows, leaves, level

if __name__ == '__main__':
    D0, g0, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    d = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    mode = sys.argv[5] if len(sys.argv) > 5 else 'merge'
    C = tuple(int(x) for x in sys.argv[6:])
    rows, leaves, level = forest(D0, g0, K, d, mode, C)
    print(f"# start ({D0},{g0}) world 3x+{d} mode {mode} C={C}")
    print("k\topen_classes\tmerged_share\tsmaller_share\topen_share")
    for k, n, m, s, o in rows:
        if k <= 8 or k % 2 == 0: print(f"{k}\t{n}\t{m:.6f}\t{s:.6f}\t{o:.6f}")
    print("# first leaves: k, r (u = r mod 2^k), kind, state, low arm lo+3^li w, lift 2^n, offset c")
    for L in leaves[:14]: print("#", L)
