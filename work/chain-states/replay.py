#!/usr/bin/env python3
"""Independent replay on exact integers (does not use the forms of chainrel.py, only its leaf list).
1. every leaf to depth K: T_d^k of both arms at w = 0..3 gives a pair that is merged, or equals
   (T^n(2^n x), T^n(2^n x + c)) for the recorded offset pair, which is strictly smaller.
2. the named identities of NOTE.md at many integers.  3. world-5 truth test."""
import sys
from chainrel import forest, T
def it(x, n, d=1):
    for _ in range(n): x = T(x, d)
    return x
K = int(sys.argv[1]) if len(sys.argv) > 1 else 14
bad = tot = 0
for d, STATES, C in ((1, [(1, -1), (1, -2), (1, -4)], (-1, 1, -3, 3)), (5, [(1, -1), (1, -2)], (-1, 1, -3, 3))):
    for (D0, g0) in STATES:
        for mode in ('merge', 'self', 'fam'):
            rows, leaves, _ = forest(D0, g0, K, d, mode, C)
            for (k, r, kind, Dl, g, lo, li, n, c) in leaves:
                for w in range(4):
                    u = r + 2 ** k * w
                    v = 3 ** D0 * u + g0
                    if u < 1 or v < 1 or u == v: continue          # not a positive nondegenerate pair
                    A, B = it(u, k, d), it(v, k, d); tot += 1
                    if kind == 'merged': ok = (A == B)
                    else:
                        x = min(A, B) if Dl > 0 or True else A
                        lowarm = lo + 3 ** li * w                      # arm with the smaller exponent
                        other = B if A == lowarm else A
                        ok = lowarm in (A, B) and other == 3 ** Dl * lowarm + g if Dl > 0 else abs(A - B) == g
                        if mode == 'fam':                              # the lifted offset pair really maps onto the arms
                            X = n * lowarm; steps = n.bit_length() - 1
                            ok = ok and it(X, steps, d) == lowarm and (it(X + c, steps, d) == other if Dl > 0 else True)
                            ok = ok and X + max(c, 0) < forest.__globals__['lifts'](C, d)[(D0, g0)][0] * u + max(forest.__globals__['lifts'](C, d)[(D0, g0)][1], 0)
                        else: ok = ok and max(A, B) < max(u, v)
                    if not ok: bad += 1; print("FAIL", d, D0, g0, mode, k, r, w, kind)
print(f"leaf replays: {tot}, failures: {bad}")
# 2. identities
bad2 = 0
for z in range(1, 3000):
    u = z
    chk = [T(2 * u) == u and T(2 * u - 1) == 3 * u - 1,                               # (1,-1)@u = Adj(2u-1)
           it(8 * u, 3) == u and it(8 * u - 3, 3) == 3 * u - 1,                      # (1,-1)@u = offset-3 pair at 8u
           it(4 * u, 2) == u and it(4 * u - 3, 2) == 3 * u - 2,                      # (1,-2)@u = offset-3 pair at 4u
           T(2 * u) == u and T(2 * u - 3) == 3 * u - 4 if u >= 2 else True,          # (1,-4)@u = offset-3 pair at 2u
           it(8 * z + 2, 3) == 3 * z + 1 and it(3 * (8 * z + 2) - 1, 3) == 3 * (3 * z + 1) - 1,   # self (1,-1)
           it(4 * z + 1, 2) == 3 * z + 1 and it(3 * (4 * z + 1) - 2, 2) == 3 * (3 * z + 1) - 2,   # self (1,-2)
           it(4 * z + 2, 2) == 3 * z + 2 and it(3 * (4 * z + 2) - 4, 2) == 3 * (3 * z + 2) - 4,   # self (1,-4)
           it(4 * z, 2) == z and it(12 * z - 4, 2) == 3 * z - 1,                      # (1,-4)@4z -> (1,-1)@z
           T(2 * z) == z and T(6 * z - 2) == 3 * z - 1,                               # (1,-2)@2z -> (1,-1)@z
           T(2 * z + 1) == 3 * z + 2 and T(3 * (2 * z + 1) - 1) == 3 * z + 1,         # (1,-1)@odd -> Adj(3z+1)
           T(2 * z) == z and T(6 * z - 1) == 9 * z - 1,                               # (1,-1)@2z -> Q(z)
           T(2 * z - 1) == 3 * z - 1 and T(3 * (2 * z - 1)) == 3 * (3 * z - 1) - 1,   # MulThree(x) -> (1,-1)@T(x), x = 2z-1
           ]
    for j in range(1, 12):                                                            # ladder, any j
        chk.append(it(2 ** j * z, j) == z and it(2 ** j * z - 1, j) == 3 ** j * z - 1)
    for j in range(0, 8):                                                             # v2-clock merges at the centre u = 1
        for v in range(1, 200, 2):
            if (v * 3 ** j) % 8 == 3 and z == 1: chk.append(it(4 ** j * v + 1, 2 * j + 3) == it(4 ** j * v + 2, 2 * j + 3))
    bad2 += chk.count(False)
print("identity failures:", bad2)
# 3. world 5: how many literal pairs {u, 3u-1} are false (arms in different cycles), u <= 20000
def cyc(x, d=5):
    seen = set()
    while x not in seen: seen.add(x); x = T(x, d)
    y = x; m = x
    while True:
        y = T(y, d); m = min(m, y)
        if y == x: return m
for g in (-1, -2, -4):
    f = sum(1 for u in range(2, 20001) if cyc(u) != cyc(3 * u + g))
    print(f"world 5: pairs (u, 3u{g}) with arms in different cycles, 2<=u<=20000: {f} ({f / 19999:.3f})")
# falsity passes through self leaves in world 5
rows, leaves, _ = forest(1, -1, 12, 5, 'self', ())
nf = nt = mism = 0
for (k, r, kind, Dl, g, lo, li, n, c) in leaves:
    for w in range(1, 6):
        u = r + 2 ** k * w; a = cyc(u) != cyc(3 * u - 1)
        u2 = min(it(u, k, 5), it(3 * u - 1, k, 5)); b = cyc(u2) != cyc(3 * u2 - 1)
        nf += a; nt += 1; mism += (a != b)
print(f"world 5 self leaves of (1,-1) to k=12: {len(leaves)} leaves, {nt} instances, false {nf}, truth value changed by the transfer: {mism}")
