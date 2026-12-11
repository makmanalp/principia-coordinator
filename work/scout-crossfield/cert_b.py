#!/usr/bin/env python3
"""Independent replay of game_b.py output files (reads only the printed chains).
For each closed height: random cofactors k (small and up to 2^200): every printed orbit identity, the chain
connects T^s(B) to T^s(9B-1), every helper is = 1 mod 9, a Bottom parent of the printed class with height
strictly below the paid thresholds, and level(c)*c < cap*B.  Heights are recomputed here; only `level`
(ThreeSharedEndpointRank.W multipliers on open classes) is imported from work/think-acddea96310f/game.py."""
import sys, re, random, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "think-acddea96310f"))
from game import level
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def v2(x):
    v = 0
    while x % 2 == 0: x //= 2; v += 1
    return v
def klass(c):
    if c % 288 == 244: return ('224', v2(56 + 72 * (c // 288)))
    if c % 144 == 91: return ('303', v2(3 * c - 1))
    if c % 288 == 82: return ('314', v2(46 + 162 * (c // 288)))
    return None
def it(x, s):
    for _ in range(s): x = T(x)
    return x
thr = dict(zip(('224', '303', '314'), map(int, sys.argv[1].split(',')))); cap = 1 << 21
random.seed(7); KS = list(range(40)) + [random.randrange(1 << e) for e in (30, 60, 100, 200) for _ in range(15)]
tot = 0
for fn in sys.argv[2:]:
    L = open(fn).read().split("\n"); i = 0
    while i < len(L):
        m = re.match(r"row (\d+) height (\d+): CLOSED with (\d+) helpers.*B=(\d+)\+(\d+)k; T\^(\d+)\(B\)=(\d+)\+(\d+)k, T\^(\d+)\(9B-1\)=(\d+)\+(\d+)k", L[i])
        if not m: i += 1; continue
        row, h, nh = m.group(1), int(m.group(2)), int(m.group(3)); Ba, Bb, sx, Xa, Xb, sy, Ya, Yb = map(int, m.groups()[3:])
        hs = []
        for j in range(nh):
            q = re.match(r"\s+c=(\d+)\+(\d+)k class=\('(\d+)', (\d+)\).*T\^(\d+)\(c\)=(\d+)\+(\d+)k ; T\^(\d+)\(9c-1\)=(\d+)\+(\d+)k", L[i + 1 + j])
            hs.append((int(q.group(1)), int(q.group(2)), (q.group(3), int(q.group(4)))) + tuple(map(int, q.groups()[4:])))
        i += 1 + nh
        # symbolic connectivity on the printed terminal forms
        comp = {}
        def find(x):
            comp.setdefault(x, x)
            while comp[x] != x: x = comp[x]
            return x
        for (a, b, cl, sl, la, lb, su, ua, ub) in hs: comp[find((la, lb))] = find((ua, ub))
        assert find((Xa, Xb)) == find((Ya, Yb)), (fn, row, h)
        for k in KS:
            B = Ba + Bb * k
            assert klass(B) == (row, h) and thr[row] <= h
            assert it(B, sx) == Xa + Xb * k and it(9 * B - 1, sy) == Ya + Yb * k
            for (a, b, cl, sl, la, lb, su, ua, ub) in hs:
                c = a + b * k
                assert c % 9 == 1 and klass(c) == cl and cl[1] < thr[cl[0]], (row, h, c)
                assert it(c, sl) == la + lb * k and it(9 * c - 1, su) == ua + ub * k
                assert level(c) * c < cap * B
                tot += 1
        print(f"ok row {row} height {h}: {nh} helpers, {len(KS)} cofactors")
print("helper instances checked:", tot, "failures: 0")
