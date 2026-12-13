#!/usr/bin/env python3 -I
"""Height-one buyers B = 82 + 576 q in the worlds d = 1, -1, 5, 7, 11, 13, 17 (Dingus42; exact integers, stdlib).
World d: T_d(n) = n/2 or (3n+d)/2; world integer n stands for the 2-adic integer x = n/d.  Buyer x = 82 + 576 q with
q = j/d (j = 1..N, reduced denominator |d|), world integer n = 82 d + 576 j, upper arm 9n - d.
Prints: root identities T_d^2(4n) = n, T_d^2(4n - d) = 9n - d; share of buyers whose two arms enter different cycles
(Q false), by label pair; first false buyer.  Not Lean."""
import sys
from collections import Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
for d in (1, -1, 5, 7, 11, 13, 17):
    step = lambda n: (3 * n + d) >> 1 if n & 1 else n >> 1
    memo = {}
    def label(n):
        path, seen, x = [], {}, n
        while True:
            if x in memo:
                lab = memo[x]; break
            if x in seen:
                lab = min(path[seen[x]:], key=abs); break
            seen[x] = len(path); path.append(x); x = step(x)
        for y in path:
            memo[y] = lab
        return lab
    tot = false = 0
    first = None
    pairs = Counter()
    labs = Counter()
    for j in range(1, N + 1):
        if abs(d) != 1 and j % d == 0:
            continue
        n = 82 * d + 576 * j
        assert n % 9 == d % 9                      # caller: x = 1 mod 9
        assert step(step(4 * n)) == n and step(step(4 * n - d)) == 9 * n - d   # Q(x) is the adjacency link (4x-1, 4x)
        a, b = label(n), label(9 * n - d)
        tot += 1
        labs[a] += 1
        if a != b:
            false += 1
            pairs[(a, b)] += 1
            if first is None:
                first = (j, n, a, b)
    print("d = %3d: %d buyers x = 82 + 576 j/d (world sign of x: %s), Q false at %d (%.1f%%); cycles met %s; first false %s"
          % (d, tot, "+" if d > 0 else "-", false, 100.0 * false / tot, sorted(labs, key=abs), first))
