#!/usr/bin/env python3
"""Worlds x cycle structure, measured (exact integers, stdlib, seconds).
For T_d(n) = n/2 (n even), (3n+d)/2 (n odd): every positive start n <= N is run to its cycle.
Per cycle: minimum, shortcut length l, odd steps q, q/l, unit (gcd(min,d)=1), share of starts n <= N, gcd(n,d)=1.
Flag U: q/l > 0.609090 (unbalanced-cycle floor of CONTROLS row 21 applies); B: q/l = 1/2 (balanced)."""
import sys
from math import gcd
N = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
def T(n, d): return n // 2 if n % 2 == 0 else (3 * n + d) // 2
def cyc(n, d, memo):
    path = []
    seen = {}
    while n not in memo and n not in seen:
        seen[n] = len(path); path.append(n); n = T(n, d)
    if n in memo: m = memo[n]
    else:
        loop = path[seen[n]:]; m = min(loop)
        memo['c', m] = (len(loop), sum(1 for x in loop if x % 2))
    for x in path: memo[x] = m
    return m
print("d\tcycle_min\tl\tq\tq/l\tunit\tflag\tshare_of_starts_prime_to_d")
for d in (1, -1, 5, 7, 13, 31, 37, 233, 269, -139):
    memo = {}; cnt = {}; tot = 0
    for n in range(1, N + 1):
        m = cyc(n, d, memo)
        if gcd(n, abs(d)) == 1: cnt[m] = cnt.get(m, 0) + 1; tot += 1
        else: cnt.setdefault(m, 0)
    for m in sorted(cnt, key=abs):
        l, q = memo['c', m]; r = q / l
        flag = 'U' if r > 0.609090 else ('B' if 2 * q == l else '-')
        print(f"{d}\t{m}\t{l}\t{q}\t{r:.4f}\t{int(gcd(m, abs(d)) == 1)}\t{flag}\t{cnt[m] / tot:.4f}")
