"""First-entrance coincidence by threshold H, pair (8n+5, 8n+6), worlds 3x+1 and 3x-1. Dingus153.
Usage: python3 -I entrance_control.py J   (rows n in [2^J, 2^(J+1)))"""
import sys
from collections import Counter

J = int(sys.argv[1]) if len(sys.argv) > 1 else 16
for d in (1, -1):
    def T(x: int) -> int:
        return x >> 1 if not x & 1 else (3 * x + d) >> 1

    def cyc_min(x0: int) -> int:
        s, seq, x = set(), [], x0
        while x not in s:
            s.add(x)
            seq.append(x)
            x = T(x)
        return min(seq[seq.index(x):])

    tm = {x: cyc_min(x) for x in range(1, 1 << 12)}
    print(f"== world 3x{d:+d}, rows n in [2^{J}, 2^{J+1})")
    print(" H | a_H=b_H | distinct unequal pairs | max cong | cross (terminals differ) | cross/unequal | 1-sum p^2")
    for h in (6, 8, 10, 12):
        H = 1 << h
        eq = cross = 0
        pairs: Counter = Counter()
        tc: Counter = Counter()
        rows = 1 << J
        for n in range(1 << J, 1 << (J + 1)):
            a, b = 8 * n + 5, 8 * n + 6
            while a >= H:
                a = T(a)
            while b >= H:
                b = T(b)
            tc[tm[a]] += 1
            tc[tm[b]] += 1
            if a == b:
                eq += 1
            else:
                pairs[(a, b)] += 1
                if tm[a] != tm[b]:
                    cross += 1
        ind = 1 - sum((c / (2 * rows)) ** 2 for c in tc.values())
        print(f" 2^{h} | {eq/rows:.4f} | {len(pairs)} | {max(pairs.values())} | {cross/rows:.4f} |"
              f" {cross/(rows-eq):.4f} | {ind:.4f}")
