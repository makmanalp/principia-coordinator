"""Block pairs: gap words B, B' of the same length p and the same total t with D*r(B') = lam*r(B),
r(B) = sum_{m<p} 3^(p-1-m) 2^(t_m).  Exhaustive over all words with p <= PMAX and 2^t < 3^p.
stdlib, exact integers.  Usage: python3 -I pairs_search.py [PMAX]"""
import sys
from itertools import combinations
from math import gcd

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
RATIOS = [(l, d) for d in range(1, 40, 2) for l in range(1, 40, 2)
          if l > d and gcd(l, d) == 1 and l % 3 and d % 3]

def main() -> None:
    hits: dict[tuple[int, int], list] = {}
    for p in range(2, PMAX + 1):
        t = p
        while 2 ** t < 3 ** p:
            table: dict[int, tuple[int, ...]] = {}
            # dates 0 = t_0 < t_1 < ... < t_{p-1} < t
            for cut in combinations(range(1, t), p - 1):
                dates = (0,) + cut
                r = sum(3 ** (p - 1 - m) * (1 << dates[m]) for m in range(p))
                table[r] = dates
            for r, dates in table.items():
                for lam, d in RATIOS:
                    if r % d == 0 and (r // d) * lam in table:
                        d2 = table[(r // d) * lam]
                        gaps = lambda ds: tuple(b - a for a, b in zip(ds, ds[1:] + (t,)))
                        hits.setdefault((lam, d), []).append((p, t, gaps(dates), gaps(d2)))
            t += 1
    for (lam, d), lst in sorted(hits.items(), key=lambda kv: -len(kv[1])):
        print(f"ratio {lam}/{d}: {len(lst)} pairs")
        for p, t, b, b2 in lst[:12]:
            print("   p", p, "t", t, "B", "".join(map(str, b)), "B'", "".join(map(str, b2)))

main()
