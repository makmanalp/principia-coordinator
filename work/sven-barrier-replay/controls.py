"""Negative controls for barrier.py (q=3, m=3 unless stated).  Computed, stdlib; nothing Lean-checked.

1. Broken claim: the single-gap path 2^L W - 1 (reversed gaps N+1, 1, ...) also reaches Y; the search must
   reject it as the minimum (its excess is N > N-1).
2. Mutated constant: N replaced by 16 or 20 (not a multiple of 2*3^(m-1) = 18); the family congruence still
   defines Y and the start, but the k-ones claim on 2 <= k < m (needs 3^m | 2^N - 1) should break.
3. L below the proof's range (L >= 6N used in the paper proof): L = N, 2N, 3N, 4N, 6N.
"""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from barrier import family, fwd, run  # noqa: E402


def single_gap_check(m: int, L: int) -> None:
    N, W, Y = family(3, m, L)
    x = (W << L) - 1
    gaps = []
    for _ in range(L):
        x, e = fwd(3, x)
        gaps.append(e)
    rev = gaps[::-1]
    print(
        f"[1] m={m} L={L}: 2^L W - 1 reaches Y: {x == Y}; reversed gaps head {rev[:4]}; "
        f"excess {sum(gaps) - L} (claimed start excess {N - 1})"
    )
    r = run(3, m, L, N)  # cap N keeps this competitor
    print(
        f"    search with cap {N}: argmin at depth L = {r['argmin_at_L']}  -> competitor rejected: "
        f"{r['argmin_at_L'] == ['start']}"
    )


def main() -> None:
    single_gap_check(3, 180)
    for nover in (16, 20):
        r = run(3, 3, 10 * 18, nover - 1, nover=nover)
        print(
            f"[2] N={nover} (mutated), L=180: start reaches Y {r['start_reaches_Y']}, gaps as claimed "
            f"{r['rev_gaps_as_claimed']}, start cheapest {r['best_unit_price_is_start']}, interval {r['interval']}"
        )
        print(f"    min-excess profile {r['min_unit_excess_profile']}")
    for mult in (1, 2, 3, 4, 6):
        L = mult * 18
        r = run(3, 3, L, 17)
        print(
            f"[3] L={mult}N={L}: reaches {r['start_reaches_Y']}, price-min is start "
            f"{r['best_unit_price_is_start']} (best at depth {r['best_unit_price_depth']}), "
            f"pruned certified {r['price_certified_vs_pruned']}, int-min is start {r['best_int_all_is_start']} "
            f"{r['best_int_all']}, interval ok {all(v['ones_min'] and v.get('ratio_le') for v in r['interval'])}"
        )


if __name__ == "__main__":
    main()
